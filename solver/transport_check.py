#!/usr/bin/env python3
"""Adversarial checks of the real native JSON-lines transport boundary.

Hostile peers exercise incomplete lines, full input/diagnostic pipes, malformed
receipts and shutdown. Local encoder refusals must leave the same running peer
and its state usable. No Lean or campaign-specific binary is needed here.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import sys
import time

import online
import verify


def peer(code: str, timeout: float = 0.2) -> online.Native:
    return online.Native(Path(sys.executable), timeout=timeout, args=["-u", "-c", code])


def expect_rejection(action, contains: str) -> str:
    try:
        action()
    except (ValueError, TypeError) as error:
        verify.need(contains in str(error), "transport control failed for an unrelated reason: " + str(error))
        return str(error)
    raise verify.Rejected("transport accepted invalid behavior: " + contains)


def bounded_failure(code: str, contains: str, request=None, *, on_close=False) -> None:
    native = peer(code)
    started = time.monotonic()

    def exercise():
        with native:
            result = native.exchange({"op": "test"} if request is None else request)
            verify.need(on_close, "hostile exchange returned a receipt")
            verify.need(result == {"ok": False, "error": "control"}, "wrong shutdown fixture reply")

    expect_rejection(exercise, contains)
    # Hostile peers wait three seconds. This outer bound detects blocking writes,
    # blocking readline, and waiting for exit before draining output. It allows
    # scheduler/startup overhead without pretending the deadline is a benchmark.
    verify.need(time.monotonic() - started < 1.5, "native deadline did not bound blocking pipe work")
    verify.need(native.process.poll() is not None, "failed native process was not reaped")
    verify.need(native.broken and native._closed, "failed native transport remained open")


def local_rejection_and_fragmentation() -> None:
    code = '''import json,os,sys,time
count = 0
for line in sys.stdin.buffer:
    request = json.loads(line)
    count += 1
    value = {"ok":True,"observation":{"count":count,"request":request}}
    output = (json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(",",":"))+"\\n").encode()
    for chunk in (output[:1],output[1:7],output[7:]):
        while chunk:
            written = os.write(1,chunk)
            chunk = chunk[written:]
        time.sleep(0.01)
'''
    with peer(code, timeout=5) as native:
        first = {"op": "first"}
        verify.need(native.exchange(first)["observation"]["count"] == 1, "peer did not start")
        process_id, initial_digest = native.process.pid, native.output_digest.hexdigest()
        expect_rejection(lambda: native.exchange({"op": "\ud800"}), "surrogates not allowed")
        expect_rejection(lambda: native.exchange({"\ud800": "invalid key"}), "surrogates not allowed")
        expect_rejection(lambda: native.exchange({"value": float("nan")}), "Out of range float")
        expect_rejection(lambda: native.exchange({"value": object()}), "not JSON serializable")
        expect_rejection(lambda: online.load_line("[" * 10000 + "]" * 10000), "decoder capacity")
        nested = []
        for _ in range(10000):
            nested = [nested]
        expect_rejection(lambda: native.exchange({"value": nested}), "encoder capacity")
        verify.need(native.process.pid == process_id and native.process.poll() is None and not native.broken,
                    "local request refusal killed or replaced the native session")
        verify.need(native.response_count == 1 and native.output_digest.hexdigest() == initial_digest,
                    "local request refusal fabricated a native response")
        # Exceeds pipe capacity in both directions, and includes multibyte UTF-8.
        request = {"op": "large", "payload": "\u03bb" * (1024 * 1024)}
        expected = {"ok": True, "observation": {"count": 2, "request": request}}
        verify.need(native.exchange(request) == expected, "fragmented large receipt was corrupted")
        expected_line = verify.canonical(expected).encode("utf-8")
        verify.need(native.last_line == expected_line, "transport changed native output bytes")
        digest = hashlib.sha256()
        digest.update(verify.canonical({"ok": True, "observation": {"count": 1, "request": first}}).encode())
        digest.update(expected_line)
        verify.need(native.response_count == 2 and native.output_digest.hexdigest() == digest.hexdigest(),
                    "native response receipt counter or digest changed")


def main() -> int:
    try:
        local_rejection_and_fragmentation()
        bounded_failure('import sys,time\nsys.stdin.readline()\nsys.stdout.write(\'{"ok":\')\n'
                        'sys.stdout.flush()\ntime.sleep(3)\n', "response timed out")
        bounded_failure('import time\ntime.sleep(3)\n', "response timed out",
                        {"payload": "x" * (2 * 1024 * 1024)})
        bounded_failure('import os,time\nos.write(2,b"diagnostic failure" * 100000)\ntime.sleep(3)\n',
                        "online Lean process failed: diagnostic failure",
                        {"payload": "x" * (2 * 1024 * 1024)})
        bounded_failure('import sys\nsys.stdin.readline()\nsys.stdout.write(\'{"ok":false,"error":"control"}\')\n'
                        'sys.stdout.flush()\n', "terminated before a complete response")
        for line, expected in (
            ('{"ok":true,"ok":false,"error":"x"}\n', "duplicate JSON key"),
            ('{"ok":1,"observation":{}}\n', "malformed online response"),
            ('{"ok":true}\n', "online success: wrong object fields"),
            ('{"ok":false,"error":7}\n', "malformed online error"),
            ('{"ok":true,"observation":1.5}\n', "non-integer JSON number"),
            ('[\n', "Expecting value"),
        ):
            bounded_failure('import sys,time\nsys.stdin.readline()\nsys.stdout.write(' + repr(line) +
                            ')\nsys.stdout.flush()\ntime.sleep(3)\n', expected)
        good = ('import sys,time\nsys.stdin.readline()\n'
                'print(\'{"ok":false,"error":"control"}\',flush=True)\nsys.stdin.read()\n')
        bounded_failure(good + 'sys.stdout.write("trailing" * 100000)\nsys.stdout.flush()\n',
                        "unexpected native trailing output after final response", on_close=True)
        bounded_failure(good + 'sys.stderr.write("diagnostic failure" * 100000)\nsys.stderr.flush()\n',
                        "online Lean process failed: diagnostic failure", on_close=True)
        bounded_failure(good + 'time.sleep(3)\n', "did not terminate cleanly", on_close=True)
        print("TRANSPORT PASS: local refusals preserve session; fragmented UTF-8 and large duplex messages "
              "retain exact bytes; full-exchange/shutdown deadlines; malformed, incomplete, diagnostic "
              "and trailing output rejected; failed peers reaped")
        return 0
    except (OSError, ValueError, TypeError) as error:
        print("TRANSPORT REJECTED: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
