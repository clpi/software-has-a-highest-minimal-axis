#!/usr/bin/env python3
"""Ordered lawful variations and the induced transformation from SPEC section 5.

Row identities refer to the canonical, typed configuration order of one table.
Identity variations and both directions are included. Composition joins actual
configuration endpoints, even when different configurations have equal behavior.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

import solve


def canonical(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"


class Space:
    """A finite variation space with stable indices and typed endpoint equality."""

    def __init__(self, instance: Any, axes: Any):
        self._data = solve.normalize(instance)
        requested = solve.unique_names(axes, "variation axes")
        names = [axis["name"] for axis in self._data["axes"]]
        solve.require(set(requested) <= set(names), "variation names an unknown axis")
        self.axes = tuple(sorted(requested))
        selected = set(self.axes)
        self._off = [i for i, name in enumerate(names) if name not in selected]
        self._rows = self._data["contract"]
        self._fibres: dict[tuple, list[int]] = {}
        self._row_keys = []
        for i, row in enumerate(self._rows):
            key = tuple(solve.scalar_key(row["axes"][j]) for j in self._off)
            self._row_keys.append(key)
            self._fibres.setdefault(key, []).append(i)
        self.instance_sha256 = hashlib.sha256(canonical(self._data).encode()).hexdigest()

    def _pair(self, pair: Any) -> tuple[int, int]:
        solve.require(type(pair) in (list, tuple) and len(pair) == 2, "variation must contain two row indices")
        solve.require(all(type(i) is int and 0 <= i < len(self._rows) for i in pair),
                      "variation row index is outside the contract")
        return pair[0], pair[1]

    def lawful(self, pair: Any) -> bool:
        left, right = self._pair(pair)
        return self._row_keys[left] == self._row_keys[right]

    def enumerate(self) -> list[list[int]]:
        return [[left, right] for left, key in enumerate(self._row_keys)
                for right in self._fibres[key]]

    def image(self, pair: Any) -> dict[str, Any]:
        left, right = self._pair(pair)
        solve.require(self.lawful((left, right)), "endpoints do not form a lawful variation over these axes")
        return {"pair": [left, right], "source": list(self._rows[left]["behavior"]),
                "target": list(self._rows[right]["behavior"])}

    def compose(self, first: Any, second: Any) -> dict[str, Any]:
        left, middle = self._pair(first)
        other, right = self._pair(second)
        solve.require(self.lawful((left, middle)) and self.lawful((other, right)),
                      "composition requires two lawful variations")
        solve.require(middle == other, "composition requires the same configuration at the shared endpoint")
        return self.image((left, right))

    def export(self) -> dict[str, Any]:
        return {"schema": 1, "instance_sha256": self.instance_sha256,
                "axes": list(self.axes), "axis_order": [axis["name"] for axis in self._data["axes"]],
                "component_order": list(self._data["components"]),
                "rows": [{"id": i, "configuration": list(row["axes"]), "behavior": list(row["behavior"])}
                         for i, row in enumerate(self._rows)]}


def dispatch(instance: Any, request: Any) -> dict[str, Any]:
    solve.require(type(request) is dict, "request must be an object")
    operation = request.get("op")
    keys = {"enumerate": {"op", "axes"}, "image": {"op", "axes", "pair"},
            "compose": {"op", "axes", "first", "second"}}
    solve.require(type(operation) is str and operation in keys, "unknown variation operation")
    solve.fields(request, keys[operation], "variation request")
    space = Space(instance, request["axes"])
    result = space.export()
    if operation == "enumerate":
        pairs = space.enumerate()
        result.update(variations=[space.image(pair) for pair in pairs], count=len(pairs))
    elif operation == "image":
        result["variation"] = space.image(request["pair"])
    else:
        result.update(first=space.image(request["first"]), second=space.image(request["second"]),
                      composite=space.compose(request["first"], request["second"]))
    return result


def read_json(path: Path) -> Any:
    def unique(items):
        result = {}
        for key, value in items:
            solve.require(key not in result, "duplicate JSON key")
            result[key] = value
        return result

    def invalid(value):
        raise solve.InvalidInstance("invalid JSON constant: " + value)

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique, parse_constant=invalid)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("request", type=Path)
    args = parser.parse_args()
    try:
        result = dispatch(read_json(args.instance), read_json(args.request))
        sys.stdout.write(canonical(result))
        return 0
    except (solve.InvalidInstance, OSError, UnicodeError, ValueError) as error:
        print("VARIATION REJECTED: " + str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
