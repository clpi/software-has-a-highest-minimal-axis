"""Shared strict source census and ordinary-Lean axiom-output audit."""
from __future__ import annotations

from pathlib import Path
import re

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ESCAPES = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|partial|run_elab|run_meta|run_tac|elab|macro|syntax|initialize|builtin_initialize)\b|debug\.skipKernelTC")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def axiom_printouts(output: str) -> dict[str, list[str]]:
    """Parse complete records, allowing Lean to wrap a principle list only."""
    pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([\w.,\s]*)\]|does not depend on any axioms)")
    principles: dict[str, list[str]] = {}
    position = 0
    for match in pattern.finditer(output):
        require(not output[position:match.start()].strip(), "Unexpected axiom audit output: " + output[position:match.start()])
        name = match[1]
        raw = match[2] or ""
        members = [value.strip() for value in raw.split(",")] if raw.strip() else []
        require(all(members), f"Malformed axiom principle list for {name}: {raw}")
        used = sorted(members)
        require(name not in principles, f"Duplicate axiom audit record: {name}")
        require(len(used) == len(set(used)), f"Duplicate axiom principle for {name}: {used}")
        require(set(used) <= ALLOWED, f"Nonstandard principle for {name}: {used}")
        principles[name] = used
        position = match.end()
    require(not output[position:].strip(), "Unexpected axiom audit output: " + output[position:])
    return principles


def code_only(source: str) -> str:
    """Blank comments/strings for the restricted, fail-closed declaration census."""
    result = list(source)
    i, depth = 0, 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                result[i:i + 2] = "  "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                result[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    result[i] = " "
                i += 1
        elif string:
            char = source[i]
            if char != "\n":
                result[i] = " "
            if char == "\\" and i + 1 < len(source):
                result[i + 1] = " "
                i += 2
            else:
                if char == '"':
                    string = False
                i += 1
        elif source.startswith("/-", i):
            result[i:i + 2] = "  "
            depth = 1
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                result[i] = " "
                i += 1
        elif source[i] == '"':
            result[i] = " "
            string = True
            i += 1
        else:
            i += 1
    require(not depth and not string, "Unterminated comment/string in Lean census")
    return "".join(result)


def declarations(source: str, path: Path) -> list[str]:
    names: list[str] = []
    scope: list[tuple[str, str]] = []
    for line in code_only(source).splitlines():
        namespace = re.fullmatch(r"\s*namespace\s+([\w.']+)\s*", line)
        section = re.fullmatch(r"\s*section(?:\s+([\w.']+))?\s*", line)
        mutual = re.fullmatch(r"\s*mutual\s*", line)
        ending = re.fullmatch(r"\s*end(?:\s+([\w.']+))?\s*", line)
        declaration = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(theorem|lemma)\s+([\w.']+)\b", line)
        if namespace:
            scope.append(("namespace", namespace[1]))
        elif section:
            scope.append(("section", section[1] or ""))
        elif mutual:
            scope.append(("mutual", ""))
        elif ending:
            require(bool(scope), f"Unbalanced scope in {path}")
            _, name = scope.pop()
            require(not ending[1] or ending[1] == name, f"Unrecognized scope ending in {path}")
        elif declaration:
            names.append(".".join([name for kind, name in scope if kind == "namespace"] + [declaration[2]]))
        elif re.search(r"\b(theorem|lemma)\b", line):
            raise RuntimeError(f"Unrecognized theorem declaration in {path}: {line.strip()}")
    require(not scope, f"Unclosed scope in {path}")
    return names
