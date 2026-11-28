"""Extract the two inverse-composition tables and optionally replay them in FriCAS."""

import argparse
import json
import re
import subprocess
import sys
from dataclasses import asdict, dataclass
from pathlib import Path


TRIG = ("sin", "cos", "tan", "cot", "sec", "csc")
FAMILIES = (TRIG, tuple(name + "h" for name in TRIG))
HEADER = re.compile(r"^    (\w+)\b.*==")
BRANCH = re.compile(r"^      (is\?\(x, op(\w+)\))\s*=>\s*(.+)$")


@dataclass(frozen=True)
class Rule:
    line_no: int
    outer_fn: str
    inner_fn: str
    spad_guard: str
    spad_rhs: str


def extract(path: Path) -> list[Rule]:
    expected = {(o, "a" + i) for family in FAMILIES for o in family for i in family}
    outers = {o for o, _ in expected}
    rules = []
    seen = set()
    outer = ""
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if line.strip() and len(line) - len(line.lstrip()) <= 4:
            header = HEADER.match(line)
            outer = header[1].removeprefix("i") if header else ""
        branch = BRANCH.fullmatch(line) if outer in outers else None
        if branch:
            guard, inner, rhs = branch.groups()
            key = outer, inner
            if key not in expected or key in seen:
                raise ValueError(f"unexpected or duplicate branch at line {number}: {key}")
            seen.add(key)
            rules.append(Rule(number, outer, inner, guard, rhs))
    if seen != expected:
        raise ValueError(f"missing branches: {sorted(expected - seen)}")
    return rules


def verify(rules: list[Rule], executable: str) -> None:
    commands = []
    expected = []
    for tag, base in (("I", "Integer"), ("C", "Complex Integer")):
        commands.extend([")clear all", f"z: Expression({base}) := 'z"])
        for row in rules:
            marker = f"AUDIT_{tag}_{row.line_no}"
            expected.append(marker)
            rhs = re.sub(r"\by\b", "z", row.spad_rhs)
            lhs = f"{row.outer_fn}({row.inner_fn}(z))"
            commands.append(
                f'output(if ({lhs} = ({rhs}))::Boolean then "{marker}" else "FAIL_{marker}")'
            )
    result = subprocess.run(
        [executable, "-nosman"], input="\n".join([*commands, ")quit", ""]),
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True,
    )
    found = re.findall(r"^(?:\(\d+\) ->\s*)?\s*(AUDIT_[IC]_\d+)\s*$", result.stdout, re.M)
    if found != expected:
        missing = sorted(set(expected) - set(found))
        raise ValueError(f"FriCAS replay failed: missing {missing}\n{result.stdout}")
    print(f"verified {len(rules)} rules in each of two expression domains", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spad-path", type=Path, required=True)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--fricas", default="fricas", help="FriCAS executable")
    args = parser.parse_args()
    rules = extract(args.spad_path)
    if args.verify:
        verify(rules, args.fricas)
    print(json.dumps([asdict(rule) for rule in rules], indent=2))


if __name__ == "__main__":
    main()
