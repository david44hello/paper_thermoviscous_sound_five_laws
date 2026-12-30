#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Compare Lean's axiom reports with the published claim map."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b")

def check(condition, message):
    if not condition:
        raise ValueError(message)

def read_map():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    mapped = {}
    compared = set()
    for number, row in enumerate(rows, 2):
        name = row["lean_declaration"]
        check(row["scope_class"] in {"PROVED", "PROVED GIVEN", "not formalized", "not proved yet", "NOT COUNTED"}, f"Unknown scope at {number}")
        check(None not in row and None not in row.values(), f"Malformed row {number}")
        if name:
            check(re.fullmatch(r"Thermoviscous\.[\w'.]+", name), f"Invalid name at {number}")
            mapped.setdefault(name, []).append(str(number))
        if row["comparator"] == "yes":
            compared.add(name)
    config = json.loads((ROOT / "comparator.json").read_text())
    check(set(config['theorem_names']) == compared, "Comparison list differs from the map")
    check(set(config['permitted_axioms']) == ALLOWED, "Wrong kernel permissions")
    return mapped, compared

def scan(names, compared):
    for source in sorted([*ROOT.glob('*.lean'), *(ROOT/'Thermoviscous').rglob('*.lean')]):
        if any(part in {'.git', '.lake'} for part in source.parts):
            continue
        text = source.read_text()
        if source == ROOT / 'RegistryChallenge.lean':
            text, count = re.subn(r' := by\s+sorry\s*$', ' := by', text, flags=re.M)
            check(count == len(compared), "Unexpected number of challenge goals")
        forbidden = FORBIDDEN.search(text)
        check(not forbidden, f"Forbidden construct in {source}: {forbidden}")
    probes = re.findall(r"^#print axioms (\S+)$", (ROOT/'PrintAxioms.lean').read_text(), re.M)
    check(set(names) <= set(probes) and len(probes) == len(set(probes)), "Missing or duplicate probes")
    check(bool(probes), "Empty list of declarations")
    expected = {f"Thermoviscous.{source.stem}" for source in (ROOT/"Thermoviscous").glob("*.lean")}
    imported = re.findall(r"^public import (\S+)$", (ROOT/"Thermoviscous.lean").read_text(), re.M)
    check(expected == set(imported), "Module list differs from the library")
    return probes

def parse(output, names):
    result = {}
    for name, raw in REPORT.findall(output):
        used = {term.strip() for term in raw.split(',') if term.strip()}
        check(used <= ALLOWED, f"{name} has unexpected axioms {used - ALLOWED}")
        check(name not in result, f"Repeated report for {name}")
        result[name] = ', '.join(sorted(used)) or 'none'
    check(set(result) == set(names), f"Different names {set(result) ^ set(names)}")
    return result

def report(names, compared, probes):
    output = subprocess.check_output(
        ['lake','env','lean','PrintAxioms.lean'], cwd=ROOT, text=True)
    return render(names, compared, parse(output, probes))

def render(names, compared, axioms):
    probes = list(axioms)
    lines = ["# Axiom dependencies for the thermoviscous laws", "",
             f"Lean reports the kernel dependencies of {len(probes)} public theorems and lemmas. "
             f"The comparison file selects {len(compared)} statement.", "",
             "Explicit mathematical hypotheses remain in the types. See CLAIM_MAP.tsv and WHAT_TO_READ.md.", "",
             "| Declaration | Claim map lines | Kernel axioms |", "| --- | --- | --- |"]
    for name in sorted(probes):
        lines.append(f"| \x60{name}\x60 | {', '.join(names.get(name, [])) or 'Supporting result'} | {axioms[name]} |")
    return '\n'.join(lines)+'\n'

def test():
    name = "Thermoviscous.probe"
    assert parse("'Thermoviscous.probe' depends on axioms: [Quot.sound]", [name])[name] == 'Quot.sound'
    for bad in ['', "'Thermoviscous.probe' depends on axioms: [sorryAx]"]:
        try:
            parse(bad, [name])
        except ValueError:
            continue
        raise AssertionError("Invalid report accepted")
    print("PASS parser tests")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for flag in ['scan','test','markdown']:
        modes.add_argument('--'+flag, action='store_true')
    args = parser.parse_args()
    if args.test:
        return test()
    names, compared = read_map()
    probes = scan(names, compared)
    if args.scan:
        print("PASS source and declaration lists")
        return
    document = report(names, compared, probes)
    if args.markdown:
        print(document, end='')
    else:
        check((ROOT / "AUDIT.md").read_text() == document, "Audit differs from the kernel reports")
        print("PASS mapped declarations and kernel dependencies")

if __name__ == '__main__':
    main()
