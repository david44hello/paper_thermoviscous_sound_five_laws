#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check compiled modules, then export all safe declarations for independent checking."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEADERS = tuple('{"%s":' % kind for kind in ("axiom", "def", "thm", "opaque", "quot", "inductive"))

def check(ok, error):
    if not ok:
        raise ValueError(error)

def check_modules(folder, modules, binary):
    path = folder / (binary.name + ".modules")
    with path.open("w") as log:
        subprocess.run([binary, "--verbose", "Thermoviscous", "RegistrySolution"],
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    names = re.findall(r"^replaying (\S+)", path.read_text(), re.M)
    check(sorted(names) == sorted(modules), f"Wrong replay list, see {path}")
    print(binary.name, "replayed", len(names), "modules", flush=True)

def export_names(names):
    # Independent imports can generate the same equation lemma. Both
    # native checkers replay every module. The merged Lean environment
    # used by leanexport has one declaration per qualified name.
    counts = Counter(names)
    check(counts and all(counts), "Empty declaration inventory or name")
    repeats = {name: n for name, n in counts.items() if n > 1}
    unexpected = [name for name in repeats if not re.search(r"\.eq_[0-9]+$", name)]
    check(not unexpected, f"Unexpected duplicate declarations: {unexpected}")
    if repeats:
        print("Shared equation lemmas and occurrence counts", repeats, flush=True)
    return list(counts)

def export(folder, modules, binary):
    lister = folder / "ListConstants.lean"
    lister.write_bytes((ROOT / "scripts/ListConstants.lean.inc").read_bytes())
    oleans = [ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
              for module in modules]
    names = folder / "names"
    with names.open("w") as out, (folder / "exclusions").open("w") as excluded:
        subprocess.run([binary / "lean", "--run", lister, *oleans],
                       stdout=out, stderr=excluded, check=True)
    constants = export_names(names.read_text().splitlines())
    library = folder / "library.ndjson"
    with library.open("wb") as output:
        subprocess.run([binary / "leanexport", *modules, "--", *constants],
                       stdout=output, check=True)
    return library, constants

def inventory(library, constants):
    names = {0: ""}
    declared, axioms = set(), set()
    records = quotients = extra = 0
    digest = sha256()
    with library.open("rb") as stream:
        for raw in stream:
            digest.update(raw)
            line = raw.decode()
            if line.startswith('{"in":'):
                item = json.loads(line)
                part = item.get("str", item.get("num"))
                parent = names[part["pre"]]
                value = str(part.get("str", part.get("i")))
                names[item["in"]] = parent + "." + value if parent else value
            elif line.startswith(HEADERS):
                (kind, body), = json.loads(line).items()
                records += 1
                if kind == "inductive":
                    members = body["types"] + body["ctors"] + body["recs"]
                    extra += len(members) - 1
                    declared.update(names[entry["name"]] for entry in members)
                else:
                    declared.add(names[body["name"]])
                    quotients += kind == "quot"
                    if kind == "axiom":
                        axioms.add(names[body["name"]])
    missing = {name.replace("«", "").replace("»", "") for name in constants} - declared
    check(not missing and records, f"Incomplete export {sorted(missing)[:10]}")
    check(axioms <= AXIOMS, f"Unexpected axioms {axioms - AXIOMS}")
    print("Export SHA-256", digest.hexdigest(), flush=True)
    print(len(constants), "requested,", records, "records including dependencies,", sorted(axioms), flush=True)
    return records, records - max(0, quotients - 1), records + extra

def checker(log, command, pattern):
    print("Checking with", command[0], flush=True)
    with log.open("w") as out:
        subprocess.run(command, stdout=out, stderr=subprocess.STDOUT, check=True)
    check(re.search(pattern, log.read_text(), re.M), f"Missing acceptance line in {log}")
    print("Accepted by", command[0], flush=True)

def external(binary, library, counts, second):
    records, lean, nano = counts
    config = library.with_suffix(".json")
    config.write_text(json.dumps(dict(export_file_path=str(library), use_stdin=False,
        permitted_axioms=sorted(AXIOMS), unpermitted_axiom_hard_error=True, num_threads=1,
        nat_extension=True, string_extension=True, print_success_message=True)))
    for name in ["leanchecker", "leanchecker-paranoid"]:
        checker(library.parent / name, [binary / name, "--from-export", library],
                "Lean default kernel accepts")
    for name in ["con-leche", "con-ron"]:
        checker(library.parent / name, [binary / name, "--jobs=4", library],
                f"{name}: accepted {records} declarations")
    for index, executable in enumerate([binary / "nanoda_bin"] + ([second] if second else [])):
        checker(library.parent / f"nanoda{index}", [executable, config],
                f"Checked {nano} declarations with no typechecker errors")
    checker(library.parent / "lean4lean", [binary / "lean4lean", "--import", library],
            f"^checked {lean} declarations")

def test():
    check(export_names(["A", "x.eq_1", "x.eq_1"]) == ["A", "x.eq_1"], "Equation lemma lost")
    for bad in [[], [""], ["A", "A"], ["A.eq_1", "A.eq_1", "B", "B"]]:
        try:
            export_names(bad)
        except ValueError:
            continue
        raise ValueError("Invalid inventory accepted")
    with tempfile.TemporaryDirectory() as scratch:
        log = Path(scratch) / "test"
        checker(log, ["echo", "accepted"], "^accepted")
        for command in [["false"], ["echo", "rejected"]]:
            try:
                checker(log, command, "^accepted")
            except (subprocess.CalledProcessError, ValueError):
                continue
            raise ValueError("A failed checker was accepted")
    print("PASS checker exit and verdict tests")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--second-nanoda", type=Path)
    args = parser.parse_args()
    if args.test:
        return test()
    store = ROOT / ".lake/kernel_replay"
    store.mkdir(exist_ok=True)
    folder = Path(tempfile.mkdtemp(dir=store, prefix="run."))
    print("Replay log folder", folder, flush=True)
    binary = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    modules = ["Thermoviscous", "RegistrySolution"] + sorted(
        "Thermoviscous." + source.stem for source in (ROOT / "Thermoviscous").glob("*.lean"))
    for name in ["leanchecker", "leanchecker-paranoid"]:
        check_modules(folder, modules, binary / name)
    library, constants = export(folder, modules, binary)
    counts = inventory(library, constants)
    external(binary, library, counts, args.second_nanoda)
    print("PASS native and exported declarations")

if __name__ == "__main__":
    main()
