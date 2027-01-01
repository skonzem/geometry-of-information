"""Compare compiled statements and check transitive axioms in every library module."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import yaml

ROOT = Path(__file__).resolve().parents[1]
LIB = "GeometryOfInformation"

AUDIT = """import GeometryOfInformation
import Solution
import Statement
import Lean

open Lean Meta

run_meta do
  let env ← getEnv
  for name in [TARGETS] do
    let other := name.replacePrefix `GeometryOfInformation `Statement
    let a ← getConstInfo name
    let b ← getConstInfo other
    unless a.isTheorem && b.isTheorem && env.getModuleIdxFor? name == env.getModuleIdx? `Solution do
      throwError "Expected solution theorem {name}"
    unless a.levelParams.length == b.levelParams.length do
      throwError "Universe mismatch {name}"
    unless ← isDefEq a.type (b.instantiateTypeLevelParams (a.levelParams.map Level.param)) do
      throwError "Type mismatch {name}"
    -- The intentional placeholders must be visible to the same axiom collector.
    unless (← collectAxioms other).contains `sorryAx do
      throwError "Missing negative control {other}"
    logInfo m!"Matched {name}"
  let mut total : Nat := 0
  for mod in [MODULES] do
    let some idx := env.getModuleIdx? mod | throwError "Missing library module {mod}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      for ax in ← collectAxioms decl.name do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "Unexpected axiom {ax} in {decl.name}"
      total := total + 1
  logInfo m!"Audited {total} compiled declarations"
"""


def prepare(directory):
    config = json.loads((ROOT / "comparator.json").read_text())
    targets = config["theorem_names"]
    if len(set(targets)) != 3 or len(targets) != 3:
        raise ValueError("Expected three distinct comparator targets")
    if config["permitted_axioms"] != ["propext", "Quot.sound", "Classical.choice"]:
        raise ValueError("Unexpected comparator axiom policy")
    metadata = yaml.safe_load((ROOT / "formalization.yaml").read_text())
    results = metadata["status"]["main_results"]
    if [r["declaration"] for r in results] != targets or any(
        r["file"] != "Solution.lean" or r["comparator_config"] != "comparator.json"
        for r in results
    ):
        raise ValueError("Main results in formalization.yaml must match comparator.json")
    for key, module in (("challenge_module", "Challenge"), ("solution_module", "Solution")):
        source = (ROOT / f"{module}.lean").read_text()
        names = re.findall(r"^theorem (\w+(?:\.\w+)*)", source, re.MULTILINE)
        if config[key] != module or targets != [f"{LIB}.{name}" for name in names]:
            raise ValueError(f"Comparator mismatch in {module}")

    challenge = (ROOT / "Challenge.lean").read_text()
    if challenge.split("/-!", 1)[0].strip() != "module\npublic import Mathlib":
        raise ValueError("Challenge must import only Mathlib")
    statement = challenge.replace(f"namespace {LIB}", "namespace Statement")
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts)
               for p in sorted((ROOT / LIB).rglob("*.lean"))]
    if not modules:
        raise ValueError("Empty library")

    def quoted(names):
        return ", ".join("`" + name for name in names)

    directory.mkdir(parents=True, exist_ok=True)
    (directory / "Statement.lean").write_text(statement.replace(f"end {LIB}", "end Statement"))
    (directory / "Audit.lean").write_text(AUDIT.replace("TARGETS", quoted(targets)).replace(
        "MODULES", quoted([LIB, *modules, "Solution"])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", type=Path, metavar="DIR",
                        help="only write Statement.lean and Audit.lean for offline checking")
    args = parser.parse_args()
    if args.prepare:
        prepare(args.prepare)
        return
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        prepare(path)
        subprocess.run(["lake", "build", LIB, "Solution", "Challenge"], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", "-R", tmp, "-o", path / "Statement.olean",
                        path / "Statement.lean"], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "bash", "-c",
                        'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -DwarningAsError=true "$1/Audit.lean"',
                        "_", tmp], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
