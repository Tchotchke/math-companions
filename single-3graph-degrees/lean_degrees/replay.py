"""Build and kernel-replay every module, then audit every public theorem."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SRC = Path(__file__).resolve().parent
MODULES = """
Model Mixing Chunks Select Embed Trees Density Quartic Transfer Cubic
CubicPalette Clones Realize BlockDual BlockOpt Parameters
BlockTrees BlockLayout BlockMass BlockLimit BlockPolys BlockSigns Interlacing
RootRecovery WeightRecovery Specialization TheoremA
""".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = ["lean", "-DwarningAsError=true"]
IMPORTS = "".join(f"import Degrees.{m}\n" for m in MODULES)

# Use the elaborated environment, including declarations in nested namespaces.
# Generate #print commands from Lean names. This also checks generated
# match lemmas without hardcoding references to unstable helper names.
INVENTORY = """
open Lean Elab Command
set_option format.width 10000
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (n, info) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    if mod.getRoot == `Degrees && info.isTheorem && !n.isInternal && !isPrivateName n then
      IO.println s!"inventory {mod} {n}"
      let id := mkIdent n
      elabCommand (← `(#print axioms $id:ident))
"""


def packages():
    override = os.environ.get("MATHLIB_PACKAGES")
    if override:
        paths = [Path(override).expanduser()]
    else:
        paths = []
        for parent in [SRC, *SRC.parents[:4]]:
            paths.extend([
                parent / ".lake/packages",
                parent / "lean/.lake/packages",
                *sorted(parent.glob("*/lean/.lake/packages")),
            ])
    for path in paths:
        if (path / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
            return path.resolve()
    sys.exit("Set MATHLIB_PACKAGES to .lake/packages with built Mathlib v4.37.1")


def run(*cmd, source=None):
    result = subprocess.run(cmd, text=True, input=source, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode or "warning:" in result.stdout:
        sys.exit(result.stdout or f"Failed with status {result.returncode}: {cmd}")
    return result.stdout


def check_axioms():
    output = run(*LEAN, "--stdin", source=IMPORTS + INVENTORY)
    names = set()
    report = []
    counts = dict.fromkeys(MODULES, 0)
    for line in output.splitlines():
        if not line.startswith("inventory "):
            report.append(line)
            continue
        _, mod, name = line.split(" ", 2)
        counts[mod.removeprefix("Degrees.")] += 1
        names.add(name)
    required = {"Jewel.theorem_A", "Jewel.theorem_C_full", "Jewel.theorem_C_four",
                "Jewel.Recovery.weight_recovery", "Jewel.Block.block_mixed_obstruction"}
    if not required <= names or not all(counts.values()):
        sys.exit(f"Incomplete theorem inventory {counts}, missing {required - names}")
    pending = names.copy()
    for line in sorted(report):
        print(line)
        match = re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match or match[1] not in pending:
            sys.exit(f"Unexpected axiom report line {line!r}")
        pending.remove(match[1])
        if match[2] and set(match[2].split(", ")) - ALLOWED:
            sys.exit("Unexpected axiom dependency in " + line)
    if pending:
        sys.exit(f"Missing reports for {pending}")
    print(f"Verified {len(names)} public theorems in {len(MODULES)} modules.")


def main():
    if {p.stem for p in SRC.glob("*.lean")} != set(MODULES):
        sys.exit("Unexpected module list")
    pkgs = packages()
    os.environ.setdefault("ELAN_TOOLCHAIN", "leanprover/lean4:v4.37.1")
    os.environ["PATH"] += os.pathsep + str(Path.home() / ".elan/bin")
    with tempfile.TemporaryDirectory(prefix="degrees-") as tmp:
        os.chdir(tmp)
        libs = sorted(pkgs.glob("*/.lake/build/lib/lean"))
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, *map(str, libs)])
        version = run("lean", "--version")
        print(version, flush=True)
        if "version 4.37.1," not in version:
            sys.exit("Expected Lean 4.37.1")
        sub = Path("Degrees")
        sub.mkdir()
        local = r"^import (" + "|".join(MODULES) + r")$"
        for mod in MODULES:
            code = (SRC / (mod + ".lean")).read_text()
            if re.search(r"\b(sorry|native_decide|admit|axiom|unsafe|implemented_by|extern)\b", code):
                sys.exit("Disallowed token in " + mod)
            # Keep every local import under one prefix for exhaustive replay.
            file = sub / (mod + ".lean")
            file.write_text(re.sub(local, r"import Degrees.\1", code, flags=re.M))
            print("Building", file, flush=True)
            run(*LEAN, "-o", file.with_suffix(".olean"), file)
        print("Kernel replay", flush=True)
        # leanchecker launches a task with its own environment per target.
        os.environ.setdefault("LEAN_NUM_THREADS", "2")
        replay = run("leanchecker", "--verbose", "Degrees")
        print(replay, flush=True)
        if any("replaying Degrees." + m not in replay.splitlines() for m in MODULES):
            sys.exit("Incomplete kernel replay")
        check_axioms()


if __name__ == "__main__":
    main()
