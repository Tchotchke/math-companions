"""Build in isolation, replay every module, and audit every public theorem.

Requires Lean 4.37.1 (elan is supported) and a compiled Mathlib of the same
version. Set MATHLIB_PACKAGES to the directory containing the mathlib checkout.
All generated sources and build products live in a disposable subdirectory.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

SRC = Path(__file__).resolve().parent
# Each checker process imports its own environments. Bound the number
# of live environments on laptops even when many cores are available.
GROUPS = {
    'Tower': 'Model Radical ValThree ValTower ValGroup RadicalTower',
    'Palettes': 'PaletteRank PaletteWeights PaletteMax PaletteClones TreePalette',
    'Field': 'Mixing Chunks Select Embed FieldCore FieldVertices',
    'Midpoints': 'Midpoint MidpointDegree MidpointSelect MidpointFill MidpointCopy',
    'Construction': 'GeneralField TheoremD SmallFields',
    'Finite': 'GateModel Witness Colors NoOrder81 Deletions Density81 Subgraphs',
    'Gap': 'FiberProduct FiberMass FiberOpt FiberLift Minimal81 VertexSets',
}
MODULES = {m: 'Extras.' + group + '.' + m
           for group, names in GROUPS.items() for m in names.split()}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REQUIRED = {'Jewel.small_one', 'Jewel.small_two', 'Gate.isolated_labels',
            'Gate.proper_subgraph_gap', 'Gate.distinct_sizes', 'Gate.Fiber.lift_card',
            'Gate.noP81', 'Gate.Deletions.every', 'Gate.missing_mass',
            'Gate.palette_iff', 'Gate.cubic_max80', 'Gate.corollary_1_minimal',
            'Jewel.a_degree', 'Jewel.finS_blowups_sup', 'Jewel.weighted_finS_max',
            'Jewel.field_increasing', 'Jewel.field_palette', 'Jewel.theorem_D_general'}


def packages():
    if 'MATHLIB_PACKAGES' in os.environ:
        roots = [Path(os.environ['MATHLIB_PACKAGES']).expanduser()]
    else:
        roots = []
        for parent in [SRC, *SRC.parents[:4]]:
            roots.extend([
                parent / '.lake/packages',
                parent / 'lean/.lake/packages',
                *sorted(parent.glob('*/lean/.lake/packages')),
            ])
    for path in roots:
        if (path / 'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
            return path.resolve()
    sys.exit('Set MATHLIB_PACKAGES to a .lake/packages directory with built Mathlib v4.37.1')


def run(*args, data=None, capture=False):
    result = subprocess.run(args, input=data, text=True,
                            stdout=subprocess.PIPE if capture else None)
    if result.returncode:
        if capture:
            print(result.stdout)
        sys.exit(f'{args[0]} exited with status {result.returncode}')
    return result.stdout


def source(name):
    if name == 'NoOrder81':
        code = run(sys.executable, '-IB', SRC / 'emit81.py', capture=True)
    else:
        code = (SRC / (name + '.lean')).read_text()
    if re.search(r'\b(sorry|native_decide|admit|axiom|unsafe|implemented_by|extern)\b', code):
        sys.exit('Disallowed token in ' + name)
    return re.sub(r'^import (' + '|'.join(MODULES) + r')$', lambda m: 'import ' + MODULES[m[1]],
                  code, flags=re.M)


def audit():
    imports = ''.join('import ' + mod + '\n' for mod in MODULES.values())
    # Discover names in the actual compiled environment, including lemmas,
    # nested namespaces and theorem-valued projections. Check all proofs
    # with Lean's API too. This includes private proofs and auxiliary match
    # lemmas which Lean deliberately warns against mentioning by name.
    query = imports + """
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  for (m, md) in env.header.moduleNames.zip env.header.moduleData do
    if Name.isPrefixOf `Extras m then
      for n in md.constNames do
        if (env.find? n).any (·.isTheorem) then
          total := total + 1
          for dep in ← collectAxioms n do
            unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
              throwError "Unexpected dependency {dep} of {n}"
          unless n.isInternalOrNum || isPrivateName n || (toString n).contains ".match_" do
            IO.println s!"EXPORT {n}"
  IO.println s!"Audited {total} theorem declarations including private proofs."
"""
    lean = ('lean', '-DwarningAsError=true', '--stdin')
    out = run(*lean, data=query, capture=True)
    print(out.splitlines()[-1], flush=True)
    names = sorted(line[7:] for line in out.splitlines() if line.startswith('EXPORT '))
    if REQUIRED.difference(names):
        sys.exit('Missing exports: ' + str(REQUIRED.difference(names)))
    cmds = imports + 'set_option format.width 1000\n'
    cmds += ''.join('#print axioms ' + name + '\n' for name in names)
    report = run(*lean, data=cmds, capture=True)
    print(report, flush=True)
    lines = report.splitlines()
    for name in names:
        prefix = "'" + name + "' depends on axioms: ["
        rows = [s for s in lines if s.startswith(prefix) and s.endswith(']')]
        if not rows and "'" + name + "' does not depend on any axioms" in lines:
            continue
        if len(rows) != 1 or set(rows[0][len(prefix):-1].split(', ')) - ALLOWED:
            sys.exit('Unexpected or missing axiom report for ' + name)
    print(f'PASS: {len(MODULES)} modules replayed, {len(names)} exported theorems audited.')


def main():
    pkgs = packages()
    os.environ['PATH'] += os.pathsep + str(Path.home() / '.elan/bin')
    os.environ.setdefault('ELAN_TOOLCHAIN', 'leanprover/lean4:v4.37.1')
    version = run('lean', '--version', capture=True)
    print(version, flush=True)
    if 'version 4.37.1,' not in version:
        sys.exit('Expected Lean 4.37.1')
    if {p.stem for p in SRC.glob('*.lean')} != set(MODULES) - {'NoOrder81'}:
        sys.exit('Unexpected module list')
    with tempfile.TemporaryDirectory(prefix='lean-extras-') as tmp:
        os.chdir(tmp)
        os.environ['LEAN_PATH'] = os.pathsep.join(
            [tmp] + [str(p) for p in sorted(pkgs.glob('*/.lake/build/lib/lean'))])
        for group in GROUPS:
            Path('Extras', group).mkdir(parents=True)
        for mod in MODULES:
            path = Path(*MODULES[mod].split('.')).with_suffix('.lean')
            path.write_text(source(mod))
            print('Building', path, flush=True)
            run('lean', '-DwarningAsError=true', '-o', path.with_suffix('.olean'), path)
        print('Kernel replay', flush=True)
        os.environ['LEAN_NUM_THREADS'] = '2'
        for group, names in GROUPS.items():
            replay = run('leanchecker', '--verbose', 'Extras.' + group, capture=True)
            print(replay, flush=True)
            for mod in names.split():
                if 'replaying ' + MODULES[mod] not in replay.splitlines():
                    sys.exit('Incomplete kernel replay of ' + mod)
        audit()
        os.chdir(SRC)


if __name__ == '__main__':
    main()
