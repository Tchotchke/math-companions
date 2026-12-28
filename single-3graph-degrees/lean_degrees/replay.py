"""Build in a fresh temporary directory. Requires a built Mathlib v4.37.1."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

src=Path(__file__).resolve().parent
pkgs=Path(os.environ.get('MATHLIB_PACKAGES',src.parent / '.lake/packages'))
if not (pkgs/'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
    sys.exit('Set MATHLIB_PACKAGES to a .lake/packages directory with built Mathlib v4.37.1')
mods='Model Mixing Chunks Select Embed Trees Density Quartic Transfer Cubic CubicPalette Clones Realize BlockDual BlockOpt Parameters'.split()
if {p.stem for p in src.glob('*.lean')} != set(mods):
    sys.exit('Unexpected module list')
def run(*args,**kw):
    return subprocess.run(args,text=True,check=True,**kw)

with tempfile.TemporaryDirectory(prefix='degrees-') as tmp:
    os.chdir(tmp)
    os.environ['LEAN_PATH']=os.pathsep.join([tmp]+[str(p.resolve()) for p in pkgs.glob('*/.lake/build/lib/lean')])
    version=run('lean','--version',stdout=subprocess.PIPE).stdout
    print(version,flush=True)
    if 'version 4.37.1,' not in version: sys.exit('Expected Lean 4.37.1')
    sub=Path('Degrees')
    sub.mkdir()
    for mod in mods:
        code=(src/(mod+'.lean')).read_text()
        if re.search(r'\b(sorry|native_decide|admit|axiom|unsafe)\b',code):
            sys.exit('Disallowed token in '+mod)
        # Group all targets under one prefix for exhaustive leanchecker coverage.
        code=re.sub(r'^import ('+'|'.join(mods)+r')$',r'import Degrees.\1',code,flags=re.M)
        file=sub/(mod+'.lean')
        file.write_text(code)
        print('Building',file,flush=True)
        run('lean','-DwarningAsError=true','-o',file.with_suffix('.olean'),file)
    print('Kernel replay',flush=True)
    replay=run('leanchecker','--verbose','Degrees',stdout=subprocess.PIPE).stdout
    print(replay,flush=True)
    if any('replaying Degrees.'+m not in replay.splitlines() for m in mods):
        sys.exit('Incomplete kernel replay')
    names=['Jewel.'+n for n in (
        'Block.rank_duality_fin BlockOpt.minimum BlockOpt.color_lower BlockOpt.color_attain '
        'Parameters.exceptions Parameters.critical_irreducible mixing chunks no1 no2 palette1 palette2 value1 irr1 value2 degree2 equation2 '
        'quartic_degree Cubic.maximum_degree_three Cubic.rank_duality Cubic.E1 '
        'Cubic.weighted_spectrum_cubic clone_eq Cubic.mixed_obstruction Cubic.cubic_single').split()]
    cmds=''.join('import Degrees.'+m+'\n' for m in mods)+'\nset_option format.width 1000\n'+''.join('#print axioms '+n+'\n' for n in names)
    report=run('lean','--stdin',input=cmds,stdout=subprocess.PIPE).stdout
    print(report)
    for name in names:
        prefix="'"+name+"' depends on axioms: ["
        lines=[x for x in report.splitlines() if x.startswith(prefix) and x.endswith(']')]
        if len(lines)!=1 or set(lines[0][len(prefix):-1].split(', '))-{'propext','Classical.choice','Quot.sound'}:
            if "'"+name+"' does not depend on any axioms" not in report.splitlines():
                sys.exit('Unexpected axiom dependencies for '+name)
