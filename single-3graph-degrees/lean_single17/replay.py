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
mods=['Model','Witness','Colors','NoOrder','Density','Transfer']
def run(*args,**kw):
    return subprocess.run(args,text=True,check=True,**kw)

with tempfile.TemporaryDirectory(prefix='single17-') as tmp:
    os.chdir(tmp)
    os.environ['LEAN_PATH']=os.pathsep.join([tmp]+[str(p.resolve()) for p in pkgs.glob('*/.lake/build/lib/lean')])
    version=run('lean','--version',stdout=subprocess.PIPE).stdout
    print(version,flush=True)
    if 'version 4.37.1,' not in version: sys.exit('Expected Lean 4.37.1')
    sub=Path('Single17')
    sub.mkdir()
    for mod in mods:
        if mod in ('Witness','NoOrder'):
            mode='graph' if mod=='Witness' else 'proof'
            code=run(sys.executable,'-IB',src/'emit.py',mode,stdout=subprocess.PIPE).stdout
        else:
            code=(src/(mod+'.lean')).read_text()
        if re.search(r'\b(sorry|native_decide|admit|axiom|unsafe)\b',code):
            sys.exit('Disallowed token in '+mod)
        # Group all targets under one prefix for exhaustive leanchecker coverage.
        code=re.sub(r'^import ('+'|'.join(mods)+r')$',r'import Single17.\1',code,flags=re.M)
        file=sub/(mod+'.lean')
        file.write_text(code)
        print('Building',file,flush=True)
        run('lean','-DwarningAsError=true','-o',file.with_suffix('.olean'),file)
    print('Kernel replay',flush=True)
    replay=run('leanchecker','--verbose','Single17',stdout=subprocess.PIPE).stdout
    print(replay,flush=True)
    if any('replaying Single17.'+m not in replay.splitlines() for m in mods):
        sys.exit('Incomplete kernel replay')
    names=['Gate.noP','Gate.palette_value','Gate.palette_irrational','Gate.value','Gate.irrational']
    cmds='import Single17.Transfer\nset_option format.width 1000\n'+''.join('#print axioms '+n+'\n' for n in names)
    report=run('lean','--stdin',input=cmds,stdout=subprocess.PIPE).stdout
    print(report)
    for name in names:
        prefix="'"+name+"' depends on axioms: ["
        lines=[x for x in report.splitlines() if x.startswith(prefix) and x.endswith(']')]
        if len(lines)!=1 or set(lines[0][len(prefix):-1].split(', '))-{'propext','Classical.choice','Quot.sound'}:
            if "'"+name+"' does not depend on any axioms" not in report.splitlines():
                sys.exit('Unexpected axiom dependencies for '+name)
