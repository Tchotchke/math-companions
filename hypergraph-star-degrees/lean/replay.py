"""Fresh build, prefix-wide kernel replay, and explicit public axiom checks."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

SRC = Path(__file__).resolve().parent


def packages():
    override = os.environ.get('MATHLIB_PACKAGES')
    if override:
        return Path(override).expanduser().resolve()
    # Prefer a local Lake project, then a nearby project in the same workspace.
    roots = [SRC, *list(SRC.parents)[:4]]
    candidates = [path/'.lake/packages' for root in roots for path in (root, root/'lean')]
    for root in roots[2:]:
        if root != root.parent and root != Path.home():
            candidates.extend(sorted(root.glob('*/lean/.lake/packages')))
    for path in candidates:
        mathlib = path/'mathlib'
        pin = mathlib/'lean-toolchain'
        if ((mathlib/'.lake/build/lib/lean/Mathlib').is_dir() and pin.is_file()
                and pin.read_text().strip().split(':')[-1] == 'v4.37.1'):
            return path.resolve()
    sys.exit('Set MATHLIB_PACKAGES to a .lake/packages directory with built Mathlib v4.37.1')


PACKAGES = packages()
MODULES = ['Norm', 'Binary', 'Signs', 'Derivative', 'Quartic', 'Link']
NAMES = ['Spine.'+n for n in (
    'half_integral noncollapse binary_bound recursion word_formula triple_signs '
    'indicator_spec successful_card sign_choices moment_identity derivative_rule '
    'derivative4 derivative5 derivative6 translate quartic_irreducible quartic_degree '
    'quartic_no_root quartic_no_split quartic_eval quartic_critical').split()]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(*args, **kw):
    for attempt in range(3):
        result = subprocess.run(args, text=True, stderr=subprocess.PIPE, **kw)
        if result.stderr:
            print(result.stderr, file=sys.stderr, end='', flush=True)
        if not result.returncode:
            return result
        diagnostic = (result.stdout or '') + result.stderr
        if result.stdout:
            print(result.stdout, flush=True)
        transient = any('failed to read file' in line and str(PACKAGES) in line
                        and 'Input/output error' in line for line in diagnostic.splitlines())
        if not transient or attempt == 2:
            result.check_returncode()
        print('Retrying after Mathlib cache read error', file=sys.stderr, flush=True)
        time.sleep(2)


def capture(*args, **kw):
    result = run(*args, stdout=subprocess.PIPE, **kw).stdout
    print(result, flush=True)
    return result.splitlines()


def clean_axioms(lines, name):
    if "'"+name+"' does not depend on any axioms" in lines:
        return True
    prefix = "'"+name+"' depends on axioms: ["
    matches = [s for s in lines if s.startswith(prefix) and s.endswith(']')]
    return len(matches) == 1 and set(matches[0][len(prefix):-1].split(', ')) <= ALLOWED


if not (PACKAGES/'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
    sys.exit('Set MATHLIB_PACKAGES to a .lake/packages directory with built Mathlib v4.37.1')
if {f.stem for f in SRC.glob('*.lean')} != set(MODULES):
    sys.exit('Lean module inventory mismatch')
if clean_axioms(["'Spine.test' depends on axioms: [propext, sorryAx]"], 'Spine.test'):
    sys.exit('Axiom negative control failed')

with tempfile.TemporaryDirectory(prefix='spinestars-') as tmp:
    os.chdir(tmp)
    libs = sorted(PACKAGES.glob('*/.lake/build/lib/lean'))
    os.environ['LEAN_PATH'] = os.pathsep.join([tmp]+[str(p.resolve()) for p in libs])
    version = capture('lean', '--version')
    if not version or not version[0].startswith('Lean (version 4.37.1,'):
        sys.exit('Expected Lean 4.37.1')
    sub = Path('SpineStars')
    sub.mkdir()
    for mod in MODULES:
        code = (SRC/(mod+'.lean')).read_text()
        if re.search(r'\b(sorry|native_decide|admit|axiom|unsafe)\b', code):
            sys.exit('Disallowed token in '+mod)
        # Namespace only local imports so leanchecker can replay all six together.
        code = re.sub(r'^import ('+'|'.join(MODULES)+r')$', r'import SpineStars.\1',
                      code, flags=re.M)
        file = sub/(mod+'.lean')
        file.write_text(code)
        print('Building', file, flush=True)
        run('lean', '-DwarningAsError=true', '-o', file.with_suffix('.olean'), file)
    print('Kernel replay', flush=True)
    replay = capture('leanchecker', '--verbose', 'SpineStars')
    if any('replaying SpineStars.'+m not in replay for m in MODULES):
        sys.exit('Incomplete kernel replay')
    commands = ''.join('import SpineStars.'+m+'\n' for m in MODULES)
    commands += 'set_option format.width 1000\n'
    commands += ''.join('#print axioms '+n+'\n' for n in NAMES)
    report = capture('lean', '--stdin', input=commands)
    for name in NAMES:
        if not clean_axioms(report, name):
            sys.exit('Unexpected axiom dependencies for '+name)
    print('Lean PASS (%d modules, %d axiom checks)' % (len(MODULES), len(NAMES)))
