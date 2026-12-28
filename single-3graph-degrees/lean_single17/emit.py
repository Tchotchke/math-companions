"""Emit ordinary Lean proof terms from the discovery trace. Only Lean checks these."""
from pathlib import Path
from itertools import combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_0A import V, EDGES, constraints, A_DIGITS, B_DIGITS, Q11, G2
L=Path(__file__).resolve().parent
def emit_graph():
    print('import Model\nnamespace Gate\nset_option maxRecDepth 4096\nset_option maxHeartbeats 4000000')
    print('def graph : List Triple := [',','.join(map(str,EDGES)),']')
    # Pair tables indexed by 18*i+j. Defaults only affect unused entries.
    for name,digits in [('A',A_DIGITS),('B',B_DIGITS)]:
        tab=[0]*324
        for (i,j),a in zip(combinations(V,2),digits):tab[i*18+j]=int(a)
        print(f'def table{name} : List Nat := {tab}')
        print(f'def p{name} (i j : Nat) : Nat := table{name}[18*i+j]?.getD 0')
    print('end Gate')

idx=dict(enumerate(combinations(V,2),1))
def pair(l):
    return idx[l] if l>0 else idx[-l][::-1]
def prop(l):
    a,b=pair(l)
    return f'r {a} < r {b}'
def clause(C):
    return ' → '.join([prop(-l) for l in C]+['False'])

base=dict(enumerate(constraints(V,EDGES),1))
learn={}
for line in (L/'order.lrat').read_text().splitlines():
    if ' d ' in line:continue
    i,*row=map(int,line.split())
    z=row.index(0)
    assert i not in base and i not in learn and row[-1]==0
    learn[i]=row[:z],row[z+1:-1]
used=set()
def use(i):
    if i in used:return
    used.add(i)
    if i in learn:
        for j in learn[i][1]:use(j)
use(max(learn))
def edge(*e):
    return 'e'+'_'.join(map(str,e))
def base_proof(C):
    pairs=[pair(-l) for l in C]
    (x,y),(a,b),(c,d)=pairs[:3]
    if len(C)==3 and len(set(sum(pairs,())))==3:
        if y==a:
            assert b==c and d==x
            return f'cycle3 (r:=r) {x} {y} {b}'
        assert y==c and d==a and b==x
        return f'(fun l m n => cycle3 (r:=r) {x} {y} {d} l n m)'
    assert y==a and b==c
    if len(C)==3:
        return f'h.short {x} {y} {b} {d} {edge(x,y,d)} {edge(y,b,d)}'
    t,u=pairs[-1]
    assert d==t
    return f'h.long {x} {y} {b} {t} {u} {edge(x,y,b)} {edge(x,b,t)} {edge(x,t,u)}'
def emit_order():
    print('import Witness\nnamespace Gate\nset_option maxRecDepth 4096\nset_option maxHeartbeats 4000000')
    from itertools import permutations
    proofs={i:base_proof(base[i]) for i in used if i in base}
    needed=set(' '.join(proofs.values()).split())
    for t in EDGES:
        for e in permutations(t):
            if edge(*e) in needed:
                print(f'private theorem {edge(*e)} : Edge graph',*e,':= by decide +kernel')
    for i in sorted(used):
        if i in base:continue
        C,hints=learn[i]
        print(f'private theorem d{i} (r : Nat → Int) (h : Avoids graph r) : {clause(C)} := by')
        known={-p:f'a{j}' for j,p in enumerate(C)}
        if C:print('  intro',*known.values())
        for j,k in enumerate(hints):
            D=base[k] if k in base else learn[k][0]
            left=[p for p in D if -p not in known]
            args=' '.join(known.get(-p,'v') for p in D)
            term=(proofs[k] if k in base else f'd{k} r h')+' '+args
            if not left:
                print(f'  exact {term}')
                break
            p,=left
            a,b=pair(p)
            assert p not in known
            print(f'  have u{j} := flipLt h {a} {b} (by decide) (fun v => {term})')
            known[p]=f'u{j}'
        else:raise AssertionError('missing contradiction')
    assert not learn[max(learn)][0]
    print('theorem noP : ¬ Good graph P := by\n  intro g\n  obtain ⟨r,h⟩ := avoid g')
    print(f'  exact d{max(learn)} r h\nend Gate')

emit_graph() if sys.argv[1]=='graph' else emit_order()
