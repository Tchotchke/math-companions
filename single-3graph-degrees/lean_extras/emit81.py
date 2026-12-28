"""Emit ordinary Lean proofs from the LRAT trace, or reproduce the trace with --trace.

Graph data comes from the same source the kernel checks. Nothing here is trusted.
"""
import ast
from pathlib import Path
from itertools import combinations, permutations
import sys

L = Path(__file__).resolve().parent
V = tuple(range(1,18))
row = next(line for line in (L/'Witness.lean').read_text().splitlines()
           if line.startswith('def Fminus '))
EDGES = ast.literal_eval(row.split(':=')[1].strip())

def constraints(V,E):
    # Positive literal l(i,j) asserts i precedes j, negative is its opposite.
    ids={e:k for k,e in enumerate(combinations(V,2),1)}
    def l(i,j):
        return ids[i,j] if i<j else -ids[j,i]
    for i,j,k in combinations(V,3):
        cyc=(l(i,j),l(j,k),l(k,i))
        yield cyc
        yield tuple(-p for p in cyc)
    L={(i,j):set() for i,j in permutations(V,2)}
    for e in E:
        for i,j,k in permutations(e):
            L[i,j].add(k)
    for i,j in permutations(V,2):
        # Edges aij, ibj forbid a<i<b<j (ij in positions 3 and 2).
        for a,b in permutations(sorted(L[i,j]),2):
            yield l(i,a),l(b,i),l(j,b)
        # Edges ijk, ikt, itu forbid i<j<k<t<u (three strict increases).
        for k in sorted(L[i,j]):
            for t in sorted(L[i,k]-{j}):
                for u in sorted(L[i,t]-{j,k}):
                    yield l(j,i),l(k,j),l(t,k),l(u,t)

idx=dict(enumerate(combinations(V,2),1))
def pair(l):
    return idx[l] if l>0 else idx[-l][::-1]
def prop(l):
    a,b=pair(l)
    return f'r {a} < r {b}'
def clause(C):
    return ' → '.join([prop(-l) for l in C]+['False'])

base=dict(enumerate(constraints(V,EDGES),1))
def orders(V,E):
    """DPLL with unit propagation. Bit i tracks clause i in each mask."""
    clauses=list(constraints(V,E))
    m=len(V)*(len(V)-1)//2
    occur=[0]*(2*m+1)  # negative indices encode negative literals
    lengths=[0]*5
    for i,clause in enumerate(clauses):
        lengths[len(clause)] |= 1 << i
        for p in clause:
            occur[p] |= 1 << i
    nodes=0
    learned = {}
    def record(C, hints):
        i = len(clauses)+len(learned)+1
        learned[i] = C
        print(i, *C, 0, *hints, 0)
        return i

    # Backward slice of the propagation trail. Learn only the decision
    # literals needed to force a conflict, listing reasons in forward order.
    def conflict(i, trail):
        hints = [i]
        need = {-q for q in base[i]}
        for q, reason in reversed(trail):
            if q in need:
                need.remove(q)
                need.update(-r for r in base[reason] if r != q)
                hints.append(reason)
        return record(sorted(-q for q in need), reversed(hints))

    # At entry there are no unit clauses. Each mask groups unsatisfied
    # clauses by the number of literals still undecided.
    def visit(S,p,two,three,four,trail):
        one=0
        nonlocal nodes
        nodes+=1
        while p:
            S.add(p)
            # Satisfy clauses containing p and shorten those containing -p.
            pos,neg=occur[p],occur[-p]
            if one & neg:
                return conflict((one & neg).bit_length(), trail)
            same=~(pos|neg)
            one=(one & same) | (two & neg)
            two=(two & same) | (three & neg)
            three=(three & same) | (four & neg)
            four &= same
            if not one:
                break
            clause=clauses[one.bit_length()-1]
            p=next(q for q in clause if -q not in S)
            trail.append((p, one.bit_length()))
        assert two|three|four
        # Score only unassigned literals, with the weights of Lemma 6.
        counts=[0]*(2*m+1)
        for mask,weight in ((two,36),(three,6),(four,1)):
            while mask:
                i=mask.bit_length()-1
                mask ^= 1 << i
                for q in clauses[i]:
                    if -q not in S:
                        counts[q]+=weight
        p=max(range(1,m+1),key=lambda p:(counts[p]+1)*(counts[-p]+1))
        left = visit(S.copy(),p,two,three,four,trail.copy())
        right = visit(S,-p,two,three,four,trail)
        if -p not in learned[left]:
            return left
        if p not in learned[right]:
            return right
        C = (set(learned[left]) | set(learned[right])) - {p,-p}
        return record(sorted(C), [left, right])

    root = visit(set(),0,*lengths[2:],[])
    assert not learned[root] and nodes == 1133 and len(clauses) == 3082

if sys.argv[1:] == ['--trace']:
    orders(V, EDGES)
    sys.exit(0)

learn={}
for line in (L/'order81.lrat').read_text().splitlines():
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
                print(f'private theorem {edge(*e)} : Edge Fminus',*e,':= by decide +kernel')
    for i in sorted(used):
        if i in base:continue
        C,hints=learn[i]
        print(f'private theorem d{i} (r : Nat → Int) (h : Avoids Fminus r) : {clause(C)} := by')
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
    print('theorem noP81 : ¬ Good Fminus P := by\n  intro g\n  obtain ⟨r,h⟩ := avoid g')
    print(f'  exact d{max(learn)} r h\nend Gate')

emit_order()
