# A 26-label counterexample for the 3-uniform Turán problem

For every $n\ge3$, `TuranK5.turan_k5_ex_all_n` proves
\[
4N^3\operatorname{ex}(n,K_5^{(3)})>(3N^3+9321)\binom n3,\qquad N=260929.
\]
The excess over $3/4$ is greater than $9321/(4N^3)>1.3117\times10^{-13}$ at every finite order in this range. The asymptotic lower bound is non-strict at the exact endpoint.

## Reproduce the audit

With the pinned Lean 4.37.1 toolchain installed, run `./verify_lean.sh` in this directory. The proof uses only Lean and Std. The data are included in the Lean sources. With the toolchain installed the audit runs offline, without Python, Mathlib, external solvers or files outside this directory. Use `import TuranK5` and `open TuranK5` to inspect it.

The verifier runs `lake --wfail build`, checks `lake env leanchecker --verbose TuranK5` against every project source, prints 50 theorem types and checks the full dependency lists. It allows only `propext`, `Classical.choice` and `Quot.sound`. It scans Lean sources for `sorry`, `admit`, `axiom`, `native_decide` and `unsafe`. A successful run ends with `PASS  Verified 21 modules and 50 dependency reports.`

## Scope

The formal results cover the first 26-label example, its blow-ups and deletion argument, the larger-clique construction and the resulting bound on $c^*$. The stronger limiting profile bounds, the conditional label minimum, the exterior estimates and the link barriers are separate mathematical results outside this formalization.

## Proof guide

- [Defs](TuranK5/Defs.lean) stores a Boolean table on `Fin n`. Only entries with $a<b<c$ define edges. The recursive sums count increasing positions in `List.finRange n` exactly once. `isK5Free_iff` identifies the ten explicit tests with the general increasing-map definition. [Extremal](TuranK5/Extremal.lean) proves the complete count, the upper bound and attainment of `ex n k` for $k\ge3$.
- [Pattern26](TuranK5/Pattern26.lean) checks the omission rule against [Data](TuranK5/Data.lean), including 269 arrows, 840 distinct triples and all diagonals. The kernel verifies the four-label prefixes and tests every possible fifth label in one mask intersection, covering all 142,506 multisets. Missing ordered mass is $P=4441268793433942$ and $N^3-4P=9321$.
- [Blowup](TuranK5/Blowup.lean) assigns $w_iM$ consecutive vertices to label $i$. [Count](TuranK5/Count.lean) counts the distinct and doubled labels separately. For every $M$, `blowup26_k5_free` proves freeness and `blowup26_edgeCount` proves
  \[
  6e(H_M)+102126306867M^2=13323806380311147M^3.
  \]
- [Main](TuranK5/Main.lean) proves the full strict margin for every $M\ge1$. In [Deletion](TuranK5/Deletion.lean) each triple survives exactly $m-3$ of the $m$ vertex deletions. Some deletion therefore preserves a strict density bound. Iterating gives `turan_k5_all_n` for every $n\ge3$. The weaker statements with numerator $9320$ follow from the same inequalities.
- `turan_k5_rational`, `turan_k5_ex` and `turan_k5_epsilon` also give the eventual statements via isolated vertices. For nonnegative $p/q$ below the endpoint, [Family](TuranK5/Family.lean) uses the sufficient threshold $N(q\cdot102126306867+7pN^3+1)$. All rational comparisons use integer cross multiplication.

## Larger cliques

[Join](TuranK5/Join.lean) includes every crossing triple. For $r\ge1$, `turan_kk_asymptotic_disproof` gives every rational bound below $1-P/(r^2N^3)$ for $k=4r+1$.

For each $k\ge5$, [AllK](TuranK5/AllK.lean) proves a fixed strict improvement over $1-4/(k-1)^2$ for all sufficiently large $n$. The even cases start from a separate [six-clique witness](TuranK5/Six.lean) with 12 fixed labels and 300 matched pairs. Six vertices occupy at most six pairs. The kernel checks those cases, and [Differences](TuranK5/Differences.lean) proves the fourth forward difference of the cubic mass vanishes. Joining an empty block raises the forbidden clique size by two.

`cstar_upper` proves that for every rational $p/q>16P/N^3$, for all sufficiently large $k$ and then all sufficiently large $n$,
\[
q(k-1)^2\left(\binom n3-\operatorname{ex}(n,K_k^{(3)})\right)<p\binom n3.
\]
This bounds the iterated upper limit by $16P/N^3=4-37284/N^3<4-2.098\times10^{-12}$. The formal statements use eventual inequalities and require no assumption about convergence.
