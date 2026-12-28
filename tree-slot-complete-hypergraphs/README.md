# Exact verification and Lean 4 companion

Companion code and Lean 4 formalization for *Tree-slot covers and biased links
for complete hypergraphs* (December 2026).

- `paper/` — standalone exact-arithmetic verification suite (Python 3.9+ stdlib
  and C++17 `-ftrapv`, zero floats, zero solver calls), plus `main.tex` and
  `main.pdf`.
- `lean/` — four Lean 4.37.1 modules (`Sharp.lean`, `Slots.lean`, `TrackC.lean`,
  `Pair.lean`) passing `leanchecker` kernel replay with 33 axiom reports (31
  using only `propext`, `Classical.choice`, `Quot.sound`; 2 using no axioms;
  zero `sorry` or `native_decide`). See [`lean/README.md`](lean/README.md).

## Running the exact-arithmetic suite

Run `./verify.sh` from `paper/` (or invoke it by path). The suite needs Python
3.9 or newer, a POSIX shell, and a C++17 compiler supporting `-ftrapv`. Set
`CXX` to override `c++`. All data are included. Verification uses no network,
solver, Python package installation or Lean installation.

```sh
cd paper
./verify.sh
./verify.sh --details
```

The first command prints the scoreboard. The second also prints intermediate
counts, fractions, and the catalogue intervals. The shell builds `seven.cpp`
with `-std=c++17 -O2 -ftrapv` in a temporary directory, runs it, and removes
the binary on exit. It runs the Python launcher with `-I -S -B`. Running
`verify.py` alone skips the seven-child C++ enumeration.

The Python launcher requires assertions and checks its own source and eight
modules for floating-point and complex literals. Keep the nine Python files
together. Additional top-level Python files fail the manifest check. Files
in subdirectories, including virtual environments, are ignored.

## Certificates (`paper/`)

| File | What it checks |
|---|---|
| `affine.py` | Eight-point seed, cyclic slot assignments, direct recounts, finite expansions and limiting formula |
| `slots.py` | Four-, five- (nonuniform comb `< 164.239612` limit / `< 164.239615` finite) and six-uniform (two-class depth split `< 1062.475139`) costs with finite errors, seed block lists, terminal accounting, the 17 finite tree witnesses, and the $k \ge 11$, $m \ge 3$, and $k \ge 47$ ($t_* < 2/3$) capacity compositions |
| `weighted.py` | Univariate signs, the polarized affine polynomial over 30 labelings and 19,692 terminal simplices, and the bounded-mass rank check on all 256 affine-root subsets |
| `gadgets.py`, `seven.cpp` | Pair blockers, pentagon identity and maximum relaxed child-color scores for $q$ from 2 through 7 |
| `catalogue.py` | Auxiliary conditional seed comparisons, 44 supplied block lists and five Steiner quadruple systems |
| `giraud.py` | Sharpness and unified stability polynomial identities on both sides of $t = 2/3$, endpoint-loss / swap-penalty / three-column identities, affine-7 Pareto counterexample, and two-destination six-vertex construction (`528167993/3429742096 < 0.154`) |
| `rotations.py` | Depth-sensitive circular construction, rotations and the elementary eight-vertex bound |
| `witnesses.py` | Projective and compressed six-vertex witnesses, permutation tests, seven-set counterexample for `arXiv:2009.12955v2`, improved circular scores, threshold-graph survivor counts through $n=6$, and pair-color witnesses through $k=12$ |

`records.txt` gives $n$, capacity, lower input, upper input and optional
base-24 edge codes. `sqs.txt` gives the order, cycle length and base blocks
of each design. The catalogue treats tabulated lower estimates as inputs.
The main bounds do not rely on those estimates.

## Running the Lean 4.37.1 companion

With Lean 4.37.1 and the matching mathlib build, run:

```sh
cd lean
./verify_lean.sh
```

`Sharp.lean` proves `Giraud.stability_identity`, `Giraud.unified_bound`,
`Giraud.sharp`, and `Giraud.finite_bound` for finite rational arrays with
replacement; `Slots.lean`, `TrackC.lean`, and `Pair.lean` formalize local
occupancy/capacity lemmas and selected rational comparisons. Neither verifier
checks R. Wang's external certificate (`hexagon:2612.09073v2`), which is
invoked only in Corollary 4.2.

## Reading the output

The scoreboard rounds upper bounds upward by integer division. In the finite
table, $t_*$ is $(k-1)^3 t(k,4)/24$. The four improved witnesses for $k=9$
through $12$ are separate from the finite tree table. Only five tree rows have
a matching index in [Sidorenko, §9](https://arxiv.org/pdf/2009.12955#page=16).

For [Proposition 6.1](https://arxiv.org/pdf/2009.12955#page=9) in
`arXiv:2009.12955v2`, put words `00, 01, 02, 20` in column zero of the first
layer and `00, 01, 02` in column zero of the second. The checker counts edges
among all 35 quadruples under each orientation. The counterexample concerns the
printed arXiv construction. The improved bound uses its own edge rule.

The weighted optimality certificate concerns the affine binary model with
the prescribed capacity charge and vanishing terminal mass condition.
It gives no global lower bound on $c_4$. The programs verify finite reductions,
counts and inequalities. The proofs of the reductions, averaging arguments,
asymptotic stability classification and passage to limits are mathematical
parts of the argument.
