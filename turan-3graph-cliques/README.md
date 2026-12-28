# Exact verification and Lean 4 companion

Companion code and pure Lean 4 formalization for *A $26$-label counterexample
and improved lower bounds for the Turán densities of $3$-graph cliques*
(December 2026).

- `paper/` — standalone exact-arithmetic Python 3.9+ verifier (`verify.py`,
  `verify.sh`), static manuscript auditor (`crosscheck.py`), plus `main.tex`
  and `main.pdf`. Zero external packages or solvers.
- `lean/` — pure Lean 4.37.1 formalization (zero external dependencies, no
  Mathlib) verifying the deterministic 26-label $K_5^{(3)}$-free pattern
  (`pattern26_k5_free`, all 142,506 five-multisets in kernel), the strict
  density bound for every $n \ge 3$ (`turan_k5_ex_all_n`), the disproof for
  all $k \ge 5$ (`turan_all_k_disproof`), and `cstar_upper`, passing
  `leanchecker` kernel replay across all 21 modules with 50 clean axiom reports
  and zero `sorry` / `native_decide`. See [`lean/README.md`](lean/README.md).

## Running the exact-arithmetic suite

```sh
cd paper
python3 -I -B crosscheck.py
./verify.sh
```

`verify.py` uses only Python's standard library (`fractions.Fraction` and exact
integer arithmetic), requires no network or solvers, and finishes in under 10
seconds. `crosscheck.py` independently audits all printed numbers, fractions,
tables, labels, references, figures, and bibliography entries in `main.tex`
against `verify.py`.

## Running the Lean 4.37.1 formalization

With Lean 4.37.1 (`elan` / `lake`) installed, run:

```sh
cd lean
./verify_lean.sh
```

This builds the project with `--wfail`, replays every module through
`leanchecker`, verifies all 50 `#print axioms` reports, and scans the sources
for `sorry`, `admit`, `axiom`, and `native_decide`.
