# Projective planes, partite links and generalized daisies

Lean 4 formalization and standalone exact-arithmetic verification companion for *Projective planes, partite links and generalized daisies* (Matthew Teschke, December 2026).

## 1. Lean 4 Formalization (100% Unconditional)

Lean and Mathlib are pinned to `v4.37.1`. With [elan](https://github.com/leanprover/elan) installed, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
./verify_lean.sh
```

`verify_lean.sh` performs four checks:
1. `lake build` with warnings treated as errors across all 7 modules + root `Daisies`.
2. Independent Lean kernel replay of every module with `leanchecker`.
3. Transitive `#print axioms` audit across all 13 top-level theorems confirming exclusive use of Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — **zero `sorry`, zero `native_decide`, zero external hypotheses, zero custom axioms**.
4. Source scan confirming zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.

**Scope.** Every principal theorem and corollary in the paper (Theorems A–D, Corollaries 1–3, Lemmas 1–2, and Bruck–Ryser including orders 6 and 33) is formalized unconditionally with zero external hypotheses. Lemma 3 (`lemma_3_two_graph_pairing`) is formalized for arbitrary finite weighted probability spaces (`[Fintype V]`), which covers every application in the paper; the paper's general measure-space extension is not formalized.

### Module Map

| Module | Paper Section | Principal Results |
|---|---|---|
| `Daisies/Defs.lean` | Sections 1–2 | Hypergraphs, daisy-freeness, partite links, Turán & positive codegree limits, blow-ups, `(W)`, cloning, Lemma 1 greedy partition `(G)`, weighted Turán, neighborhood count `(N)` |
| `Daisies/Constructions.lean` | Sections 3.2, 5.6, 6 | `ProjectivePlane`, Desarguesian $\mathrm{PG}(2,q)$ for all prime powers, Goldwasser's recursive construction, Ellis–Ivan–Leader $r$-uniform basis construction, and a full axiom-free proof of **Bruck–Ryser** (`no_plane_six`, `no_plane_mod36`, `no_plane_33`) |
| `Daisies/Stability.lean` | Sections 3.1, 4 | Common 4-vertex count `(P)`/`(Q)`, variance cancellation, **Lemma 2** quantitative stability (`lemma_2_quantitative_stability`), and **Theorem A** upper bound ($t \ge 32$) |
| `Daisies/Intermediate.lean` | Appendix A | **Theorem D** quadratic and rational bounds ($t \ge 3, r \ge 3$) and exact crossovers against Luo's $U(r,q)$ at $t = 16$ ($r=3$), $t = 18$ (every $r \ge 4$), and $t = 17$ (rational) |
| `Daisies/Separation.lean` | Section 5 | Link pruning, frozen labels, 6-vertex lower/upper bounds, direct kernel-checked logical proofs of Tables 2–4, and **Theorem B** ($\Theta(t^{-3})$ separation for $t \ge 32, r \ge 4$) |
| `Daisies/EqualityStability.lean` | Section 6 | Plane extraction from `(E)`, **Lemma 3** two-graph pairing (finite weighted spaces), Luo's identity + `(F)` + `(T)` + `(I)`, **Theorem C** ($\gamma^+_2(D_{3,8}) < 36/43$, $\pi(D_{3,35}) < 1089/1124$), **Corollary 1** ($t \ge 3$), **Corollary 2** (positive codegree & recursive ordinary-density edit stability), and **Corollary 3** (optimal linear stability + cyclic-deletion sharpness) |
| `Daisies/Main.lean` | All | Clean top-level unconditional exports: `theorem_A`, `theorem_B`, `theorem_C`, `corollary_1`, `corollary_1_iff`, `corollary_2`, `corollary_3`, `theorem_D` |

## 2. Independent Exact-Arithmetic Python Verifier

Requires Python 3.8 or later (standard library only; zero floating-point arithmetic, zero external dependencies).

```sh
./verify.sh
```

This runs `python3 -I -B -W error verify.py`, independently auditing all divisions in its AST and verifying the rational identities, stability/separation constants, the 7,200 canonical / 131,072 raw six-vertex implication cover, all 1,042 labeled 3-graphs ($3 \le n \le 5$) and 1,099 labeled graphs ($1 \le n \le 5$), 9 cyclic-deletion sharpness examples, Bruck–Ryser arithmetic at $q = 6, 33$, explicit $\mathrm{PG}(2,q)$ constructions for $q \in \{2,3,5,7\}$, and Table 5 crossovers.
