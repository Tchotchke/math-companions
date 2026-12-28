# Companion Code and Formalizations

Public companion repository for extremal combinatorics preprints by Matthew Teschke.

## Projects

### 1. Uniform Turán densities of stars (`uniform-turan-stars/`)
- **Preprint:** *Uniform Turán densities of stars* (December 2026).
- **Contents:** Complete Lean 4 (v4.37.1, Mathlib) formalization (`UniformStars/`) plus the standalone 51-line Python finite verifier (`verify.py`) from Appendix A.
- **Verification:**
  ```sh
  cd uniform-turan-stars
  python3 -I -B -W error verify.py
  ./verify_lean.sh
  ```
- **Scope:** Zero `sorry`, zero `native_decide`, pure kernel verification of all $64^3 = 262{,}144$ four-leaf patterns, `leanchecker` kernel replay across all 7 modules, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Lamaison's palette upper bound for hypergraphs is taken as an explicit hypothesis (`LamaisonPaletteUpperBound`) for the hypergraph upper bound in Theorem 1.

### 2. Projective planes, partite links and generalized daisies (`projective-planes-daisies/`)
- **Preprint:** *Projective planes, partite links and generalized daisies* (December 2026).
- **Contents:** Unconditional Lean 4 (v4.37.1, Mathlib) formalization (`Daisies/`) of Theorems A–D, Corollaries 1–3, Lemmas 1–3, and Bruck–Ryser, plus the standalone exact-arithmetic Python 3.8+ verification script (`verify.py`, `verify.sh`) using only the Python standard library.
- **Verification:**
  ```sh
  cd projective-planes-daisies
  ./verify.sh
  ./verify_lean.sh
  ```
- **Scope:** Zero `sorry`, zero `native_decide`, zero external hypotheses, `leanchecker` kernel replay across all 7 modules + root `Daisies`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Lemma 3 is formalized for arbitrary finite weighted probability spaces (`[Fintype V]`), covering all applications in the paper. The independent Python script additionally checks all rational arithmetic, the 7,200 canonical / 131,072 raw six-vertex cover, small-graph identities, cyclic-deletion sharpness examples, $\mathrm{PG}(2,q)$, and Table 5 crossovers.

### 3. Parity and cubic irrationality in the uniform Turán densities of stars (`parity-cubic-stars/`)
- **Preprint:** *Parity and cubic irrationality in the uniform Turán densities of stars* (December 2026).
- **Contents:** Standalone exact-arithmetic Python 3.9+ verification suite (`verify.sh` and 11 stdlib-only modules) checking all finite certificates for Theorems A, B (effective odd $r \ge 10^8$), and C ($r \ge 22$ parity iff), Corollaries 1–3, and Appendices A–C.
- **Verification:**
  ```sh
  cd parity-cubic-stars
  ./verify.sh
  ```
- **Scope:** AST-enforced zero floating-point or complex literals across all 11 Python files, zero external packages, zero solvers (`~12s`); certifies all 107,311 subdivision boxes, 64 central quadratic forms, both mean polytopes, 5,056 tag derivatives in both orientations, exact $q = 10^{-8}$ endpoint inequalities, 37,738 three-color palettes, and $k = 5$ balanced-marginal certificates.

### 4. Tree-slot covers and biased links for complete hypergraphs (`tree-slot-complete-hypergraphs/`)
- **Preprint:** *Tree-slot covers and biased links for complete hypergraphs* (December 2026).
- **Contents:** Standalone exact-arithmetic Python 3.9+ / C++17 (`-ftrapv`) verification suite (`paper/verify.sh`, 9 stdlib-only Python modules, `seven.cpp`, seed catalogues) plus a 4-module Lean 4 (v4.37.1, Mathlib) companion (`lean/`: `Sharp.lean`, `Slots.lean`, `TrackC.lean`, `Pair.lean`).
- **Verification:**
  ```sh
  cd tree-slot-complete-hypergraphs/paper && ./verify.sh
  cd ../lean && ./verify_lean.sh
  ```
- **Scope:** Zero floating-point or complex literals across all 9 Python modules (`.venv`-safe flat manifest), zero external packages, zero solvers (`~12–15s`); certifies $c_4 < 15.294625115$ (plus weighted affine optimality across 19,692 terminal simplices, 256 affine-root rank subsets, and $q=7$ enumeration), $c_5 < 164.239612$ limit / $< 164.239615$ finite, $c_6 < 1062.475139$, Giraud sharpness & unified stability polynomial identities + affine-7 Pareto counterexample, and all finite $k = 6 \dots 25$, $t(3m+1,4) < 0.635648104476/m^3$ ($m \ge 3$), $t_*(k,4) < 0.698255613$ ($k \ge 11$), and $t_*(k,4) < 0.665014565 < 2/3$ ($k \ge 47$) bounds (including `arXiv:2009.12955` Prop. 6.1 orientation counterexample). The 4 Lean 4.37.1 modules pass `leanchecker` replay with zero `sorry`, zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only (33 axiom reports; `Sharp.lean` includes `Giraud.stability_identity` and `Giraud.unified_bound`, plus local occupancy/capacity lemmas and exact rational comparisons).

### 5. Codegree barriers for two-part and binary tetrahedron-free palettes (`codegree-k4-palettes/`)
- **Preprint:** *Codegree barriers for two-part and binary tetrahedron-free palettes* (December 2026).
- **Contents:** Standalone exact-arithmetic Python 3.9+ / C++17 (`-ftrapv`) verification suite (`verify.sh` and 19 self-contained certificate sources in `cert/`).
- **Verification:**
  ```sh
  cd codegree-k4-palettes
  ./verify.sh        # full replay (~85s)
  ./verify.sh --fast # skips 4-color simplex C++ replay (~50s)
  ```
- **Scope:** Zero external packages, zero numerical solvers, stdlib `fractions.Fraction` + `-ftrapv` signed integer arithmetic; certifies the three-cross-color ($73$ orbits, $319$ closed simplices, $Q \le 4/9$) and four-cross-color ($1{,}739$ orbits, $25{,}223$ closed simplices, $Q \le 1$) two-part product-deficit theorems, the $144$-branch fair-binary $M \in \{3,4\}$ case check, the $102{,}152$ marked-triangle profiles, the $640$ surviving induced-$P_4$ matching tuples across $12$ patterns, the equal-weight $M \le 18$ certificates and $27$-block local obstruction, and all Appendix A finite censuses and counterexamples.

## License

MIT License (see [LICENSE](LICENSE)) for all code and Lean 4 formalizations in this repository.
