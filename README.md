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

### 6. A 26-label counterexample and improved lower bounds for the Turán densities of 3-graph cliques (`turan-3graph-cliques/`)
- **Preprint:** *A $26$-label counterexample and improved lower bounds for the Turán densities of $3$-graph cliques* (December 2026, `hexagon:2612.09762`).
- **Contents:** Standalone exact-arithmetic Python 3.9+ verifier (`paper/verify.py`, `paper/verify.sh`, `paper/crosscheck.py`, zero external packages or solvers) plus a pure Lean 4 (v4.37.1, zero Mathlib) formalization (`lean/`: `TuranK5.lean` and `TuranK5/`).
- **Verification:**
  ```sh
  cd turan-3graph-cliques/paper && python3 -I -B crosscheck.py && ./verify.sh
  cd ../lean && ./verify_lean.sh
  ```
- **Scope:** Exact integer and rational verification (`< 8s`) of the Ma–Zhao comparison benchmarks (published family and reweighted 13-class examples), the 4-line worked example, the 26-label and unit-weight counterexamples, the limiting and 552-label $K_5^{(3)}$ bounds ($\pi_5 > 3/4 + 3.8589895533 \cdot 10^{-12}$), the direct three-destination $K_6^{(3)}$ bound ($\pi_6 > 21/25 + 3.7288631 \cdot 10^{-14}$) and two-destination lift comparison, the analytic ($298$) and computer-assisted ($269$) sign-matrix bounds, the exterior density ceiling ($< 4.029026549 \cdot 10^{-12}$) and integer floor ($N \ge 141{,}375$), the exact $7/96$ edit distance and insertion-rigidity checks, and the five-slot/whole-destination tests. The pure Lean 4.37.1 companion formally verifies the deterministic 26-label $K_5^{(3)}$-free pattern (all $142{,}506$ five-multisets in the kernel), the strict bound for every $n \ge 3$, the disproof for all $k \ge 5$, and $c^* \le 4 - 37284/260929^3$, passing `leanchecker` replay across all 21 modules with 50 clean `#print axioms` reports, zero `sorry`, and zero `native_decide`.

### 7. Prescribing the algebraic degree of the uniform Turán density of a single 3-graph (`single-3graph-degrees/`)
- **Preprint:** *Prescribing the algebraic degree of the uniform Turán density of a single 3-graph* (December 2026, `hexagon:2612.10580v1`).
- **Contents:** Standalone exact-arithmetic Python 3.9+ verification suite (`verify.sh`, `verify_0A.py`, `verify_81.py`, `verify_1A.py`, `F17-81-edges.txt`, `deletions81.txt`) plus three Lean 4 (v4.37.1, Mathlib) formalizations (`lean_single17/`, `lean_degrees/`, and `lean_extras/`, 71 modules total, `verify_lean.sh`).
- **Verification:**
  ```sh
  cd single-3graph-degrees
  ./verify.sh
  ./verify_lean.sh
  ```
- **Scope:** Zero external packages, zero numerical solvers, exact integer and rational arithmetic; certifies the 17-vertex, 107-edge graph $F_{17}$ ($\pi_u(F_{17}) = (35+13\sqrt{13})/486$), its 81-edge inclusion-minimal subgraph $F^-$ (all 81 single-edge deletion $P_2$-colorings and rational-interval density gap $< 0.168184667$), all 29 modular irreducibility prime witnesses ($2 \le d \le 30$), the cubic parameter classification ($q \notin \{8,63\}$), the dimension-8 finite-field bounds through height 13, and the restricted tree-palette size lower bounds ($n \ge 14, 33$). All three Lean 4.37.1 suites pass `leanchecker --verbose` replay across all 71 modules and 582 public axiom checks (plus 2,695 total theorem declarations including private proofs in `lean_extras/`; `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`), formalizing **Theorems A, B, C, D, and Corollary 1** in full: Theorems B, D (every height $h \ge 1$ on $p^8 = O((2^h)^8)$ vertices + 3-adic valuation degree proof `(minpoly ℚ (a h)).natDegree = 2^h` + small fields on $7^{12}, 17^{11}$), and Corollary 1 (81-edge minimality, all 81 deletions, 3,082-clause LRAT refutation, fiber-lifting gap, vertex-deleted subgraphs) assume only Lamaison's palette theorem; Theorem C (`Jewel.theorem_C_full`, every $q \ge 1$) assumes only Lamaison + KKLT Theorem 16; and Theorem A (`Jewel.theorem_A`, every $d \ge 2$) assumes Lamaison + KKLT Theorem 16 + linear Hilbert irreducibility (`LinearHIT`).

### 8. Arbitrary algebraic degrees in the uniform Turán densities of hypergraph stars (`hypergraph-star-degrees/`)
- **Preprint:** *Arbitrary algebraic degrees in the uniform Turán densities of hypergraph stars* (December 2026).
- **Contents:** Standalone exact-arithmetic Python 3.9+ verification suite (`verify.sh`, `verify_0B.py`, `verify_1B.py`, `verify_ext.py`) plus a 6-module Lean 4 (v4.37.1, Mathlib) formalization (`lean/`: `Norm.lean`, `Binary.lean`, `Signs.lean`, `Derivative.lean`, `Quartic.lean`, `Link.lean`, `verify_lean.sh`).
- **Verification:**
  ```sh
  cd hypergraph-star-degrees
  ./verify.sh
  ./verify_lean.sh
  ```
- **Scope:** Zero external packages, zero numerical solvers, exact integer and rational arithmetic; certifies all 265 degree/value-degree instances ($4 \le k \le 8$, up to $r = 10^{100}+1$), 466 two-row exchange families, five-cycle comparisons, 171,416 off-support gradients, Runge pilots, shifted determinant certificates for $k = 5, 6$, 157 exhaustive residue checks for $d \in \{6, 10, 11\}$, and 84 modular-rank checks through $d = 32$. The 6 Lean 4.37.1 modules pass `leanchecker` replay with 21 clean `#print axioms` reports (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`), formalizing the 2-adic/norm algebraic-integer obstruction, binary-projection $\le d+1$ bound, transformed triple-sign word count $3j$, moment/derivative identities, and all-integer-$t$ quartic irreducibility for $k = 5$.

## License

MIT License (see [LICENSE](LICENSE)) for all code and Lean 4 formalizations in this repository.
