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
- **Contents:** Standalone exact-arithmetic Python 3.8+ verification script (`verify.py`, `verify.sh`) using only the Python standard library.
- **Verification:**
  ```sh
  cd projective-planes-daisies
  ./verify.sh
  ```
- **Scope:** Audits all divisions in the AST, checks exact rational identities and stability/separation bounds, exhaustively tests the 7,200 canonical / 131,072 raw six-vertex implication cover, verifies the pairing identities and transfer estimates on all 1,099 labeled graphs ($n \le 5$) and 1,042 labeled 3-graphs ($3 \le n \le 5$), checks 9 cyclic-deletion linear-stability sharpness examples, constructs $\mathrm{PG}(2,q)$ for $q \in \{2,3,5,7\}$, and checks all Table 5 crossovers. Does not formally verify the combinatorial or limiting arguments in a proof assistant.

## License

MIT License (see [LICENSE](LICENSE)) for all code and Lean 4 formalizations in this repository.
