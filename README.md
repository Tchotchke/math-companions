# Companion Code and Formalizations

Public companion repository for extremal combinatorics preprints by Matthew Teschke.

## Projects

### Uniform Turán densities of stars (`uniform-turan-stars/`)
- **Preprint:** *Uniform Turán densities of stars* (December 2026).
- **Contents:** Complete Lean 4 (v4.37.1, Mathlib) formalization (`UniformStars/`) plus the standalone 51-line Python finite verifier (`verify.py`) from Appendix A.
- **Verification:**
  ```sh
  cd uniform-turan-stars
  python3 -I -B -W error verify.py
  ./verify_lean.sh
  ```
- **Scope:** Zero `sorry`, zero `native_decide`, pure kernel verification of all $64^3 = 262{,}144$ four-leaf patterns, `leanchecker` kernel replay across all 7 modules, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Lamaison's palette upper bound for hypergraphs is taken as an explicit hypothesis (`LamaisonPaletteUpperBound`) for the hypergraph upper bound in Theorem 1.

## License

MIT License (see [LICENSE](LICENSE)) for all code and Lean 4 formalizations in this repository.
