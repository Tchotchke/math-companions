# Parity and cubic irrationality in the uniform Turán densities of stars

Standalone exact-arithmetic verifier for *Parity and cubic irrationality in the uniform Turán densities of stars* (Matthew Teschke, December 2026).

## Verification

Requires Python 3.9+ (standard library only, zero external packages, zero solvers, AST-enforced zero floating-point or complex literals across all 11 shipped Python modules):

```sh
./verify.sh
```

Runtime: ~12 seconds. Certifies:
- **Theorem A & general $k \ge 4$:** generating-function/Stirling identities, raw label counts, graph inclusion-exclusion counts, sufficient cutoffs, Hall/permutation losses, and $k=5$ balanced-marginal certificates (`palette.py`, `general.py`).
- **Theorem B (effective odd $r \ge 10^8$):** cubic irreducibility and degree-3 identities, all 5,056 off-support tags in both orientations at $r=5,7,9,11$, and every exact rational endpoint inequality for $q \le 10^{-8}$ (`odd.py`, `extensions.py`).
- **Theorem C ($r \ge 22$ parity iff) & small cases:** all 64 failed-test patterns, both mean polytopes, all 64 central quadratic forms, all 107,311 subdivision boxes, $r=23$ strictness margins (`847/66125`, `3503/264500`), $r \ge 54$ independent proof, $r=20$ local-price obstruction (`421/4800`), shared-partition $r=3,4$ optima (`54/343`, `15/64`), and the 37,738-palette 3-color census (`quartic.py`, `mean.py`, `boxes.py`, `hall.py`, `small.py`, `census.py`, `extensions.py`).
