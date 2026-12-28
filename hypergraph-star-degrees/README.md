# Arbitrary algebraic degrees in the uniform Turán densities of hypergraph stars

Matthew Teschke, December 2026. Run the commands below from this directory.
Both replays use the files here and installed dependencies. They run offline,
without an optimizer or precomputed data from the paper.

## Exact arithmetic

Use Python 3.9 or later with the standard library. Leave assertions enabled.

```sh
./verify.sh
./verify.sh --cutoff 7
```

The full run ends with `Exact replay PASS`. The second command only evaluates
an upper bound for the arithmetic cutoff of Theorem B. It accepts any integer
uniformity at least four. For seven the bound is `2^428008676004781`.
It does not enumerate orders or bound the threshold for optimality.

- `verify_ext.py` runs first. It computes the moments by a differential
  equation and, for the new residue and rank checks, by a separate
  binomial expansion. It checks all four even classes modulo 8 in the
  quartic center obstruction, the polynomial gcds over the field of
  two elements and the power-map gcds
  for degrees 3, 7, 9 and 15, and `P_{8,2}(1/2) = -865/128`.
- `verify_1B.py` constructs the critical polynomials from Stirling numbers,
  tests Runge auxiliaries, checks height bounds and reconstructs the
  shifted determinant certificates. Its final step runs `verify_0B.py`.
- `verify_0B.py` checks 265 degree instances, prime-power congruences,
  cycle closures, triangle witnesses, five-cycle competitors, 466 two-row
  families and 171,416 off-support derivatives.

The extension checks can also be run alone with `python3 -IB verify_ext.py`.
They count 124 sign palettes and check the reversal orbits for uniformities
4 through 8. They test the coefficient signs and the identity at 1 on
992 examples, the shifted Eisenstein conditions on 256 examples, and
the following valuations of the Section 9 determinant.

| Degree d | t = 2 | t = 4 | t = 6 | t = 24 |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 16 | 22 | 16 | 28 |
| 8 | 93 | 121 | 93 | 149 |
| 16 | 440 | 560 | 440 | 680 |

For k = 5 and 6 both implementations reconstruct the entire shifted
determinants. The extension uses monic reduction in the scaled variable
and interpolates at shifts 14 and 6 directly. The original uses the
integer reduction of Section 9 and shifts after interpolation. Both find
55 and 111 strictly negative coefficients, respectively, and check all
earlier positive even arguments. These are independent certificates.
The proof of Theorem C in Section 10 uses no value determinants.

### Residues and modular ranks

For Section 10.6, `verify_ext.py` expands `(2 exp(z) - 1)^(t/2)` by the
binomial theorem. It builds the critical polynomial from the moment
coefficients and compares both `N` and `P` with the differential-equation
calculation. The following checks cover every admissible residue class.
The coefficients of `P` are integer polynomials in `t`, and positive even
representatives cover every class modulo an odd integer.

| Degree d | Classes of t | What is checked |
| ---: | --- | --- |
| 11 | All 121 modulo 121 | Reduction modulo 11 and the nonzero residues of `P(-1)/11` modulo 11 |
| 10 | All 25 modulo 25 | Fifth powers modulo 5 and remainders modulo 25 for the specified monic lifts |
| 10 | 0 and 2 modulo 4 | Binary factorization, irreducibility of the quartic and its two remainders modulo 4 |
| 6 | All 9 modulo 9 | Factor tests in classes 0 and 1 modulo 3, and the expansion at 1 in class 2 |

The same binomial expansion supplies 84 rank tests. For each of
`d = 6, 8, 10, 11, 16` the tests use every even `t` from 2 through 32.
For `d = 32` they use `t = 2, 4, 6, 24`. At each pair, modular elimination
checks that the residues of `N^i D^(d-1-i)` modulo `P` for `0 <= i < d`
have rank `d` modulo 1009. This prime preserves the degree of `P` in every case.
This certifies independence over the rationals for those inputs only.

Polynomial vectors use increasing powers. In the arithmetic routines
of the original scripts, `n` is the paper's degree `d = k - 1`,
`b` is the scaling integer `2*d - 1`, and the subset size called
`d` in `runge_exponents` is the paper's `e`. In the palette comparisons
`r` is one less than the leaf count.

## Lean 4

Install Lean 4.37.1 with `leanchecker` and use a Lake project with the
Mathlib v4.37.1 dependency and its transitive dependencies already built.
The package cache is external to this source bundle.

```sh
export PATH="$HOME/.elan/bin:$PATH"
./verify_lean.sh
```

The wrapper prefers the standard Elan toolchain for 4.37.1. It searches for
a matching `.lake/packages` in the source directory, its nearby ancestors,
their `lean` directories and neighboring Lean projects. To select a cache
explicitly, set `MATHLIB_PACKAGES` to the directory **containing** `mathlib`,
`aesop`, `batteries` and the other packages. For example, from a Lake
project containing this bundle as `companion/`, run

```sh
MATHLIB_PACKAGES="$PWD/.lake/packages" ./companion/verify_lean.sh
```

For a new cache, a minimal Lake project can use the following
`lakefile.toml` with `leanprover/lean4:v4.37.1` in `lean-toolchain`.
Run `lake update` and `lake exe cache get` in that project before replay.
This one-time setup requires network access.

```toml
name = "SpineReplay"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.37.1"
```

The driver builds in a fresh temporary directory, treats warnings as errors,
replays each module with `leanchecker` and checks the dependencies of 21
named statements against `propext`, `Classical.choice` and `Quot.sound`.
Success ends with `Lean PASS (6 modules, 21 axiom checks)`.

`Norm` proves the algebraic-integer obstruction. `Binary` proves the
projection bound and `Signs` counts transformed triple words.
`Derivative` proves the moment identity and explicit derivative formulas.
`Quartic` proves irreducibility for every integer parameter, and `Link`
identifies the same polynomial in the real derivative.

The global classification, generic irreducibility, effective specialization,
value determinant, factor tests of Lemma 26 and both 2-adic separation
arguments remain outside Lean.

## Arithmetic scope

For every k ≥ 4 and even t ≥ 2 the sign construction has a unique
maximizer in (0, 1). Theorem C gives irreducibility and equality of the
fields generated by the maximizer and its value, both of degree k − 1,
for k = 4, 5, 6, 8, 10, 11, 12, 16 and all k = 2^a + 1 with a ≥ 2.
For every d ≥ 6 with d ≡ 2 (mod 4), Proposition 27 gives the field equality
whenever the critical polynomial is irreducible. At k = 7 only the
exclusion of rational roots for t ≡ 2 (mod 3) remains. Apart from that
case the first open uniformity is k = 13. Identifying the maximum with
the unrestricted star density still requires sufficiently large odd r = t + 3.
