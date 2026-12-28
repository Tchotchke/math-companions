# Lean companion for the covering bounds

Run `./verify_lean.sh` with Bash, Lean **4.37.1**, its bundled `leanchecker`,
and the matching mathlib build. The four modules are independent of the
arithmetic verifier. No local project build products are required.

## Dependencies

With Elan installed, the `lean-toolchain` file selects the release. The Lake
configuration and manifest pin mathlib v4.37.1 at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and its dependencies.
For a new installation run these commands from this directory. The first
command needs network access to populate the local package cache.

```sh
lake exe cache get Mathlib.Algebra.Order.BigOperators.Expect \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
./verify_lean.sh
```

For an offline run with an existing matching build, set `MATHLIB_PACKAGES`
to the absolute path of the directory containing `mathlib`, `batteries`,
`aesop` and the other packages. For example, from a prepared Lake project
one can export `MATHLIB_PACKAGES="$PWD/.lake/packages"` before changing to
this directory. The verifier defaults to its own `.lake/packages`.

## Verification boundary

The script checks the Lean version, rejects proof placeholders and native
decision shortcuts, and compiles with warnings treated as errors. It uses a
fresh temporary directory for every set of object files, compares the complete
axiom reports, and requires explicit kernel replay of each local module.
Imported mathlib modules are dependencies of those replays.

| File | Statements checked | Scope |
|---|---:|---|
| `Sharp.lean` | 15 | Giraud link inequalities, stability identity, discrepancy from the fourth moment and finite rational bounds with replacement |
| `Slots.lean` | 7 | Binary-tree accounting, conditional capacity, terminal losses, split inequality and three rational cost comparisons |
| `TrackC.lean` | 6 | Four-group capacity, summation around the circle and the auxiliary seven- and eight-vertex scores |
| `Pair.lean` | 5 | Boolean coloring cases on five and six vertices, local capacity accounting, and the improved seven-vertex score |

The two Boolean results `PairRule.both` and `PairRule.six` use kernel
reduction and require no axioms. Each of the other 31 named theorems
and lemmas reports exactly `[propext, Classical.choice, Quot.sound]`.

`Giraud.stability_identity` proves the exact slack decomposition for
arbitrary rational arrays on two nonempty finite types and every rational
`t ≥ 0`. It proves nonnegativity of all four coefficients, including at
`t = 0, 2/3, 1`. With the link, sign, odd-rectangle and discrepancy
hypotheses, `Giraud.unified_bound` bounds the error by
`(1 + min(3t, 2)/2)δ`. For `δ ≥ 0`, `Giraud.sharp` recovers the
`2δ` estimate. The asymptotic classification of nearly extremal
colorings remains outside Lean.

`Slots.five` and `Slots.six` check the earlier uniform cost comparisons.
The exact arithmetic verifier checks the nonuniform comb and the
two-class depth assignment, including their finite error terms.

`TrackC.score7` uses the earlier word cost 155/336. `PairRule.score7` uses
757/1680 and obtains 74341/860160. `TrackC.score8` concerns the weighted
four-group construction. The strongest eight-vertex score is checked
separately by exact arithmetic. The global constructions, averaging and
limit arguments, and subdivision certificate remain outside Lean.
