# Uniform Turán densities of stars

Lean and Mathlib are pinned to `v4.37.1`. With Elan installed, run these commands in this directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
./verify_lean.sh
```

The script includes the build, treats warnings as failures, and runs `leanchecker` on all seven modules and the root. It checks the transitive `#print axioms` reports for the seven results below and four supporting results. Only Lean's standard `propext`, `Classical.choice` and `Quot.sound` are permitted. It also scans all project Lean sources for `sorry`, `admit`, `axiom`, `native_decide` and `unsafe`.

## Public results

Use `import UniformStars` and `open UniformStars`. For `k ≥ 3`, put `r = k - 1`. The target `rho k` is `1 - 3/r + 3/r²`.

| Theorem | Statement |
| --- | --- |
| `theorem_1_weighted_palette_upper` | Every bad palette with nonnegative weights of total mass one has density at most `rho k`. |
| `theorem_1_uniform_palette_upper` | The same upper bound holds for uniform weights. |
| `theorem_1_lower_construction` | The cyclic palette is bad, attains the bound and gives `rho k ≤ piDotDash k`. |
| `theorem_1_uniform_turan` | Given `LamaisonPaletteUpperBound k`, both hypergraph densities equal `rho k`. |
| `theorem_3_palette_equality` | With positive weights of total mass one, badness at equality is equivalent to the balanced two-label description in Section 5. |
| `four_leaves_quantitative_stability` | For density `1/3 - δ`, squared imbalance is at most `1602 δ` and weighted symmetric difference at most `1601 δ`. |
| `even_r_bipartite_extremal` | For every even `r ≥ 4`, uniform ordered crossing pairs attain equality. Neither label determines the other. |

**Scope.** The hypergraph regularity bridge is an explicit hypothesis of `theorem_1_uniform_turan`. It states that `piTherefore k` is at most the supremum of uniform bad-palette densities on nonempty `Fin n`. This project proves that the supremum is `rho k`, including relabeling arbitrary finite palettes on `Fin n`. It does not prove the bridge. All other results above are independent of it. No project-specific axioms are used.

## Modules

- `Defs` defines the uniformity tests, palettes and projections, and proves the common extremal lemmas.
- `LowerBound` treats the cyclic construction and its hypergraph lower bound.
- `ThreeLeaves`, `FourLeaves` and `FivePlus` prove the upper bounds and equality inputs for the three ranges of `k`.
- `Equality` proves `palette_equality_iff` and constructs the bipartite examples. `Main` assembles the public theorems. The root re-exports all seven modules.

## Verification details

In `FourLeaves`, `four_leaves_finite_cert` covers all **262,144** triples of six-bit pair types. For each of the 64 first types, the proof packs a 64 × 64 array into 24-bit entries. It proves that the biased entries fit, then tests bit 23 of each entry with a mask using `decide +kernel`. The nine coherent triples have score zero. Every other score is at most −216. The check requires no native evaluator or external solver.

In the Section 5 clock argument, rejected vertices remain in the seen set. The proof compares prefixes `[j,i,l]` and `[i,l,j]`. The printed second prefix `[i,j,l]` would still let `j` block `l`. For cross pairs, Hall's lemma applied to one row and a full set of representatives forces a whole missing class. Inclusion–exclusion and positivity force exact compatibility. Applying the column version then identifies the two label sets by a permutation.
