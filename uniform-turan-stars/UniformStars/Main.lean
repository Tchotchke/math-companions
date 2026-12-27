module

public import UniformStars.Defs
public import UniformStars.LowerBound
public import UniformStars.ThreeLeaves
public import UniformStars.FourLeaves
public import UniformStars.FivePlus
public import UniformStars.Equality

/-!
# Uniform Turán densities of stars

The palette theorems, the hypergraph lower bound and the stability estimate
are unconditional. The upper bound for hypergraphs uses the explicit
hypothesis `LamaisonPaletteUpperBound`. The even-order examples are exported
as `even_r_bipartite_extremal` by `UniformStars.Equality`.
-/

@[expose] public section
open Finset
noncomputable section
namespace UniformStars

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Palette Ω} {w : Ω → ℝ} {k : ℕ}

/-- Theorem 1, weighted upper bound. Colors of weight zero are permitted. -/
theorem theorem_1_weighted_palette_upper (hk : 3 ≤ k) (h : IsStarBad k P)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : density P w ≤ rho k := by
  by_cases h₃ : k = 3
  · subst k
    rw [rho_three]
    exact three_leaves_upper h hw hs
  by_cases h₄ : k = 4
  · subst k
    exact four_leaves_upper_rho h hw hs
  exact five_plus_upper (by omega) h hw hs

/-- Theorem 1 for the uniform measure on any finite palette. -/
theorem theorem_1_uniform_palette_upper (hk : 3 ≤ k) (h : IsStarBad k P) :
    uniformDensity P ≤ rho k := by
  have hp : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr P.nonempty)
  apply theorem_1_weighted_palette_upper hk h (fun _ => (one_div_pos.mpr hp).le)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hp.ne']

/-- The cyclic palette attains the bound. Its random coloring construction
also yields the stronger dot-dash hypergraph lower bound. -/
theorem theorem_1_lower_construction (k : ℕ) (hk : 3 ≤ k) :
    IsStarBad k (Pk k hk) ∧ uniformDensity (Pk k hk) = rho k ∧ rho k ≤ piDotDash k :=
  ⟨Pk_isStarBad k hk, Pk_uniformDensity k hk, rho_le_piDotDash k hk⟩

/-- The set of possible densities can be indexed in one universe. -/
def badPaletteDensities (k : ℕ) : Set ℝ :=
  {d | ∃ (n : ℕ) (_ : NeZero n) (Q : Palette (Fin n)), IsStarBad k Q ∧ uniformDensity Q = d}

/-- Relabel a palette of any universe on a finite initial segment. -/
theorem uniformDensity_mem_badPaletteDensities (h : IsStarBad k P) :
    uniformDensity P ∈ badPaletteDensities k := by
  let e := (Fintype.equivFin Ω).symm
  let Q : Palette (Fin (Fintype.card Ω)) :=
    { nonempty := P.nonempty.map e.symm
      allowed := fun i j l => P.allowed (e i) (e j) (e l)
      decAllowed := fun _ _ _ => inferInstance }
  refine ⟨Fintype.card Ω, ⟨(Fintype.card_pos_iff.mpr P.nonempty).ne'⟩, Q, ?_, ?_⟩
  · rintro ⟨c, φ, hφ, hc⟩
    exact h ⟨c, fun i j => e (φ i j), fun i j => congrArg e (hφ i j), hc⟩
  · unfold uniformDensity density
    rw [Fintype.card_fin]
    exact Fintype.sum_equiv e _ _ fun i =>
      Fintype.sum_equiv e _ _ fun j => Fintype.sum_equiv e _ _ fun l => rfl

/-- The palette supremum is attained, independently of the regularity bridge. -/
theorem badPaletteDensities_sSup (hk : 3 ≤ k) :
    sSup (badPaletteDensities k) = rho k := by
  have hmem : rho k ∈ badPaletteDensities k := by
    rw [← Pk_uniformDensity k hk]
    exact uniformDensity_mem_badPaletteDensities (Pk_isStarBad k hk)
  have hub : ∀ d ∈ badPaletteDensities k, d ≤ rho k := by
    rintro _ ⟨_, _, Q, hQ, rfl⟩
    exact theorem_1_uniform_palette_upper hk hQ
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨rho k, fun _ => hub _⟩ hmem)

/-- The only external input to the upper bound for hypergraphs. -/
def LamaisonPaletteUpperBound (k : ℕ) : Prop :=
  piTherefore k ≤ sSup (badPaletteDensities k)

/-- Theorem 1 for both uniform Turán densities, conditional on the bridge. -/
theorem theorem_1_uniform_turan (hk : 3 ≤ k) (bridge : LamaisonPaletteUpperBound k) :
    piTherefore k = rho k ∧ piDotDash k = rho k := by
  have upper : piTherefore k ≤ rho k :=
    le_trans bridge (badPaletteDensities_sSup hk).le
  have lower := rho_le_piDotDash k hk
  have mono := piDotDash_le_piTherefore k
  exact ⟨le_antisymm upper (lower.trans mono), le_antisymm (mono.trans upper) lower⟩

/-- Theorem 3, after discarding colors of zero weight. -/
theorem theorem_3_palette_equality (hk : 3 ≤ k) (hw : IsPosWeight w) (hs : ∑ i, w i = 1) :
    (IsStarBad k P ∧ density P w = rho k) ↔
      ∃ α β : Ω → Fin (k - 1), IsExtremalLabeling k P w α β :=
  palette_equality_iff hk hw hs

/-- Section 5, squared balance error and weighted symmetric difference. -/
theorem four_leaves_quantitative_stability (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {δ : ℝ} (hd : density P w = 1/3 - δ) :
    ∃ s : Ω → ZMod 3,
      (∑ c : ZMod 3, ((∑ i, if s i = c then w i else 0) - 1/3)^2) ≤ 1602 * δ ∧
      (∑ i, ∑ j, ∑ l, if P.allowed i j l ↔ ¬ (s i ≠ s j ∧ s j ≠ s l ∧ s l ≠ s i + 1)
        then w i * w j * w l else 0) ≤ 1601 * δ :=
  four_leaves_stability h hw hs hd

end UniformStars
