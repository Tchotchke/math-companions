import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Real.Basic

namespace Jewel.Recovery

open Polynomial IntermediateField

/-! Field descent in Lemma 13 (recovery of the weight). -/

-- If R = GQ and G divides R', then R divides R'Q. In characteristic zero
-- this forces every distinct root of R to remain a root of Q.
private theorem common_factor_degree_le {t : ℝ} (ht : 0 < t) {R G : ℝ[X]}
    (h : R ≠ 0) (htR : R.eval t = 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x < 0 ∧ R.eval x = 0) (hc : R.natDegree ≤ s.card + 2)
    (hG : G ∣ R) (hD : G ∣ R.derivative) : G.natDegree ≤ 1 := by
  obtain ⟨Q, hQ⟩ := hG
  have ⟨hG0, hQ0⟩ := mul_ne_zero_iff.mp (show G * Q ≠ 0 by rwa [← hQ])
  have hd : R ∣ R.derivative * Q := hQ.dvd.trans (mul_dvd_mul_right hD Q)
  have hsub : insert t s ⊆ Q.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hQ0).mpr
    apply isRoot_of_isRoot_of_dvd_derivative_mul h hd
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact htR
    · exact (hs x hx).2
  have ht' : t ∉ s := fun hx => (hs t hx).1.not_ge ht.le
  have hcount := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' Q))
  rw [Finset.card_insert_of_notMem ht'] at hcount
  rw [hQ, natDegree_mul hG0 hQ0] at hc
  omega

-- Bézout's identity over the coefficient field also holds after mapping to ℝ.
private theorem eval_map_gcd {l x : ℝ} (B : (ℚ⟮l⟯)[X]) (R : ℝ[X])
    (he : B.map (algebraMap ℚ⟮l⟯ ℝ) = R)
    (hx : R.eval x = 0) (hxD : R.derivative.eval x = 0) :
    ((gcd B B.derivative).map (algebraMap ℚ⟮l⟯ ℝ)).eval x = 0 := by
  obtain ⟨a, b, hab⟩ := exists_gcd_eq_mul_add_mul B B.derivative
  rw [hab, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map,
    he, eval_add, eval_mul, eval_mul, hx, hxD, zero_mul, zero_mul, zero_add]

/-- The monic gcd over ℚ(l) becomes exactly X − t over the reals. -/
theorem map_gcd_derivative {l t : ℝ} (ht : 0 < t) (B : (ℚ⟮l⟯)[X]) (R : ℝ[X])
    (he : B.map (algebraMap ℚ⟮l⟯ ℝ) = R) (h : R ≠ 0)
    (htR : R.eval t = 0) (htD : R.derivative.eval t = 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x < 0 ∧ R.eval x = 0) (hc : R.natDegree ≤ s.card + 2) :
    (gcd B B.derivative).map (algebraMap ℚ⟮l⟯ ℝ) = X - C t := by
  have hB : B ≠ 0 := by
    rintro rfl
    exact h (he.symm.trans (Polynomial.map_zero _))
  have hm : (gcd B B.derivative).Monic :=
    (normalize_eq_self_iff_monic (ne_zero_of_dvd_ne_zero hB (gcd_dvd_left _ _))).mp
      (normalize_gcd _ _)
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C t) (hm.map _)
  · exact dvd_iff_isRoot.mpr (eval_map_gcd B R he htR htD)
  · rw [natDegree_X_sub_C]
    apply common_factor_degree_le ht h htR s hs hc
    · rw [← he]
      exact Polynomial.map_dvd _ (gcd_dvd_left _ _)
    · rw [← he, derivative_map]
      exact Polynomial.map_dvd _ (gcd_dvd_right _ _)

/-- The constant coefficient recovers t, and every positive multiple root equals t. -/
theorem recover_gcd {l t : ℝ} (ht : 0 < t) (B : (ℚ⟮l⟯)[X]) (R : ℝ[X])
    (he : B.map (algebraMap ℚ⟮l⟯ ℝ) = R) (h : R ≠ 0)
    (htR : R.eval t = 0) (htD : R.derivative.eval t = 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x < 0 ∧ R.eval x = 0) (hc : R.natDegree ≤ s.card + 2) :
    t ∈ ℚ⟮l⟯ ∧ ∀ u : ℝ, 0 < u → R.eval u = 0 → R.derivative.eval u = 0 → u = t := by
  have hg := map_gcd_derivative ht B R he h htR htD s hs hc
  constructor
  · have hcoeff := congrArg (fun P : ℝ[X] => P.coeff 0) hg
    have hn : -t ∈ ℚ⟮l⟯ := by
      simp only [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hcoeff
      rw [← hcoeff]
      exact Subtype.mem _
    simpa only [neg_neg] using ℚ⟮l⟯.neg_mem hn
  · intro u _ huR huD
    have hu := eval_map_gcd B R he huR huD
    rwa [hg, eval_sub, eval_X, eval_C, sub_eq_zero] at hu

/-- Mutual membership identifies the two simple extensions and hence their degrees. -/
theorem degree_eq {l t : ℝ} (hl : l ∈ ℚ⟮t⟯) (ht : t ∈ ℚ⟮l⟯) (hi : IsIntegral ℚ t) :
    (minpoly ℚ l).natDegree = (minpoly ℚ t).natDegree := by
  have he : ℚ⟮l⟯ = ℚ⟮t⟯ :=
    le_antisymm (adjoin_simple_le_iff.mpr hl) (adjoin_simple_le_iff.mpr ht)
  have := adjoin.finiteDimensional hi
  have hil : IsIntegral ℚ l :=
    IntermediateField.isIntegral_iff.mp (IsIntegral.of_finite ℚ (⟨l, hl⟩ : ℚ⟮t⟯))
  rw [← adjoin.finrank hil, ← adjoin.finrank hi, he]

end Jewel.Recovery
