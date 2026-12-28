import Radical
import ValGroup

/-! Lemma 19. The valuation at 3 separates successive generators, so
each square-root step has degree two. -/

noncomputable section
namespace Jewel
namespace ThreeAdic
open IntermediateField Polynomial

/-- In units of the old value group, the radicand has odd value
(`numerator_odd`), starting with -3 at height zero. -/
theorem radicand_value (h : ℕ) :
    v (4 / (27 * (1 - x h))) = ↑((numerator (h+1) : ℚ) / 2^h) := by
  rw [← x_sq, v.map_pow, v_step h (v_one_sub h), ← WithTop.coe_nsmul,
    WithTop.coe_inj, nsmul_eq_mul, w_fraction, pow_succ]
  norm_num
  field_simp

theorem x_not_mem (h : ℕ) : x (h+1) ∉ K h := by
  intro hx
  exact old_excludes h (value_bound h) hx (v_step h (v_one_sub h))

/-- The radicand belongs to Kₕ, but neither of its square roots does. -/
theorem not_square (h : ℕ) {y : AlgReal} (hy : y ∈ K h) :
    y^2 ≠ 4 / (27 * (1 - x h)) := by
  rw [← x_sq]
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with heq | heq
  · exact x_not_mem h (heq ▸ hy)
  · rw [heq] at hy
    exact x_not_mem h (neg_mem_iff.mp hy)

theorem quadratic_step (h : ℕ) : Module.finrank (K h) (K h)⟮x (h+1)⟯ = 2 := by
  let r : K h := ⟨x (h+1)^2, square_mem h⟩
  have hroot : aeval (x (h+1)) (X^2 - C r) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
    exact sub_self _
  have hi : IsIntegral (K h) (x (h+1)) :=
    ⟨X^2 - C r, monic_X_pow_sub_C r (by decide), hroot⟩
  have hle := natDegree_le_natDegree
    (minpoly.min (K h) (x (h+1)) (monic_X_pow_sub_C r (by decide : 2 ≠ 0)) hroot)
  rw [natDegree_X_pow_sub_C] at hle
  have hne : Module.finrank (K h) (K h)⟮x (h+1)⟯ ≠ 1 := by
    intro hone
    obtain ⟨y, hy⟩ := mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp hone)
    exact x_not_mem h (hy ▸ y.property)
  rw [adjoin.finrank hi] at hne ⊢
  have hpos := minpoly.natDegree_pos hi
  omega

theorem successive_degree (h : ℕ) :
    Module.finrank (K h) (extendScalars (K_le h)) = 2 := by
  have ht : extendScalars (K_le h) = (K h)⟮x (h+1)⟯ :=
    extendScalars_adjoin (S := {x (h+1)}) (K_le h)
  rw [ht, quadratic_step]

theorem tower_degree (h : ℕ) : Module.finrank ℚ (K h) = 2 ^ h := by
  induction h with
  | zero => rw [K_zero, IntermediateField.finrank_bot, pow_zero]
  | succ h ih =>
    rw [← K_succ]
    change Module.finrank ℚ (K h)⟮x (h+1)⟯ = _
    rw [← Module.finrank_mul_finrank ℚ (K h), quadratic_step, ih, pow_succ]

end ThreeAdic

open ThreeAdic

/-- The h-th radical has exact degree 2^h over the rationals. -/
theorem a_degree (h : ℕ) : (minpoly ℚ (a h)).natDegree = 2 ^ h := by
  let f := (algebraicClosure ℚ ℝ).val
  change (minpoly ℚ (f (x h))).natDegree = _
  rw [minpoly.algHom_eq f f.injective, ← IntermediateField.adjoin.finrank
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x h)).isIntegral]
  exact tower_degree h

end Jewel
