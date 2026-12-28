import WeightRecovery
import Parameters
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Data.Fin.VecNotation

namespace Jewel.Recovery
noncomputable section
open Polynomial

theorem root_degree {p : ℚ[X]} {x : ℝ} (hi : Irreducible p) (hx : aeval x p = 0) :
    (minpoly ℚ x).natDegree = p.natDegree := by
  rw [← minpoly.eq_of_irreducible hi hx,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]

theorem cubic_sizes : sizes 1 0 = ![2,1] := by
  funext j
  fin_cases j <;> rfl

theorem cubic_equation {q : ℕ} {t : ℝ} (h : aeval t (G 1 0 q) = 0) :
    ((q:ℝ)+1)*(t^3+5*t^2+3*t) = 9 := by
  norm_num [G,U,D,A,P,Q,factor,derivative_mul,derivative_pow] at h
  linarith only [h]

private def quad8 : ℚ[X] := X^2 + C 4 * X - 1
private def quad63 : ℚ[X] := C 16 * X^2 + C 68 * X - C 3

private theorem quad8_top : quad8.natDegree = 2 := by unfold quad8; compute_degree!
private theorem quad63_top : quad63.natDegree = 2 := by unfold quad63; compute_degree!

private theorem quad8_irr : Irreducible quad8 := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [quad8_top];decide)
  intro x hx
  simp [IsRoot,quad8] at hx
  exact (by norm_num : ¬ IsSquare (5:ℚ)) ⟨x+2,by linarith only [hx]⟩

private theorem quad63_irr : Irreducible quad63 := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [quad63_top];decide)
  intro x hx
  simp [IsRoot,quad63] at hx
  exact (by norm_num : ¬ IsSquare (301:ℚ)) ⟨8*x+17,by linarith only [hx]⟩

theorem cubic_degree {q : ℕ} (hq : 0 < q) :
    (minpoly ℚ (Block.lag q ![2,1])).natDegree = if q = 8 ∨ q = 63 then 2 else 3 := by
  obtain ⟨t,ht,_,hg,hd,_⟩ := minimizing_weight (by decide : 1 ≤ 1) 0 hq
  have h := cubic_equation hg
  rw [← cubic_sizes,hd]
  split
  · next hex =>
    rcases hex with rfl|rfl
    · norm_num at h
      have ht8 : aeval t quad8 = 0 := by
        apply (mul_eq_zero.mp (show (t+1)*aeval t quad8 = 0 by
          norm_num [quad8,-mul_eq_zero]; linear_combination h)).resolve_left (by positivity)
      exact (root_degree quad8_irr ht8).trans quad8_top
    · norm_num at h
      have ht63 : aeval t quad63 = 0 := by
        apply (mul_eq_zero.mp (show (4*t+3)*aeval t quad63 = 0 by
          norm_num [quad63,-mul_eq_zero]; linear_combination h)).resolve_left (by positivity)
      exact (root_degree quad63_irr ht63).trans quad63_top
  · next hex =>
    have hi := Parameters.critical_irreducible q hq (fun e => hex (.inl e)) (fun e => hex (.inr e))
    have he : aeval t (Parameters.critical q) = 0 := by
      norm_num [Parameters.critical]
      field_simp
      linarith only [h]
    rw [root_degree hi he]
    unfold Parameters.critical
    compute_degree!

/-- The first clause of Theorem C singles out the positive real root. -/
theorem four_color :
    let l := Block.lag 1 ![2,1]
    0 < l ∧ 4*l^3 + 152*l^2 + 288*l - 117 = 0 ∧
      ∀ x : ℝ, 0 < x → 4*x^3 + 152*x^2 + 288*x - 117 = 0 → x = l := by
  rw [← cubic_sizes]
  obtain ⟨t,lo,hi,hm,_,_,hlt,hl⟩ := Block.lag_min (by decide : 0 < 1) (sizes_pos (by decide : 1 ≤ 1) 0)
  have hg := cubic_equation (critical_equation (by decide : 1 ≤ 1) (by decide : 0 < 1)
    (k := 0) ⟨lo.le,hi.le⟩ hm)
  have hcr : Cubic.critical t = 0 := by
    unfold Cubic.critical
    norm_num at hg
    linarith
  let l := Block.lag 1 (sizes 1 0)
  change 2*l = 1 - f 1 0 1 t at hl
  change f 1 0 1 t < _ at hlt
  norm_num at hlt
  have hp : 0 < l := by linarith
  have he : l = Cubic.scalar t := by
    rw [value_eq (by decide) 0 1 lo.le] at hl
    norm_num [A,P,Q,factor] at hl
    unfold Cubic.scalar
    field_simp at hl ⊢
    linarith only [hl]
  have hr : 4*l^3 + 152*l^2 + 288*l - 117 = 0 := by
    have h := Cubic.valuePoly_aeval lo.le hcr
    norm_num [Cubic.valuePoly,← he] at h
    linarith only [h]
  refine ⟨hp,hr,?_⟩
  intro x hx h
  have eq : (x-l) * (4*(x^2+x*l+l^2) + 152*(x+l) + 288) = 0 := by linarith only [h,hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))

end
end Jewel.Recovery
