import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
open Polynomial

namespace Jewel
noncomputable section

theorem quartic : Polynomial.aeval (2 / Real.sqrt (27*(1-2*Real.sqrt 3/9)))
    (621*Polynomial.X^4-216*Polynomial.X^2+16 : Polynomial ℚ) = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hd : 0 < 27*(1-2*Real.sqrt 3/9) := by nlinarith
  have hr := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.mpr hd
  simp only [map_ofNat, map_add, map_sub, map_mul, map_pow, aeval_X]
  set r := Real.sqrt (27*(1-2*Real.sqrt 3/9))
  field_simp
  rw [show r^4 = (r^2)^2 by ring, hr]
  nlinarith

private def P4 : ℚ[X] := X^4 - C (216/621:ℚ) * X^2 + C (16/621)

private theorem P4deg : P4.natDegree = 4 := by unfold P4; compute_degree!
private theorem P4mon : P4.Monic := by unfold P4; monicity!

private theorem noSquare {a : ℚ} (ha : Irrational (Real.sqrt (a:ℝ))) {x : ℚ}
    (h : x^2 = a) : False := by
  apply ha.ne_rat |x|
  rw [← h, Rat.cast_pow, Real.sqrt_sq_eq_abs, Rat.cast_abs]

private theorem noRoot (x : ℚ) (h : x^2 - 216/621*x + 16/621 = 0) : False := by
  apply noSquare (a := (216/621)^2 - 4*16/621) (x := 2*x-216/621) (by norm_num)
  linarith

private theorem quadratic {q : ℚ[X]} (hq : q.Monic) (hd : q.natDegree = 2) :
    ∃ u v : ℚ, q = X^2 + C u * X + C v := by
  refine ⟨q.coeff 1, q.coeff 0, ?_⟩
  have hl := hq.coeff_natDegree
  rw [hd] at hl
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hd]
  simp [Finset.sum_range_succ, hl]
  ring

private theorem noPair (u v w z : ℚ)
    (h : (X^2 + C u * X + C v) * (X^2 + C w * X + C z) = P4) : False := by
  have h0 := congrArg (eval 0) h
  have h1 := congrArg (eval 1) h
  have h2 := congrArg (eval 2) h
  have h3 := congrArg (eval (-1)) h
  norm_num [P4] at h0 h1 h2 h3
  have e3 : w = -u := by linarith
  have e2 : v + z + u*w = -(216/621) := by linarith
  have e1 : u*z + w*v = 0 := by linarith
  subst w
  rcases mul_eq_zero.mp (show u * (z - v) = 0 by linarith) with hu|hz
  · subst u
    exact noRoot (-v) (by linear_combination v * e2 - h0)
  · have he := sub_eq_zero.mp hz
    subst z
    exact noSquare (a := 16/621) (x := v) (by norm_num) (by linarith)

private theorem P4irr : Irreducible P4 := by
  have hn : P4 ≠ 1 := by
    intro h
    have hd := P4deg
    simp [h] at hd
  rw [P4mon.irreducible_iff_lt_natDegree_lt hn]
  rintro q hq hd ⟨r, hr⟩
  rw [Finset.mem_Ioc, P4deg] at hd
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with h|h
  · rw [hq.eq_X_add_C h] at hr
    have e := congrArg (eval (-q.coeff 0)) hr
    simp [P4] at e
    exact noRoot ((-q.coeff 0)^2) (by linarith)
  · have hm := hq.of_mul_monic_left (hr ▸ P4mon : (q*r).Monic)
    have hd' := P4deg
    rw [hr, hq.natDegree_mul hm, h] at hd'
    obtain ⟨u,v,hu⟩ := quadratic hq h
    obtain ⟨w,z,hw⟩ := quadratic hm (by omega)
    exact noPair u v w z (by rw [← hu, ← hw, hr])

theorem quartic_degree : (minpoly ℚ (2 / Real.sqrt (27*(1-2*Real.sqrt 3/9)))).natDegree = 4 := by
  have he : aeval (2 / Real.sqrt (27*(1-2*Real.sqrt 3/9))) P4 = 0 := by
    have h := quartic
    simp only [map_ofNat, map_add, map_sub, map_mul, map_pow, aeval_X] at h
    norm_num [P4, -Real.sqrt_mul] at h ⊢
    linarith
  rw [← minpoly.eq_of_irreducible_of_monic P4irr he P4mon, P4deg]

end
end Jewel
