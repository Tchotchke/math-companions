import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The four colors have masses a,b,c,d in increasing rank order. The first
letter is smaller than the second. For the pair of ranks (1,2) only,
the third letter must have rank zero. We compute the maximum over all
probability vectors and certify its minimal polynomial over the rationals.
-/
namespace Jewel.Cubic

noncomputable section

open Polynomial

def simplex (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1

def objective (a b c d : ℝ) : ℝ :=
  a * (b + c + d) * (a + b + c + d) + b * c * a +
    (b + c) * d * (a + b + c + d)

def scalar (z : ℝ) : ℝ := (3*z - z^2 - z^3) / (3+z)

def critical (t : ℝ) : ℝ := 2*t^3 + 10*t^2 + 6*t - 9

/-- The two square terms measure the error at a fixed total high mass. -/
theorem simplex_defect {a b c d z : ℝ} (hs : a + b + c + d = 1) (hz : b+c+d = z) :
    4 * ((3*z-z^2-z^3) - objective a b c d * (3+z)) =
    (2*z-(3+z)*(b+c))^2 + a*(3+z)*(b-c)^2 := by
  subst z
  unfold objective
  rw [hs, show a = 1 - (b+c+d) by linarith]
  ring

/-- Completing two squares gives the optimal value at prescribed high mass. -/
theorem simplex_bound {a b c d : ℝ} (h : simplex a b c d) :
    objective a b c d ≤ scalar (b+c+d) := by
  obtain ⟨ha, hb, hc, hd, hs⟩ := h
  have hz : 0 < 3 + (b+c+d) := by positivity
  unfold scalar
  rw [le_div_iff₀ hz, ← sub_nonneg, ← mul_nonneg_iff_of_pos_left
    (by norm_num : (0 : ℝ) < 4), simplex_defect hs rfl]
  positivity

theorem simplex_attains {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ a b c d, simplex a b c d ∧ b+c+d = z ∧ objective a b c d = scalar z := by
  have hp : 0 < 3+z := by positivity
  refine ⟨1-z, z/(3+z), z/(3+z), z*(1+z)/(3+z), ?_, ?_, ?_⟩
  · refine ⟨sub_nonneg.mpr hz', by positivity, by positivity, by positivity, ?_⟩
    field_simp
    ring
  · field_simp
    ring
  · unfold objective scalar
    field_simp
    ring

theorem critical_exists : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ critical t = 0 := by
  have h : Continuous critical := by
    unfold critical
    fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc (critical 0) (critical 1) by
      constructor <;> norm_num [critical])
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, he⟩
  · rintro rfl
    norm_num [critical] at he
  · rintro rfl
    norm_num [critical] at he

/-- The tangent identity proves global optimality without a derivative test. -/
theorem scalar_gap {t z : ℝ} (he : critical t = 0) (hz : 0 ≤ z) :
    (3-2*t-3*t^2) - scalar z = (z-t)^2 * (1+z+2*t) / (3+z) := by
  have hp : 0 < 3+z := by positivity
  unfold critical at he
  unfold scalar
  field_simp
  linear_combination -he

theorem scalar_at_root {t : ℝ} (ht : 0 ≤ t) (he : critical t = 0) :
    scalar t = 3-2*t-3*t^2 := by
  have h := scalar_gap he ht
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div] at h
  exact (sub_eq_zero.mp h).symm

theorem scalar_max {t z : ℝ} (ht : 0 ≤ t) (he : critical t = 0) (hz : 0 ≤ z) :
    scalar z ≤ scalar t := by
  rw [scalar_at_root ht he, ← sub_nonneg, scalar_gap he hz]
  positivity

theorem scalar_eq_iff {t z : ℝ} (ht : 0 ≤ t) (he : critical t = 0) (hz : 0 ≤ z) :
    scalar z = scalar t ↔ z = t := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hg := scalar_gap he hz
  rw [h, scalar_at_root ht he, sub_self] at hg
  by_contra hne
  have hs : 0 < (z-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact (ne_of_gt (by positivity : 0 < (z-t)^2 * (1+z+2*t) / (3+z))) hg.symm

theorem critical_unique {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (het : critical t = 0) (heu : critical u = 0) : t = u :=
  (scalar_eq_iff hu heu ht).mp (le_antisymm (scalar_max hu heu ht) (scalar_max ht het hu))

/-- Every maximizing vector has the prescribed four coordinates. -/
theorem maximizer_unique {t a b c d : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (he : critical t = 0) (h : simplex a b c d) (hv : objective a b c d = scalar t) :
    a = 1-t ∧ b = t/(3+t) ∧ c = t/(3+t) ∧ d = t*(1+t)/(3+t) := by
  have hbnd := simplex_bound h
  obtain ⟨_, hb, hc, hd, hs⟩ := h
  have hz : 0 ≤ b+c+d := by positivity
  rw [hv] at hbnd
  have hsum := (scalar_eq_iff ht he hz).mp (le_antisymm (scalar_max ht he hz) hbnd)
  have ha : a = 1-t := by linarith only [hs, hsum]
  have hap : 0 < a := by linarith only [ha, hu]
  have hp : 0 < 3+t := by positivity
  have hg := simplex_defect hs hsum
  unfold scalar at hv
  rw [(eq_div_iff hp.ne').mp hv, sub_self, mul_zero] at hg
  have hbc : b = c := by
    by_contra hne
    have hsq : 0 < (b-c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos : 0 < a*(3+t)*(b-c)^2 := by positivity
    linarith only [hpos, hg, sq_nonneg (2*t-(3+t)*(b+c))]
  subst c
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hg
  have hb' : b = t/(3+t) := by
    rw [eq_div_iff hp.ne']
    linarith only [sub_eq_zero.mp (sq_eq_zero_iff.mp hg.symm)]
  refine ⟨ha, hb', hb', ?_⟩
  rw [hb'] at hsum
  field_simp at hsum ⊢
  linarith only [hsum]

/-- The rational monic cubic obtained by eliminating the critical point. -/
def valuePoly : ℚ[X] := X^3 + C 38 * X^2 + C 72 * X - C (117/4)

theorem valuePoly_monic : valuePoly.Monic := by
  unfold valuePoly
  monicity <;> decide

theorem valuePoly_degree : valuePoly.natDegree = 3 := by
  unfold valuePoly
  compute_degree <;> decide

private theorem mod_five (a b : ZMod 5)
    (h : 4*a^3 + 152*a^2*b + 288*a*b^2 - 117*b^3 = 0) : a = 0 ∧ b = 0 := by
  revert a b
  decide

theorem valuePoly_irreducible : Irreducible valuePoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [valuePoly_degree]
    decide
  intro x hx
  simp only [IsRoot, valuePoly, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X] at hx
  have hi : 4*x.num^3 + 152*x.num^2*(x.den:ℤ) + 288*x.num*(x.den:ℤ)^2 -
      117*(x.den:ℤ)^3 = 0 := by
    have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hr : 4*(x.num:ℚ)^3 + 152*(x.num:ℚ)^2*x.den + 288*(x.num:ℚ)*x.den^2 -
        117*(x.den:ℚ)^3 = 0 := by
      rw [← Rat.num_div_den x] at hx
      field_simp at hx
      linarith only [hx]
    exact_mod_cast hr
  have hm := congrArg (Int.castRingHom (ZMod 5)) hi
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat,
    Int.coe_castRingHom, Int.cast_natCast] at hm
  obtain ⟨ha, hb⟩ := mod_five _ _ hm
  obtain ⟨u,v,hv⟩ := x.isCoprime_num_den
  have hf := congrArg (Int.castRingHom (ZMod 5)) hv
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom, Int.cast_natCast,
    ha, hb, mul_zero, add_zero] at hf
  exact (by decide : (0 : ZMod 5) ≠ 1) hf

theorem valuePoly_aeval {t : ℝ} (ht : 0 ≤ t) (he : critical t = 0) :
    aeval (scalar t) valuePoly = 0 := by
  rw [scalar_at_root ht he]
  norm_num [valuePoly]
  unfold critical at he
  linear_combination ((-54*t^3+162*t^2+126*t-247)/4) * he

theorem degree_three {t : ℝ} (ht : 0 ≤ t) (he : critical t = 0) :
    (minpoly ℚ (scalar t)).natDegree = 3 := by
  rw [← minpoly.eq_of_irreducible_of_monic valuePoly_irreducible
    (valuePoly_aeval ht he) valuePoly_monic, valuePoly_degree]

theorem maximum_degree_three :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ critical t = 0 ∧
      (∀ a b c d, simplex a b c d → objective a b c d ≤ scalar t) ∧
      (∃ a b c d, simplex a b c d ∧ objective a b c d = scalar t) ∧
      minpoly ℚ (scalar t) = valuePoly ∧ (minpoly ℚ (scalar t)).natDegree = 3 := by
  obtain ⟨t, ht, hu, he⟩ := critical_exists
  refine ⟨t, ht, hu, he, ?_, ?_, ?_, degree_three ht.le he⟩
  · intro a b c d h
    apply (simplex_bound h).trans
    obtain ⟨_, hb, hc, hd, _⟩ := h
    exact scalar_max ht.le he (by positivity)
  · obtain ⟨a,b,c,d,h,_,hval⟩ := simplex_attains ht.le hu.le
    exact ⟨a,b,c,d,h,hval⟩
  · exact (minpoly.eq_of_irreducible_of_monic valuePoly_irreducible
      (valuePoly_aeval ht.le he) valuePoly_monic).symm

end
end Jewel.Cubic
