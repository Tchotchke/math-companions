import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

open Polynomial
noncomputable section
namespace Spine

def quartic (t : ℤ) : ℤ[X] :=
  C (4*t^3-30*t^2+82*t-75) + C (-4*t^3+48*t^2-156*t+156)*X +
    C (-18*t^2+90*t-108)*X^2 + C (36-20*t)*X^3 + C (-7)*X^4

def shifted (t : ℤ) : ℤ[X] :=
  C (2-4*t) + C (2*(10-18*t+6*t^2-2*t^3))*X +
    C (2*(-21+15*t-9*t^2))*X^2 + C (2*(4-10*t))*X^3 + C (-7)*X^4

theorem translate (t : ℤ) : taylorEquiv 1 (quartic t) = shifted t := by
  change taylor 1 (quartic t) = _
  simp only [taylor_apply, quartic, shifted, add_comp, mul_comp, C_comp, X_comp,
    pow_comp]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

private lemma primitive_shift (t : ℤ) : (shifted t).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have h := (C_dvd_iff_dvd_coeff r _).mp hr
  have h₀ := h 0
  have h₃ := h 3
  have h₄ := h 4
  norm_num only [shifted, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at h₀ h₃ h₄
  norm_num at h₀ h₃ h₄
  have h₂ : r ∣ 2 := by
    convert dvd_sub (dvd_mul_of_dvd_right h₀ 5) h₃ using 1
    ring
  apply isUnit_of_dvd_one
  convert dvd_sub (dvd_mul_of_dvd_right h₂ 4) h₄ using 1
  norm_num

theorem quartic_irreducible (t : ℤ) :
    Irreducible ((quartic t).map (Int.castRingHom ℚ)) := by
  have hprim := primitive_shift t
  have hd : (shifted t).natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold shifted
      compute_degree!
    · norm_num only [shifted, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  have hi : Irreducible (shifted t) := by
    apply irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr Int.prime_two) _ _ _ _ hprim
    · rw [leadingCoeff, hd, Ideal.mem_span_singleton]
      norm_num only [shifted, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
    · intro i hi
      rw [coe_lt_degree, hd] at hi
      rw [Ideal.mem_span_singleton]
      interval_cases i <;> norm_num only [shifted, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] <;> norm_num
      omega
    · rw [← natDegree_pos_iff_degree_pos, hd]
      decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num only [shifted, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
      omega
  have hq : Irreducible (quartic t) :=
    (MulEquiv.irreducible_iff (taylorEquiv 1)).mp (by rw [translate]; exact hi)
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hq.isPrimitive (by
    have hf : (quartic t).coeff 4 ≠ 0 := by
      norm_num only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
    have := le_natDegree_of_ne_zero hf
    omega))).mp hq

theorem quartic_degree (t : ℤ) :
    ((quartic t).map (Int.castRingHom ℚ)).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_map_le.trans
    unfold quartic
    compute_degree!
  · norm_num only [coeff_map, quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num

theorem quartic_no_root (t : ℤ) (x : ℚ) :
    ¬ IsRoot ((quartic t).map (Int.castRingHom ℚ)) x :=
  (quartic_irreducible t).not_isRoot_of_natDegree_ne_one (by rw [quartic_degree]; decide)

theorem quartic_no_split (t : ℤ) (f g : ℚ[X]) (hf : f.natDegree = 2)
    (hg : g.natDegree = 2) : (quartic t).map (Int.castRingHom ℚ) ≠ f*g := by
  intro h
  rcases (quartic_irreducible t).isUnit_or_isUnit h with h'|h'
  · exact not_isUnit_of_natDegree_pos f (by omega) h'
  · exact not_isUnit_of_natDegree_pos g (by omega) h'
end Spine
