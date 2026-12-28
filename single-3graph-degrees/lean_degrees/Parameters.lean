import Cubic
namespace Jewel.Parameters
open Polynomial
noncomputable section

def num (a b : ℤ) := a * (a^2 + b * (5*a+3*b))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem table :
    ∀ i : Fin 19, ∀ j : Fin 19,
    let a := (i.val:ℤ) - 9
    let b := (j.val:ℤ)
    let u := num a b
    0 < b → 0 < u → u ∣ 9 → u < 9*b^3 →
    9*b^3 = 9*u ∨ 9*b^3 = 64*u := by
  decide +kernel

private theorem bound (a b : ℤ) (hb : 0 < b)
    (u : 0 < num a b) (dv : num a b ∣ 9) (lt : num a b < 9*b^3) :
    9*b^3 = 9*num a b ∨ 9*b^3 = 64*num a b := by
  have ad : a ∣ (9:ℤ) := dvd_trans (dvd_mul_right _ _) dv
  have ha := Int.le_of_dvd (by decide : (0:ℤ)<9) ad
  have hn := Int.le_of_dvd (by decide : (0:ℤ)<9) (neg_dvd.mpr ad)
  have hu := Int.le_of_dvd (by decide : (0:ℤ)<9) dv
  have bsmall : b < 19 := by
    by_contra! l
    have w : 10 ≤ a^2 + b*(5*a+3*b) := by
      nlinarith [sq_nonneg a, mul_nonneg (by omega : 0 ≤ a+9) hb.le]
    unfold num at hu u
    by_cases e : a ≤ 0
    · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg e (by omega))) u
    nlinarith
  let i : Fin 19 := ⟨(a+9).toNat, by omega⟩
  let j : Fin 19 := ⟨b.toNat, by omega⟩
  have H := table i j
  have ei : (i.val:ℤ) - 9 = a := by dsimp [i]; omega
  have ej : (j.val:ℤ) = b := by dsimp [j]; omega
  rw [ei,ej] at H
  exact H hb u dv lt

theorem exceptions (q : ℕ) (hq : q > 0) :
    (∃ x : ℚ, ((q:ℚ)+1)*(x^3+5*x^2+3*x) = 9) ↔ q = 8 ∨ q = 63 := by
  constructor
  · rintro ⟨x,h⟩
    have eq : ((q:ℤ)+1)*num x.num x.den = 9*(x.den:ℤ)^3 := by
      have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      rw [← Rat.num_div_den x] at h
      field_simp at h
      have e : ((q:ℚ)+1)*((x.num:ℚ)*((x.num:ℚ)^2+x.den*(5*x.num+3*x.den))) =
          9*(x.den:ℚ)^3 := by linarith only [h]
      unfold num
      exact_mod_cast e
    have hb : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
    have u : 0 < num x.num x.den := pos_of_mul_pos_right
      (eq.symm ▸ (by positivity : (0:ℤ)<9*(x.den:ℤ)^3)) (by positivity)
    have cp := x.isCoprime_num_den
    have cm : IsCoprime (num x.num x.den) ((x.den:ℤ)^3) :=
      (cp.mul_left (cp.pow_left.add_mul_left_left _)).pow_right
    have dv : num x.num x.den ∣ 9 := cm.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_left _ _)
    have lt : num x.num x.den < 9*(x.den:ℤ)^3 := by nlinarith
    rcases bound _ _ hb u dv lt with eq'|eq' <;> rw [eq'] at eq
    · have e := mul_right_cancel₀ u.ne' eq
      left; omega
    · have e := mul_right_cancel₀ u.ne' eq
      right; omega
  · rintro (rfl|rfl)
    · exact ⟨-1, by norm_num⟩
    · exact ⟨-3/4, by norm_num⟩

def critical (q : ℕ) : ℚ[X] := X^3 + C 5 * X^2 + C 3 * X - C (9/((q:ℚ)+1))

theorem critical_irreducible (q : ℕ) (hq : 0 < q) (a : q ≠ 8) (b : q ≠ 63) :
    Irreducible (critical q) := by
  have deg : (critical q).natDegree = 3 := by unfold critical; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
  intro x hx
  simp only [IsRoot,critical,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C] at hx
  have eq := (eq_div_iff (by positivity : (q:ℚ)+1 ≠ 0)).mp (sub_eq_zero.mp hx)
  exact ((exceptions q hq).mp ⟨x,by rwa [mul_comm]⟩).elim a b
end
end Jewel.Parameters
