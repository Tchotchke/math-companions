import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Polynomial
noncomputable section
namespace Spine
set_option maxHeartbeats 1200000

-- A formal moment functional on the variable D. No positivity is needed.
def B (E : ℝ[X] →ₗ[ℝ] ℝ) (j : ℕ) (x : ℝ) := E ((X + C x)^j)
def momentC (E : ℝ[X] →ₗ[ℝ] ℝ) (t : ℝ) (j : ℕ) (x : ℝ) :=
  E (X * (X + C x)^j) / t

theorem moment_identity (E : ℝ[X] →ₗ[ℝ] ℝ) (j : ℕ) (t x : ℝ) (ht : t ≠ 0) :
    B E (j+1) x - x * B E j x = t * momentC E t j x := by
  unfold B momentC
  rw [mul_div_cancel₀ _ ht, pow_succ', add_mul, map_add, ← smul_eq_C_mul, map_smul,
    smul_eq_mul, add_sub_cancel_right]

theorem derivative_rule (N : ℝ → ℝ) (k : ℕ) (hk : 1 ≤ k) (t x v p : ℝ)
    (h : t + 3*x ≠ 0) (hn : HasDerivAt N v x)
    (hp : (t+3*x)*v - 3*k*N x = 3*k*t*p) :
    HasDerivAt (fun y => N y / (t+3*y)^k) (3*k*t*p / (t+3*x)^(k+1)) x := by
  have hd : HasDerivAt (fun y => t+3*y) 3 x :=
    (hasDerivAt_const_mul (𝕜 := ℝ) (3:ℝ)).const_add t
  convert hn.fun_div (hd.pow k) (pow_ne_zero k h) using 1
  simp only [Pi.pow_apply]
  rw [← hp, pow_succ, show (t+3*x)^k = (t+3*x)^(k-1)*(t+3*x) by
    rw [← pow_succ, Nat.sub_add_cancel hk]]
  field_simp

def F2 (t : ℝ) := t^2-t
def F3 (t : ℝ) := t^3-3*t^2+3*t
def F4 (t : ℝ) := t^4-6*t^3+15*t^2-13*t
def F5 (t : ℝ) := t^5-10*t^4+45*t^3-95*t^2+75*t
def F6 (t : ℝ) := t^6-15*t^5+105*t^4-390*t^3+735*t^2-541*t

def N4 (t x : ℝ) := F4 t + 12*x*(F3 t + 3*F2 t*x + 3*t*x^2 + x^3)
def N5 (t x : ℝ) := F5 t + 15*x*(F4 t + 4*F3 t*x + 6*F2 t*x^2 + 4*t*x^3 + x^4)
def N6 (t x : ℝ) := F6 t + 18*x*(F5 t + 5*F4 t*x + 10*F3 t*x^2 + 10*F2 t*x^3 + 5*t*x^4 + x^5)

def P4 (t x : ℝ) := 13-12*t+3*t^2 + (-27+21*t-3*t^2)*x + (18-9*t)*x^2 - 5*x^3
def P5 (t x : ℝ) := -75+82*t-30*t^2+4*t^3 + (156-156*t+48*t^2-4*t^3)*x +
  (-108+90*t-18*t^2)*x^2 + (36-20*t)*x^3 - 7*x^4
def P6 (t x : ℝ) := 541-660*t+295*t^2-60*t^3+5*t^4 + (-1125+1295*t-525*t^2+90*t^3-5*t^4)*x +
  (780-810*t+270*t^2-30*t^3)*x^2 + (-270+230*t-50*t^2)*x^3 + (60-35*t)*x^4 - 9*x^5

theorem derivative4 (t x : ℝ) (h : t+3*x ≠ 0) :
    HasDerivAt (fun y => N4 t y / (t+3*y)^4) (3*(↑(4 : ℕ) : ℝ)*t*P4 t x / (t+3*x)^(4+1)) x := by
  have hx := hasDerivAt_id' x
  have hc := fun c : ℝ => hasDerivAt_const x c
  have hb := (((hc (F3 t)).add (hx.const_mul (3*F2 t))).add ((hx.pow 2).const_mul (3*t))).add (hx.pow 3)
  refine derivative_rule (N4 t) 4 (by decide) t x _ (P4 t x) h
    (((hx.const_mul 12).mul hb).const_add (F4 t)) ?_
  simp only [N4, P4, Pi.pow_apply, Pi.add_apply, F2, F3, F4]
  norm_num
  ring

theorem derivative5 (t x : ℝ) (h : t+3*x ≠ 0) :
    HasDerivAt (fun y => N5 t y / (t+3*y)^5) (3*(↑(5 : ℕ) : ℝ)*t*P5 t x / (t+3*x)^(5+1)) x := by
  have hx := hasDerivAt_id' x
  have hc := fun c : ℝ => hasDerivAt_const x c
  have hb := ((((hc (F4 t)).add (hx.const_mul (4*F3 t))).add ((hx.pow 2).const_mul (6*F2 t))).add ((hx.pow 3).const_mul (4*t))).add (hx.pow 4)
  refine derivative_rule (N5 t) 5 (by decide) t x _ (P5 t x) h
    (((hx.const_mul 15).mul hb).const_add (F5 t)) ?_
  simp only [N5, P5, Pi.pow_apply, Pi.add_apply, F2, F3, F4, F5]
  norm_num
  ring

theorem derivative6 (t x : ℝ) (h : t+3*x ≠ 0) :
    HasDerivAt (fun y => N6 t y / (t+3*y)^6) (3*(↑(6 : ℕ) : ℝ)*t*P6 t x / (t+3*x)^(6+1)) x := by
  have hx := hasDerivAt_id' x
  have hc := fun c : ℝ => hasDerivAt_const x c
  have hb := (((((hc (F5 t)).add (hx.const_mul (5*F4 t))).add ((hx.pow 2).const_mul (10*F3 t))).add ((hx.pow 3).const_mul (10*F2 t))).add ((hx.pow 4).const_mul (5*t))).add (hx.pow 5)
  refine derivative_rule (N6 t) 6 (by decide) t x _ (P6 t x) h
    (((hx.const_mul 18).mul hb).const_add (F6 t)) ?_
  simp only [N6, P6, Pi.pow_apply, Pi.add_apply, F2, F3, F4, F5, F6]
  norm_num
  ring

end Spine
