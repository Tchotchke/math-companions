import BlockOpt
import Cubic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits

/-! In the two rows of (7), k+1 is the number of nonsingletons
and e is the number (zero or one) of singletons. -/
namespace Jewel.Recovery
noncomputable section
open Polynomial

def sizes (e k : ℕ) (j : Fin (e+k+1)) : ℕ := k+2-j.val

theorem sizes_pos {e : ℕ} (he : e ≤ 1) (k : ℕ) (j : Fin (e+k+1)) :
    0 < sizes e k j := by unfold sizes; omega

def factor (k : ℕ) : ℚ[X] := C (k+1 : ℚ) * X + 1

def Q : ℕ → ℚ[X]
  | 0 => factor 0
  | k+1 => factor (k+1) * Q k

/-- Adding the first block multiplies the old numerator by its factor
and contributes its size times the old denominator. -/
def P (e : ℕ) : ℕ → ℚ[X]
  | 0 => C 2 + C (e : ℚ) * factor 0
  | k+1 => C (k+3 : ℚ) * Q k + factor (k+1) * P e k

/-- Explicit product and deleted-factor sum in the notation of Section 6. -/
def blockFactor (n : ℕ) : ℚ[X] := 1 + C ((n:ℚ)-1)*X

theorem product_form {e : ℕ} (he : e ≤ 1) (k : ℕ) :
    Q k = ∏ i, blockFactor (sizes e k i) ∧
    P e k = ∑ j, C (sizes e k j : ℚ) *
      ∏ i with i ≠ j, blockFactor (sizes e k i) := by
  simp only [Finset.prod_filter]
  induction k with
  | zero =>
    interval_cases e <;> constructor <;>
      norm_num [show (C 2 : ℚ[X]) = 2 by norm_num [map_ofNat],
        Q,P,factor,blockFactor,sizes,Fin.sum_univ_succ,Fin.prod_univ_succ] <;>
      ring
  | succ k ih =>
    have hs (i : Fin (e+k+1)) : sizes e (k+1) i.succ = sizes e k i := by simp [sizes]
    have hf : blockFactor (sizes e (k+1) 0) = factor (k+1) := by
      unfold blockFactor factor
      rw [add_comm, show (sizes e (k+1) 0 : ℚ)-1 = ((k+1:ℕ):ℚ)+1 by simp [sizes]; ring]
    have h0 : (sizes e (k+1) 0 : ℚ) = (k:ℚ)+3 := by simp [sizes]; ring
    constructor
    · rw [Q,Fin.prod_univ_succ,hf,ih.1]
      simp only [hs]
      rfl
    · rw [P,Fin.sum_univ_succ,h0,Fin.prod_univ_succ]
      simp only [ne_eq,not_true_eq_false,↓reduceIte,Fin.succ_ne_zero,not_false_eq_true,
        one_mul,hs]
      rw [ih.1,ih.2,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      rw [ite_eq_left (Ne.symm (Fin.succ_ne_zero j)),hf]
      simp only [ne_eq,Fin.succ_inj,hs]
      rw [mul_left_comm]
      rfl

def A (k : ℕ) := X^2 * Q k
def D (e k : ℕ) := derivative (A k) * P e k - A k * derivative (P e k)
def U (e k : ℕ) := C 2 * (X - 1) * P e k ^ 2
def G (e k q : ℕ) := U e k + C (q : ℚ) * D e k

def Leading {K : Type} [Field K] [LinearOrder K] (p : K[X]) (n : ℕ) :=
  p.natDegree = n ∧ 0 < p.leadingCoeff

namespace Leading
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {p r : K[X]} {a b : ℕ}

omit [IsStrictOrderedRing K] in
theorem ne (h : Leading p a) : p ≠ 0 := leadingCoeff_ne_zero.mp h.2.ne'

theorem mul (hp : Leading p a) (hr : Leading r b) : Leading (p*r) (a+b) := by
  unfold Leading
  rw [natDegree_mul hp.ne hr.ne, hp.1, hr.1, leadingCoeff_mul]
  exact ⟨rfl, mul_pos hp.2 hr.2⟩

omit [IsStrictOrderedRing K] in
theorem const {x : K} (hx : 0 < x) : Leading (C x) 0 := by simp [Leading,hx]

omit [IsStrictOrderedRing K] in
theorem add_small (hp : Leading p a) (hr : r.natDegree < a) : Leading (p+r) a := by
  rw [← hp.1] at hr
  unfold Leading
  rw [natDegree_add_eq_left_of_natDegree_lt hr, leadingCoeff_add_of_degree_lt' (degree_lt_degree hr)]
  exact hp

omit [IsStrictOrderedRing K] in
theorem same (hp : Leading p a) (hr : r.natDegree = a) (hn : r ≠ 0)
    (h : 0 < p.leadingCoeff + r.leadingCoeff) : Leading (p+r) a := by
  have he : p.degree = r.degree := by
    rw [degree_eq_natDegree hp.ne, degree_eq_natDegree hn,hp.1,hr]
  refine ⟨?_,by rwa [leadingCoeff_add_of_degree_eq he h.ne']⟩
  rw [natDegree, degree_add_eq_of_leadingCoeff_add_ne_zero h.ne', ← he, max_self]
  exact hp.1

theorem add (hp : Leading p a) (hr : Leading r b) (hle : b ≤ a) : Leading (p+r) a := by
  rcases hle.eq_or_lt with rfl|lt
  · exact hp.same hr.1 hr.ne (add_pos hp.2 hr.2)
  · exact hp.add_small (hr.1.trans_lt lt)

theorem sq (hp : Leading p a) : Leading (p^2) (a+a) := by rw [pow_two]; exact hp.mul hp

theorem wronskian (hp : Leading p a) (hr : Leading r b) (h : b < a) :
    Leading (p.derivative*r-p*r.derivative) (a+b-1) := by
  have ha : 0 < p.natDegree := by rw [hp.1]; omega
  have hd : Leading p.derivative (a-1) :=
    ⟨by rw [natDegree_derivative,hp.1], by rw [leadingCoeff_derivative]; exact mul_pos hp.2 (by positivity)⟩
  have hL := hd.mul hr
  rw [show a-1+b = a+b-1 by omega] at hL
  by_cases hb : b = 0
  · rw [derivative_eq_zero.mpr (hr.1.trans hb),mul_zero,sub_zero]; exact hL
  have hn := derivative_ne_zero.mpr (hr.1.trans_ne hb)
  rw [sub_eq_add_neg]
  apply hL.same
  · rw [natDegree_neg,natDegree_mul hp.ne hn,natDegree_derivative,hp.1,hr.1]; omega
  · exact neg_ne_zero.mpr (mul_ne_zero hp.ne hn)
  rw [leadingCoeff_neg, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative,
    leadingCoeff_derivative, hp.1,hr.1]
  have ht : (b : K) < a := by exact_mod_cast h
  linear_combination mul_pos (mul_pos hp.2 hr.2) (sub_pos.mpr ht)
end Leading

theorem factor_top (k : ℕ) : Leading (factor k) 1 := by
  have h : Leading (X : ℚ[X]) 1 := by simp [Leading]
  exact ((Leading.const (by positivity : (0:ℚ) < k+1)).mul h).add_small (by simp)

theorem Q_top (k : ℕ) : Leading (Q k) (k+1) := by
  induction k with
  | zero => exact factor_top 0
  | succ k ih => rw [Q,add_comm (k+1) 1]; exact (factor_top _).mul ih

theorem P_top {e : ℕ} (he : e ≤ 1) (k : ℕ) : Leading (P e k) (e+k) := by
  induction k with
  | zero =>
    interval_cases e
    · norm_num [P,Leading]
    · rw [P,add_comm]; norm_num; exact (factor_top 0).add_small (by simp)
  | succ k ih =>
    rw [P,add_comm,show e+k.succ = 1+(e+k) by omega]
    apply ((factor_top _).mul ih).add
      ((Leading.const (by positivity : (0:ℚ) < k+3)).mul (Q_top k))
    omega

theorem A_top (k : ℕ) : Leading (A k) (k+3) := by
  have h : Leading (X : ℚ[X]) 1 := by simp [Leading]
  rw [A,show k+3 = (1+1)+(k+1) by omega]
  exact h.sq.mul (Q_top k)

theorem D_top {e : ℕ} (he : e ≤ 1) (k : ℕ) : Leading (D e k) (2*(k+1)+e) := by
  rw [show 2*(k+1)+e = k+3+(e+k)-1 by omega]
  exact (A_top k).wronskian (P_top he k) (by omega)

theorem U_top {e : ℕ} (he : e ≤ 1) (k : ℕ) : Leading (U e k) (2*(e+k+1)-1) := by
  have h : Leading (X - 1 : ℚ[X]) 1 := by rw [sub_eq_add_neg]; exact (show Leading (X : ℚ[X]) 1 by simp [Leading]).add_small (by simp)
  rw [show 2*(e+k+1)-1 = 0+1+((e+k)+(e+k)) by omega]
  exact ((Leading.const (by norm_num : (0:ℚ)<2)).mul h).mul (P_top he k).sq

theorem G_top {e q : ℕ} (he : e ≤ 1) (k : ℕ) (hq : 0 < q) :
    Leading (G e k q) (2*(k+1)+e) := by
  rw [G,add_comm]
  have h := (Leading.const (by positivity : (0:ℚ)<q)).mul (D_top he k)
  rw [zero_add] at h
  exact h.add (U_top he k) (by omega)

end
end Jewel.Recovery
