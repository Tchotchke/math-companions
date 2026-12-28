import PaletteRank
import PaletteWeights
import Radical
import Mathlib.Algebra.BigOperators.Fin

/-! The exact maximum for S h, keeping the total mass arbitrary throughout
the induction so that a vanishing positive-color mass is allowed. -/

namespace Jewel

noncomputable section
open Finset

private def rises (n : ℕ) : Rel (Fin n) := fun i j k => min i.val k.val < j.val

private theorem finS_eq (h : ℕ) : finS h = rises (h+1) := by
  funext i j k
  exact propext ⟨fun e => e.2.2.2,fun e => ⟨Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt,
    Nat.le_of_lt_succ k.isLt,e⟩⟩

private theorem split_zero {n : ℕ} (w : Fin (n+1) → ℝ) :
    weighted (rises (n+1)) w =
      (∑ i : Fin n, w i.succ) * (∑ i, w i)^2 - (∑ i : Fin n, w i.succ)^3 +
      weighted (rises n) (fun i => w i.succ) := by
  classical
  unfold weighted rises
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.zero_min, Nat.min_zero,
    Nat.not_lt_zero, Nat.succ_pos, Nat.succ_min_succ, Nat.succ_lt_succ_iff,
    ↓reduceIte, sum_const_zero, zero_add, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- Separate the words with a zero outer color from those entirely on the
positive colors. Here x is the mass of the positive colors. -/
theorem weighted_finS_succ (h : ℕ) (w : Fin (h+2) → ℝ) :
    let x := ∑ i : Fin (h+1), w i.succ
    weighted (finS (h+1)) w =
      x * (∑ i, w i)^2 - x^3 + weighted (finS h) (fun i => w i.succ) := by
  rw [finS_eq, finS_eq]
  exact split_zero w

private theorem weighted_zero (w : Fin 1 → ℝ) : weighted (finS 0) w = 0 := by
  classical
  simp [weighted, finS, S]

/-- Optimal fraction of the total mass assigned to positive colors. -/
private def ratio (h : ℕ) : ℝ := 3 * a (h+1) / 2

private theorem ratio_mem (h : ℕ) : 0 ≤ ratio h ∧ ratio h ≤ 1 := by
  unfold ratio
  obtain ⟨lo, hi⟩ := a_bounds (h+1)
  constructor <;> linarith

/-- Factoring the deficit gives both the upper bound and equality at x = ratio h * u. -/
private theorem deficit (h : ℕ) (x u : ℝ) :
    a (h+1) * u^3 - (x*u^2 - x^3 + a h * x^3) =
      (1-a h) * (x-ratio h*u)^2 * (x+2*ratio h*u) := by
  have pos : 0 < 27*(1-a h) := by linarith [(a_bounds h).2]
  have eq : 3*(1-a h)*(ratio h)^2 = 1 := by
    unfold ratio
    linear_combination (1/4) * (eq_div_iff pos.ne').mp (a_sq h)
  unfold ratio at eq ⊢
  linear_combination (x*u^2 - a (h+1)*u^3) * eq

theorem weighted_finS_bound {h : ℕ} {w : Fin (h+1) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weighted (finS h) w ≤ a h * (∑ i, w i)^3 := by
  induction h with
  | zero => simp [weighted_zero, a]
  | succ h ih =>
    let x := ∑ i : Fin (h+1), w i.succ
    let u := ∑ i, w i
    have hx : 0 ≤ x := sum_nonneg fun i _ => hw i.succ
    have hu : 0 ≤ u := sum_nonneg fun i _ => hw i
    have ht := (ratio_mem h).1
    have hk : 0 ≤ 1-a h := by linarith [(a_bounds h).2]
    rw [weighted_finS_succ]
    refine (add_le_add_right (ih (w := fun i => w i.succ) (fun i => hw i.succ)) _).trans ?_
    apply sub_nonneg.mp
    rw [deficit h x u]
    positivity

/-- Attainment at arbitrary total mass, by prepending the new zero color. -/
theorem weighted_finS_attains (h : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ w : Fin (h+1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = u ∧
      weighted (finS h) w = a h * u^3 := by
  induction h generalizing u with
  | zero => exact ⟨fun _ => u,fun _ => hu,by simp,by simp [weighted_zero, a]⟩
  | succ h ih =>
    obtain ⟨lo,hi⟩ := ratio_mem h
    obtain ⟨v,hv,sv,ev⟩ := ih (mul_nonneg lo hu)
    let w : Fin (h+2) → ℝ := Fin.cons (u - ratio h*u) v
    have head : w 0 = u - ratio h*u := by simp [w]
    have tail : (fun i : Fin (h+1) => w i.succ) = v := by
      funext i
      simp [w]
    have sw : ∑ i, w i = u := by
      rw [Fin.sum_univ_succ, head, tail, sv, sub_add_cancel]
    refine ⟨w,?_,sw,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [head]; exact sub_nonneg.mpr (mul_le_of_le_one_left hu hi)
      | succ i => simpa [w] using hv i
    · rw [weighted_finS_succ]
      rw [sw, tail, sv, ev]
      apply Eq.symm
      apply sub_eq_zero.mp
      rw [deficit, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]

/-- Lemma 18. The weighted maximum over the h+1 colors is attained. -/
theorem weighted_finS_max (h : ℕ) :
    IsGreatest {d | ∃ w : Fin (h+1) → ℝ, probability w ∧ weighted (finS h) w = d} (a h) := by
  obtain ⟨w,hw,sw,ew⟩ := weighted_finS_attains h (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨⟨w,⟨hw,sw⟩,by simpa using ew⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  simpa only [hv.2, one_pow, mul_one] using weighted_finS_bound hv.1

end
end Jewel
