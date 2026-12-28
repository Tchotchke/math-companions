import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

namespace Jewel

abbrev Vec (p d : ℕ) := Fin d → ZMod p

def dot {p d : ℕ} (x y : Vec p d) : ZMod p := ∑ i, x i * y i

variable {p d : ℕ} [Fact p.Prime]

theorem cardVec : Fintype.card (Vec p d) = p^d := by
  simp [Vec, ZMod.card]

/-- A nonzero difference of columns agrees in exactly a fraction 1/p of rows. -/
private theorem balance (y z : Vec p d) (hne : y ≠ z) :
    p * (univ.filter (fun x => dot x y = dot x z)).card = p^d := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
    by_contra! h
    exact hne (funext h)
  let D (x : Vec p d) := dot x y - dot x z
  let w (j : Fin d) : ZMod p := if j = i then (y i - z i)⁻¹ else 0
  have hw : D w = 1 := by
    unfold D dot
    simp only [w, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ← mul_sub]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
  have hadd (x : Vec p d) (a : ZMod p) : D (x + a • w) = D x + a := by
    have ht (v : Vec p d) : dot (x + a • w) v = dot x v + a * dot w v := by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, mul_sum]
    change dot (x + a • w) y - dot (x + a • w) z = D x + a
    rw [ht, ht, add_sub_add_comm, ← mul_sub]
    change D x + a * D w = D x + a
    rw [hw, mul_one]
  have eq (a : ZMod p) : (univ.filter (fun x => D x = a)).card =
      (univ.filter (fun x => dot x y = dot x z)).card := by
    refine card_bij' (fun x _ => x + (-a) • w) (fun x _ => x + a • w) ?_ ?_ ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mp ?_⟩
      change D (x + (-a) • w) = 0
      rw [hadd, (mem_filter.mp hx).2, add_neg_cancel]
    · intro x hx
      have hd : D x = 0 := sub_eq_zero.mpr (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [hadd, hd, zero_add]⟩
    · intro x _
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc, neg_mul, neg_add_cancel, add_zero]
    · intro x _
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc, neg_mul, add_neg_cancel, add_zero]
  have hf := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := D)
    (by intro x _; exact mem_univ _)
  simpa only [eq, sum_const, card_univ, ZMod.card, smul_eq_mul, cardVec] using hf.symm

private def k (a c : ZMod p) : ℤ := (if a = c then (p:ℤ) else 0) - 1

private theorem correlation (a b : ZMod p) :
    (∑ c, k a c * k b c) = (if a = b then (p:ℤ)^2 else 0) - p := by
  have h (c : ZMod p) : k a c * k b c =
      (if a = c then (if c = b then (p:ℤ)^2 else 0) else 0)
      - (if a = c then (p:ℤ) else 0) - (if b = c then (p:ℤ) else 0) + 1 := by
    by_cases ha : a = c <;> by_cases hb : b = c <;>
      simp [k, ha, hb, eq_comm (a := c) (b := b)] <;> ring
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul]
  ring

private theorem orthog (y z : Vec p d) :
    (∑ x : Vec p d, ∑ c, k (dot x y) c * k (dot x z) c) =
    if y = z then ((p:ℤ)^2 - p) * p^d else 0 := by
  simp only [correlation]
  by_cases h : y = z
  · subst z
    simp
    ring
  rw [ite_eq_right h, sum_sub_distrib, ← sum_filter]
  simp only [sum_const, card_univ, cardVec, nsmul_eq_mul]
  push_cast
  have ht : (p:ℤ) * (univ.filter (fun x => dot x y = dot x z)).card = (p:ℤ)^d := by
    exact_mod_cast balance y z h
  rw [← ht]
  ring

private theorem shuffle {X Y C : Type} (A : Finset X) (D : Finset C)
    (B : Finset Y) (f : X → C → Y → Y → ℤ) :
    (∑ x ∈ A, ∑ c ∈ D, ∑ y ∈ B, ∑ z ∈ B, f x c y z) =
    ∑ y ∈ B, ∑ z ∈ B, ∑ x ∈ A, ∑ c ∈ D, f x c y z := by
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]

/-- Exact variance summed over all rows and all colors. -/
private theorem variance (B : Finset (Vec p d)) :
    (∑ x : Vec p d, ∑ c, (∑ y ∈ B, k (dot x y) c)^2) =
      (B.card:ℤ) * (((p:ℤ)^2 - p) * p^d) := by
  calc
    _ = ∑ x : Vec p d, ∑ c : ZMod p, ∑ y ∈ B, ∑ z ∈ B,
          k (dot x y) c * k (dot x z) c := by
      simp only [sq, sum_mul_sum]
    _ = _ := by
      rw [shuffle]
      simp only [orthog, sum_ite_eq]
      rw [sum_congr (g := fun _ => ((p:ℤ)^2 - p) * p^d) rfl
        (fun y hy => ite_eq_left hy)]
      rw [sum_const, nsmul_eq_mul]

def residual (B : Finset (Vec p d)) (x : Vec p d) (c : ZMod p) : ℤ :=
  (p:ℤ) * (B.filter fun y => dot x y = c).card - B.card

theorem total_variance (B : Finset (Vec p d)) :
    (∑ x, ∑ c, (residual B x c)^2) = (B.card:ℤ) * (((p:ℤ)^2 - p) * p^d) := by
  have he (x : Vec p d) (c : ZMod p) : residual B x c = ∑ y ∈ B, k (dot x y) c := by
    unfold residual k
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, mul_comm]
  simp only [he]
  exact variance B

theorem mixing {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    (B : Finset (Vec p d)) (c : ZMod p) :
    (Finset.univ.filter (fun x : Vec p d =>
      2*p*(B.filter (fun y => dot x y = c)).card < B.card)).card * B.card ≤ 4 * p^2 * p^d := by
  have _ := hd
  let A := univ.filter fun x : Vec p d =>
    2*p*(B.filter (fun y => dot x y = c)).card < B.card
  let R (x : Vec p d) := ∑ a : ZMod p, (∑ y ∈ B, k (dot x y) a)^2
  have low (x : Vec p d) (hx : x ∈ A) : (B.card:ℤ)^2 ≤ 4 * R x := by
    let n := (B.filter (fun y => dot x y = c)).card
    have hn : 2 * (p:ℤ) * n < (B.card:ℤ) := by
      exact_mod_cast (mem_filter.mp hx).2
    have hres : (∑ y ∈ B, k (dot x y) c) = (p:ℤ) * n - B.card := by
      unfold k
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, mul_comm]
    have hs : (∑ y ∈ B, k (dot x y) c)^2 ≤ R x :=
      single_le_sum (f := fun a => (∑ y ∈ B, k (dot x y) a)^2)
        (fun _ _ => sq_nonneg _) (mem_univ c)
    rw [hres] at hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show (0:ℤ) ≤ B.card by simp)]
  have high : (∑ x ∈ A, R x) ≤ ∑ x : Vec p d, R x := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro x _ _
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hl := sum_le_sum low
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hl
  have hv : (∑ x : Vec p d, R x) = (B.card:ℤ) * (((p:ℤ)^2 - p) * p^d) :=
    variance B
  rw [hv] at high
  rcases Nat.eq_zero_or_pos B.card with h|h
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ h
  have hh : (B.card:ℤ) * (A.card * (B.card:ℤ)) ≤ (B.card:ℤ) * (4 * (p:ℤ)^2 * p^d) := by
    have hp : (0:ℤ) ≤ (B.card:ℤ) * p * (p:ℤ)^d := by positivity
    linarith
  exact_mod_cast hh

end Jewel
