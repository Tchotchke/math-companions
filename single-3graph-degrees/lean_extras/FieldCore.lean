import Embed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
namespace Jewel
open Finset
set_option maxHeartbeats 1200000
variable {p d : ℕ} [Fact p.Prime]

theorem scalar_invariance (B : Finset (Vec p d)) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ x, residual B x a ^ 2) = ∑ x, residual B x b ^ 2 := by
  let t := b / a
  have ht : t ≠ 0 := div_ne_zero hb ha
  let e : Vec p d ≃ Vec p d :=
    ⟨fun x => t • x, fun x => t⁻¹ • x,
      fun x => by simp [smul_smul, ht], fun x => by simp [smul_smul, ht]⟩
  apply Fintype.sum_equiv e
  intro x
  have he : (B.filter fun y => dot (e x) y = b) = B.filter fun y => dot x y = a := by
    apply filter_congr
    intro y _
    have hs : dot (e x) y = t * dot x y := by
      change dot (t • x) y = _
      simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
    have hab : t * a = b := div_mul_cancel₀ b ha
    rw [hs, ← hab,mul_right_inj' ht]
  simp only [residual, he]

theorem variance_nonzero (B : Finset (Vec p d)) (c : ZMod p) (hc : c ≠ 0) :
    (∑ x, residual B x c ^ 2) ≤ (p:ℤ) * p^d * B.card := by
  let A := (univ : Finset (ZMod p)).erase 0
  have eq : (A.card:ℤ) = (p:ℤ)-1 := by
    have hp := (Fact.out (p:=p.Prime)).one_lt
    simp [A, card_erase_of_mem, ZMod.card, Nat.cast_sub hp.le]
  have h := total_variance B
  rw [sum_comm] at h
  have hi : (∑ a ∈ A, ∑ x, residual B x a ^ 2) ≤ (B.card:ℤ) * (((p:ℤ)^2 - p) * p^d) := by
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_congr (g := fun _ => ∑ x, residual B x c ^ 2) rfl
    (fun a ha => scalar_invariance B (mem_erase.mp ha).1 hc),sum_const,nsmul_eq_mul,eq] at hi
  have hp : (1:ℤ) < p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [hi]

theorem mixing_nonzero (B : Finset (Vec p d)) (c : ZMod p) (hc : c ≠ 0) :
    (univ.filter (fun x : Vec p d =>
      2*p*(B.filter (fun y => dot x y = c)).card < B.card)).card * B.card ≤ 4 * p * p^d := by
  let A := univ.filter fun x : Vec p d =>
    2*p*(B.filter (fun y => dot x y = c)).card < B.card
  have low (x : Vec p d) (hx : x ∈ A) : (B.card:ℤ)^2 ≤ 4 * residual B x c ^ 2 := by
    have hn : 2 * (p:ℤ) * (B.filter (fun y => dot x y = c)).card < (B.card:ℤ) := by
      exact_mod_cast (mem_filter.mp hx).2
    unfold residual
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show (0:ℤ) ≤ B.card by simp)]
  have high : (∑ x ∈ A, residual B x c ^ 2) ≤ (p:ℤ)*p^d*B.card :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
      (variance_nonzero B c hc)
  have hl := sum_le_sum low
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hl
  rcases Nat.eq_zero_or_pos B.card with h|h
  · simp [h]
  apply Nat.le_of_mul_le_mul_left _ h
  have hh : (B.card:ℤ) * (A.card * (B.card:ℤ)) ≤ (B.card:ℤ) * (4 * (p:ℤ) * p^d) := by
    linarith only [hl,high]
  exact_mod_cast hh

theorem selection_constants {s k p : ℕ} (hs : s < k) (hp : 8*k < p) :
    (4096:ℝ) * k^4 < (p:ℝ)^4 ∧
    (576:ℝ) * k^4 * (4+2*(s:ℝ)/p) < 4096*k^4 := by
  have h : 8*(k:ℝ) < p := by exact_mod_cast hp
  have h₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₁ : (2:ℝ)*s < p := by exact_mod_cast (show 2*s < p by omega)
  constructor
  · convert pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0) using 1
    ring
  · have e : (2:ℝ)*s/p < 1 := (div_lt_one (by linarith)).2 h₁
    nlinarith only [show (0:ℝ) < (k:ℝ)^4 by positivity,
      mul_lt_mul_of_pos_left e (show (0:ℝ) < (k:ℝ)^4 by positivity)]

private theorem parameter_aux {s k p : ℕ} (hs : s < k) (hp : 8*k < p) :
    ∃ t : ℕ, 0 < t ∧ k*k*(5*t) < p^8 ∧ 16*p^3*p^8*(4*p+2*s) < t*t := by
  have pk : 0 < k := by omega
  have pp : 0 < p := by omega
  have large : 30*k^2 < p^8 := by
    have u := Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)
    have v := Nat.pow_le_pow_right pp (by decide : 2 ≤ 8)
    nlinarith only [u,v,sq_nonneg k]
  let t := (p^8-1)/(5*k^2)
  have up : t*(5*k^2) ≤ p^8-1 := Nat.div_mul_le_self _ _
  have lo : p^8-1 < t*(5*k^2)+5*k^2 := Nat.lt_div_mul_add (by positivity)
  have low : p^8 ≤ t*(6*k^2) := by
    rw [show t*(6*k^2) = t*(5*k^2)+t*k^2 by ring]
    have h : 5*k^2 ≤ t*k^2 := by
      rw [show t*(5*k^2) = 5*(t*k^2) by ring] at lo
      omega
    omega
  have pt : 0 < t := Nat.pos_of_ne_zero fun e => by simp [e,pp.ne'] at low
  refine ⟨t,pt,?_,?_⟩
  · rw [show k*k*(5*t) = t*(5*k^2) by ring]
    omega
  have h4 : 4096*k^4 < p^4 := by
    exact_mod_cast (selection_constants hs hp).1
  have e : 4*p+2*s ≤ 5*p := by omega
  apply (Nat.mul_lt_mul_left (show 0 < (6*k^2)^2 by positivity)).mp
  calc
    _ ≤ (6*k^2)^2 * (16*p^3*p^8*(5*p)) := by gcongr
    _ = 2880*k^4 * p^12 := by ring
    _ < p^4 * p^12 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = p^8 * p^8 := by ring
    _ ≤ (t*(6*k^2))*(t*(6*k^2)) := Nat.mul_le_mul low low
    _ = _ := by ring

theorem parameters {s p : ℕ} (_hs : 1 ≤ s) (hp : 8 * (2^s+1) < p) :
    ∃ t : ℕ, 0 < t ∧ (2^s+1)*(2^s+1)*(5*t) < p^8 ∧ 16*p^3*p^8*(4*p+2*s) < t*t :=
  parameter_aux (Nat.lt_succ_of_lt Nat.lt_two_pow_self) hp
end Jewel
