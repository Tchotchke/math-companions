import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Jewel.BlockOpt
open Finset
noncomputable section

variable {J : Type*} [Fintype J]

def w (r z : ℝ) : ℝ := (1 + (r-1)*z)/r
def S (n : J → ℝ) (z : ℝ) : ℝ := ∑ j, 1 / w (n j) z
def opt (n : J → ℝ) (z : ℝ) (j : J) : ℝ := z / (w (n j) z * S n z)
def loss (n : J → ℝ) (q z : ℝ) (u : J → ℝ) : ℝ :=
  (1-z)^2/q + ∑ j, w (n j) z * u j ^ 2
def value (n : J → ℝ) (q z : ℝ) : ℝ := (1-z)^2/q + z^2/S n z

theorem weight_pos {r z : ℝ} (hr : 0 < r) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 < w r z := by
  apply div_pos _ hr
  rcases hz.1.eq_or_lt with h|h
  · simp [← h]
  nlinarith [hz.2, mul_pos hr h]

variable [Nonempty J] {n : J → ℝ} {q z : ℝ}

theorem S_pos (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 < S n z := by
  exact sum_pos (fun j _ => one_div_pos.mpr (weight_pos (hn j) hz)) univ_nonempty

theorem opt_nonneg (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1) (j : J) :
    0 ≤ opt n z j :=
  div_nonneg hz.1 (mul_pos (weight_pos (hn j) hz) (S_pos hn hz)).le

theorem sum_opt (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∑ j, opt n z j = z := by
  calc
    _ = ∑ j, (z / S n z) * (1 / w (n j) z) := by
      refine sum_congr rfl fun j _ => ?_
      unfold opt
      ring
    _ = z := by
      rw [← mul_sum]
      exact div_mul_cancel₀ z (S_pos hn hz).ne'

/-- The loss exceeds the proposed minimum by a sum of weighted squares. -/
theorem gap (q : ℝ) (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (u : J → ℝ) (hu : ∑ j, u j = z) :
    loss n q z u - value n q z = ∑ j, w (n j) z * (u j - opt n z j)^2 := by
  have hS := S_pos hn hz
  have h (j : J) : w (n j) z * (u j - opt n z j)^2 =
      w (n j) z * u j ^ 2 - (2*z / S n z) * u j + (z / S n z) * opt n z j := by
    have hw := weight_pos (hn j) hz
    unfold opt
    field_simp
    ring
  unfold loss value
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu, sum_opt hn hz]
  ring

theorem lower (q : ℝ) (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (u : J → ℝ) (hu : ∑ j, u j = z) : value n q z ≤ loss n q z u := by
  rw [← sub_nonneg, gap q hn hz u hu]
  exact sum_nonneg fun j _ => mul_nonneg (weight_pos (hn j) hz).le (sq_nonneg _)

theorem attain (q : ℝ) (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    loss n q z (opt n z) = value n q z := by
  rw [← sub_eq_zero, gap q hn hz _ (sum_opt hn hz)]
  simp

theorem minimum (hq : 0 < q) (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 < value n q z ∧
    (∀ j, 0 ≤ opt n z j) ∧ (∑ j, opt n z j = z) ∧
    loss n q z (opt n z) = value n q z ∧
    ∀ u : J → ℝ, (∑ j, u j = z) → value n q z ≤ loss n q z u := by
  refine ⟨?_, opt_nonneg hn hz, sum_opt hn hz, attain q hn hz, lower q hn hz⟩
  unfold value
  have hS := S_pos hn hz
  rcases hz.1.eq_or_lt with h|h
  · simpa [← h] using hq
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

theorem unique (hn : ∀ j, 0 < n j) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (u : J → ℝ) (hu : ∑ j, u j = z) (he : loss n q z u = value n q z) :
    u = opt n z := by
  have h := (gap q hn hz u hu).symm.trans (sub_eq_zero.mpr he)
  have ht := (sum_eq_zero_iff_of_nonneg
    (fun (j : J) _ => mul_nonneg (weight_pos (hn j) hz).le
        (sq_nonneg (u j - opt n z j)))).mp h
  funext j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (ht j (mem_univ _))).resolve_left (weight_pos (hn j) hz).ne'))

section Colors

variable {Q : ℕ} {N : J → ℕ}

/-- The individual color contribution is smallest at the uniform split. -/
theorem split_bound {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (m : ℝ)
    (hx : ∑ i, x i = m) : m^2 / k ≤ ∑ i, x i ^ 2 := by
  have h : 0 ≤ ∑ i, (x i - m/k)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he : ∑ i, (x i - m/k)^2 = (∑ i, x i^2) - m^2/k := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ h)

theorem split_equal {k : ℕ} (hk : 0 < k) (m : ℝ) :
    (∑ _ : Fin k, m / k) = m ∧ (∑ _ : Fin k, (m/k)^2) = m^2/k := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor <;> field_simp

def colorLoss (z : ℝ) (x : Fin Q → ℝ) (y : ∀ j, Fin (N j) → ℝ) : ℝ :=
  (∑ i, x i ^ 2) + ∑ j, ((∑ i, y j i ^ 2) +
    z * ((∑ i, y j i)^2 - (∑ i, y j i ^ 2)))

private theorem compress {r m z : ℝ} (hr : 0 < r) :
    m^2/r + z * (m^2 - m^2/r) = w r z * m^2 := by
  unfold w
  field_simp

omit [Nonempty J] in
/-- Compressing all individual colors into block masses preserves the optimum. -/
theorem compress_lower (hQ : 0 < Q) (hN : ∀ j, 0 < N j) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (x : Fin Q → ℝ) (y : ∀ j, Fin (N j) → ℝ) (hx : ∑ i, x i = 1-z) :
    loss (fun j => ↑(N j)) Q z (fun j => ∑ i, y j i) ≤ colorLoss z x y := by
  refine add_le_add (split_bound hQ x _ hx) (sum_le_sum ?_)
  intro j _
  have hn : 0 < (N j : ℝ) := by exact_mod_cast hN j
  rw [← compress hn]
  have h := split_bound (hN j) (y j) _ rfl
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)]

omit [Nonempty J] in
theorem compress_attain (hQ : 0 < Q) (hN : ∀ j, 0 < N j) (z : ℝ) (u : J → ℝ) :
    colorLoss (Q := Q) (N := N) z (fun _ => (1-z)/Q) (fun j _ => u j / N j) =
      loss (fun j => ↑(N j)) Q z u := by
  unfold colorLoss loss
  rw [(split_equal hQ (1-z)).2]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [(split_equal (hN j) (u j)).1, (split_equal (hN j) (u j)).2]
  exact compress (by exact_mod_cast hN j)

theorem color_lower (hQ : 0 < Q) (hN : ∀ j, 0 < N j) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (x : Fin Q → ℝ) (y : ∀ j, Fin (N j) → ℝ)
    (hx : ∑ i, x i = 1-z) (hy : ∑ j, ∑ i, y j i = z) :
    value (fun j => ↑(N j)) Q z ≤ colorLoss z x y :=
  (lower _ (fun j => by exact_mod_cast hN j) hz _ hy).trans (compress_lower hQ hN hz x y hx)

theorem color_attain (hQ : 0 < Q) (hN : ∀ j, 0 < N j) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∃ (x : Fin Q → ℝ) (y : ∀ j, Fin (N j) → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ j i, 0 ≤ y j i) ∧
      (∑ i, x i = 1-z) ∧ (∑ j, ∑ i, y j i = z) ∧
      colorLoss z x y = value (fun j => ↑(N j)) Q z := by
  let n (j : J) : ℝ := N j
  have hn : ∀ j, 0 < n j := fun j => by unfold n; exact_mod_cast hN j
  refine ⟨fun _ => (1-z)/Q, fun j _ => opt n z j / N j,
    fun _ => div_nonneg (sub_nonneg.mpr hz.2) (by positivity),
    fun j _ => div_nonneg (opt_nonneg hn hz j) (by positivity), (split_equal hQ _).1,
    ?_, (compress_attain hQ hN z _).trans (attain Q hn hz)⟩
  exact (sum_congr rfl (fun j _ => (split_equal (hN j) _).1)).trans (sum_opt hn hz)

end Colors
end
end Jewel.BlockOpt
