import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace Jewel
noncomputable section
def a : ℕ → ℝ
  | 0 => 0
  | h+1 => 2 / Real.sqrt (27 * (1 - a h))
theorem a_bounds (h : ℕ) : 0 ≤ a h ∧ a h < 2/3 := by
  induction h with
  | zero => norm_num [a]
  | succ h ih =>
    have pos : 0 < 27*(1-a h) := by linarith [ih.2]
    have big : 3 < Real.sqrt (27*(1-a h)) := by
      nlinarith [Real.sq_sqrt pos.le, Real.sqrt_nonneg (27*(1-a h)),ih.2]
    rw [a]
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
theorem a_sq (h : ℕ) : a (h+1)^2 = 4 / (27*(1-a h)) := by
  have pos : 0 < 27*(1-a h) := by linarith [(a_bounds h).2]
  rw [a,div_pow,Real.sq_sqrt pos.le]
  norm_num
end
end Jewel
