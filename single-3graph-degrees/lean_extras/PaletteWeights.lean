import Model
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Densities of finite palettes and pushforward of weights. -/

namespace Jewel

noncomputable section
open Finset

variable {C V : Type} {F : Rel V}

open Classical in
def count [Fintype C] (T : Rel C) : ℝ :=
  ∑ a, ∑ b, ∑ c, if T a b c then (1 : ℝ) else 0

def den [Fintype C] (T : Rel C) := count T / (Fintype.card C : ℝ)^3

def spectrum (F : Rel V) : Set ℝ :=
  {d | ∃ (D : Type) (_ : Fintype D) (T : Rel D),
    0 < Fintype.card D ∧ ¬Good F T ∧ den T = d}

section Weights
variable [Fintype C]

def probability (w : C → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

open Classical in
def weighted (T : Rel C) (w : C → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if T a b c then w a * w b * w c else 0

end Weights

/-- All weighted densities of finite palettes failing to color F. -/
def weightedSpectrum (F : Rel V) : Set ℝ :=
  {x | ∃ (D : Type) (_ : Fintype D) (T : Rel D) (w : D → ℝ),
      probability w ∧ ¬ Good F T ∧ weighted T w = x}

variable {D : Type} [Fintype C] [Fintype D]

open Classical in
/-- Add all weights with the same image color. -/
def pushWeight (f : C → D) (w : C → ℝ) (i : D) : ℝ :=
  ∑ x, if f x = i then w x else 0

private theorem push_sum (f : C → D) (w : C → ℝ) (g : D → ℝ) :
    (∑ i, pushWeight f w i * g i) = ∑ x, w x * g (f x) := by
  classical
  unfold pushWeight
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem push_probability (f : C → D) {w : C → ℝ} (hw : probability w) :
    probability (pushWeight f w) := by
  refine ⟨fun i => sum_nonneg fun x _ => ?_,?_⟩
  · split
    · exact hw.1 x
    · exact le_rfl
  · simpa only [mul_one, hw.2] using push_sum f w (fun _ => 1)

open Classical in
private theorem weighted_nested (T : Rel C) (w : C → ℝ) :
    weighted T w = ∑ x, w x * ∑ y, w y * ∑ z, w z * (if T x y z then 1 else 0) := by
  unfold weighted
  simp only [mul_sum, mul_ite, mul_one, mul_zero, mul_assoc]

/-- A homomorphism may add words, and merging the weights counts all of them. -/
theorem weighted_le_push {T : Rel C} {U : Rel D} {f : C → D}
    (hom : ∀ x y z, T x y z → U (f x) (f y) (f z)) {w : C → ℝ} (hw : probability w) :
    weighted T w ≤ weighted U (pushWeight f w) := by
  classical
  have eq : weighted U (pushWeight f w) =
      weighted (fun x y z => U (f x) (f y) (f z)) w := by
    simp only [weighted_nested, push_sum]
  rw [eq]
  unfold weighted
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  by_cases e : T x y z
  · simp [e, hom x y z e]
  simp only [e, ↓reduceIte]
  split
  · exact mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (hw.1 _)
  · exact le_rfl

/-- Uniform weights recover the ordinary density on a nonempty color set. -/
theorem uniform_density (T : Rel C) (hn : 0 < Fintype.card C) :
    ∃ w, probability w ∧ weighted T w = den T := by
  classical
  have hp : (0:ℝ) < Fintype.card C := by exact_mod_cast hn
  refine ⟨fun _ => 1/(Fintype.card C:ℝ), ⟨fun _ => by positivity, ?_⟩, ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  unfold weighted den count
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  split <;> ring

theorem uniform_inclusion (F : Rel V) : spectrum F ⊆ weightedSpectrum F := by
  rintro _ ⟨D, inst, T, hD, hn, rfl⟩
  obtain ⟨w, hw, he⟩ := uniform_density T hD
  exact ⟨D, inst, T, w, hw, hn, he⟩

end
end Jewel
