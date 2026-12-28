import FiberProduct

/-! Missing words in a palette mapping to P. First count words, then normalize
by the cube of the number of colors to obtain the missing mass. -/

open Finset
noncomputable section
namespace Gate.Fiber

def mass (a b c : ℝ) := a^2*b + a^2*c + a*b*c
def least (a b c : ℝ) := min (a^2*b) (min (a^2*c) (a*b*c))

theorem least_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ least a b c := by
  unfold least
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

theorem words {i j k : Fin 3} (p : P i j k) :
    (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨
    (i = 1 ∧ j = 2 ∧ k = 0) := by
  unfold P at p
  omega

theorem least_le (u : Fin 3 → ℝ) {i j k : Fin 3} (p : P i j k) :
    least (u 0) (u 1) (u 2) ≤ u i * u j * u k := by
  unfold least
  rcases words p with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact min_le_of_left_le (by apply le_of_eq; ring)
  · exact min_le_of_right_le (min_le_of_left_le (by apply le_of_eq; ring))
  · exact min_le_of_right_le (min_le_of_right_le (by apply le_of_eq; ring))

def mark (u i : Fin 3) : ℝ := if u = i then 1 else 0

theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

open Classical in
theorem boxes (i j k : Fin 3) :
    (if P i j k then (1:ℝ) else 0) =
      mark i 0 * mark j 1 * mark k 0 + mark i 0 * mark j 2 * mark k 0 +
      mark i 1 * mark j 2 * mark k 0 := by
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    rcases three k with rfl|rfl|rfl <;> norm_num [mark, P]

variable {C : Type} [Fintype C] (φ : C → Fin 3)
def size (i : Fin 3) : ℝ := ∑ x, mark (φ x) i
def propn (i : Fin 3) : ℝ := size φ i / (Fintype.card C : ℝ)
def full : Rel C := fun x y z => P (φ x) (φ y) (φ z)

theorem size_nonneg (i : Fin 3) : 0 ≤ size φ i :=
  sum_nonneg fun x _ => by unfold mark; split <;> norm_num

theorem propn_nonneg (i : Fin 3) : 0 ≤ propn φ i :=
  div_nonneg (size_nonneg φ i) (by positivity)

theorem propn_sum (hn : 0 < Fintype.card C) :
    propn φ 0 + propn φ 1 + propn φ 2 = 1 := by
  have part (i : Fin 3) : mark i 0 + mark i 1 + mark i 2 = 1 := by
    rcases three i with rfl|rfl|rfl <;> norm_num [mark]
  unfold propn size
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  simp only [part, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hn.ne')

theorem box_count (i j k : Fin 3) :
    size φ i * size φ j * size φ k =
    ∑ x, ∑ y, ∑ z, mark (φ x) i * mark (φ y) j * mark (φ z) k := by
  unfold size
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]

theorem full_count : count (full φ) = mass (size φ 0) (size φ 1) (size φ 2) := by
  classical
  unfold count full
  simp only [boxes, sum_add_distrib, ← box_count, mass]
  ring

variable {T : Rel C}

theorem delta_nonneg (hom : ∀ x y z, T x y z → P (φ x) (φ y) (φ z)) :
    0 ≤ count (full φ) - count T := by
  classical
  apply sub_nonneg.mpr
  unfold count
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  by_cases h : T x y z
  · simp [full, h, hom _ _ _ h]
  · simp only [h, ↓reduceIte]
    split <;> norm_num

/-- The distribution on a fiber is uniform. In the lifting argument it is used
only when all three fibers have positive size. -/
def uniform (i : Fin 3) (x : C) := mark (φ x) i / size φ i

theorem uniform_nonneg (i : Fin 3) (x : C) : 0 ≤ uniform φ i x :=
  div_nonneg (by unfold mark; split <;> norm_num) (size_nonneg φ i)

theorem uniform_sum {i : Fin 3} (h : 0 < size φ i) : ∑ x, uniform φ i x = 1 := by
  simp only [uniform, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

omit [Fintype C] in
open Classical in
theorem local_miss (hom : ∀ x y z, T x y z → P (φ x) (φ y) (φ z))
    {i j k : Fin 3} (p : P i j k) (x y z : C) :
    mark (φ x) i * mark (φ y) j * mark (φ z) k * miss T x y z ≤
      (if full φ x y z then (1:ℝ) else 0) - (if T x y z then (1:ℝ) else 0) := by
  by_cases t : T x y z
  · simp [miss, t, full, hom _ _ _ t]
  have zero : (0:ℝ) ≤ if full φ x y z then 1 else 0 := by split <;> norm_num
  by_cases a : φ x = i
  · by_cases b : φ y = j
    · by_cases c : φ z = k
      · simp [miss, t, full, a, b, c, p, mark]
      · simpa [miss, t, mark, c] using zero
    · simpa [miss, t, mark, b] using zero
  · simpa [miss, t, mark, a] using zero

theorem edge_loss (hom : ∀ x y z, T x y z → P (φ x) (φ y) (φ z))
    (pos : ∀ i, 0 < size φ i) (i j k : Fin 3) (p : P i j k) :
    least (size φ 0) (size φ 1) (size φ 2) *
      (∑ x, ∑ y, ∑ z, uniform φ i x * uniform φ j y * uniform φ k z * miss T x y z) ≤
      count (full φ) - count T := by
  classical
  have cancel (l : Fin 3) (x : C) : size φ l * uniform φ l x = mark (φ x) l := by
    unfold uniform
    exact mul_div_cancel₀ _ (pos l).ne'
  refine le_trans (mul_le_mul_of_nonneg_right (least_le (size φ) p) ?_) ?_
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (uniform_nonneg φ i x) (uniform_nonneg φ j y))
        (uniform_nonneg φ k z)) (miss_nonneg _ _ _ _)
  simp only [count, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  refine le_trans (le_of_eq ?_) (local_miss φ hom p x y z)
  rw [← cancel i x, ← cancel j y, ← cancel k z]
  ring

theorem missing_count {H : List Triple} (g : Good H P) (bad : ¬ Good H T)
    (hn : 0 < Fintype.card C) (hom : ∀ x y z, T x y z → P (φ x) (φ y) (φ z)) :
    least (size φ 0) (size φ 1) (size φ 2) ≤
      (H.length : ℝ) * (mass (size φ 0) (size φ 1) (size φ 2) - count T) := by
  rw [← full_count]
  have hd := delta_nonneg φ hom
  by_cases pos : ∀ i, 0 < size φ i
  · obtain ⟨d⟩ := Fintype.card_pos_iff.mp hn
    exact lift_union g bad d (uniform φ) φ (size φ) pos (fun _ _ => rfl)
      (fun i => uniform_sum φ (pos i))
      (least_nonneg (size_nonneg φ _) (size_nonneg φ _) (size_nonneg φ _)) hd
      (edge_loss φ hom pos)
  push Not at pos
  obtain ⟨i,hi⟩ := pos
  have zero := le_antisymm hi (size_nonneg φ i)
  refine le_trans ?_ (mul_nonneg (Nat.cast_nonneg _) hd)
  rcases three i with rfl|rfl|rfl
  · exact min_le_of_left_le (by simp [zero])
  · exact min_le_of_left_le (by simp [zero])
  · exact min_le_of_right_le (min_le_of_left_le (by simp [zero]))

theorem mass_scale (a b c n : ℝ) : mass (a/n) (b/n) (c/n) = mass a b c / n^3 := by
  unfold mass
  ring

theorem least_scale (a b c : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    least (a/n) (b/n) (c/n) = least a b c / n^3 := by
  unfold least
  rw [← min_div_div_right (pow_nonneg hn 3), ← min_div_div_right (pow_nonneg hn 3)]
  congr 1
  · ring
  · congr 1 <;> ring

end Gate.Fiber

namespace Gate
open Fiber

/-- Exact missing mass inequality for any homomorphism T → P. The three
arguments of mass and least are the proportions of colors in the fibers. -/
theorem missing_mass {H : List Triple} {C : Type} [Fintype C] {T : Rel C}
    (φ : C → Fin 3) (g : Good H P) (bad : ¬ Good H T) (pos : 0 < H.length)
    (hn : 0 < Fintype.card C) (hom : ∀ x y z, T x y z → P (φ x) (φ y) (φ z)) :
    least (propn φ 0) (propn φ 1) (propn φ 2) / (H.length : ℝ) ≤
      mass (propn φ 0) (propn φ 1) (propn φ 2) - den T := by
  have bound := missing_count φ g bad hn hom
  have n : (0 : ℝ) ≤ Fintype.card C := Nat.cast_nonneg _
  have m : (0 : ℝ) < H.length := by exact_mod_cast pos
  unfold propn den
  rw [least_scale _ _ _ n, mass_scale, ← sub_div, div_le_iff₀ m, div_mul_eq_mul_div,
    mul_comm _ (H.length : ℝ)]
  exact div_le_div_of_nonneg_right bound (pow_nonneg n 3)

end Gate
