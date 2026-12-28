import BlockDual
import BlockOpt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Lattice.Fold

/-! Consecutive blocks on the color set used by the rank construction. -/
namespace Jewel.Block
open Finset
noncomputable section

variable {m : ℕ} (q : ℕ) (n : Fin m → ℕ)

def total := q + ∑ j, n j

/-- First index of block j, after the low colors and all earlier blocks. -/
def offset (j : Fin m) := q + ∑ i with i < j, n i

theorem le_offset (j : Fin m) : q ≤ offset q n j := Nat.le_add_right _ _

private theorem through (j : Fin m) :
    offset q n j + n j = q + ∑ i ∈ insert j (univ.filter (· < j)), n i := by
  rw [sum_insert (by simp)]
  unfold offset
  omega

theorem separated {i j : Fin m} (h : i < j) : offset q n i + n i ≤ offset q n j := by
  rw [through]
  apply Nat.add_le_add_left
  apply sum_le_sum_of_subset
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · exact mem_filter.mpr ⟨mem_univ _,h⟩
  exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 h⟩

theorem block_end (j : Fin m) : offset q n j + n j ≤ total q n := by
  rw [through]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _

def low (i : Fin q) : Fin (total q n) :=
  ⟨i, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

def high (j : Fin m) (i : Fin (n j)) : Fin (total q n) :=
  ⟨offset q n j + i, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (block_end q n j)⟩

theorem low_lt (i : Fin q) : (low q n i).val < q := i.isLt

theorem high_ge (j : Fin m) (i : Fin (n j)) : q ≤ (high q n j i).val :=
  (le_offset q n j).trans (Nat.le_add_right _ _)

theorem high_before {j k : Fin m} (h : j < k) (i : Fin (n j)) :
    (high q n j i).val < offset q n k :=
  lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (separated q n h)

theorem high_lt {j k : Fin m} (h : j < k) (i : Fin (n j)) (l : Fin (n k)) :
    high q n j i < high q n k l :=
  Nat.lt_of_lt_of_le (high_before q n h i) (Nat.le_add_right _ _)

theorem high_lt_iff (j : Fin m) (i l : Fin (n j)) :
    high q n j i < high q n j l ↔ i < l := Nat.add_lt_add_iff_left

private def index : Fin q ⊕ (Σ j, Fin (n j)) → Fin (total q n)
  | .inl i => low q n i
  | .inr ⟨j,i⟩ => high q n j i

private theorem index_injective : Function.Injective (index q n) := by
  rintro (i | ⟨j,i⟩) (l | ⟨k,l⟩) h
  · have e := congrArg Fin.val h
    exact congrArg Sum.inl (Fin.ext e)
  · change low q n i = high q n k l at h
    exact False.elim ((low_lt q n i).not_ge (h.symm ▸ high_ge q n k l))
  · change high q n j i = low q n l at h
    exact False.elim ((low_lt q n l).not_ge (h ▸ high_ge q n j i))
  · change high q n j i = high q n k l at h
    rcases lt_trichotomy j k with hj | rfl | hk
    · exact False.elim ((high_lt q n hj i l).ne h)
    · have e : i = l := by simpa [high, Fin.ext_iff] using h
      rw [e]
    · exact False.elim ((high_lt q n hk l i).ne h.symm)

/-- Every color occurs exactly once in the low part or a high block. -/
def layout : Fin q ⊕ (Σ j, Fin (n j)) ≃ Fin (total q n) :=
  Equiv.ofBijective (index q n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨index_injective q n, by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin]
      simp [total]⟩)

theorem sum_layout (p : Fin (total q n) → ℝ) :
    ∑ a, p a = (∑ i, p (low q n i)) + ∑ j, ∑ i, p (high q n j i) := by
  rw [← (layout q n).sum_comp p, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-- On a high color take the greatest block start at or below it. -/
def startsAt (b : ℕ) := (univ.filter fun j => offset q n j ≤ b).sup (offset q n)

theorem starts_high (j : Fin m) (i : Fin (n j)) :
    startsAt q n (high q n j i).val = offset q n j := by
  unfold startsAt
  refine le_antisymm (Finset.sup_le ?_) (le_sup (b := j)
    (mem_filter.mpr ⟨mem_univ _, Nat.le_add_right _ _⟩))
  intro k hk
  rcases lt_trichotomy k j with h | rfl | h
  · exact (Nat.le_add_right _ _).trans (separated q n h)
  · exact le_rfl
  exact False.elim ((high_before q n h i).not_ge (mem_filter.mp hk).2)

theorem layout_starts : Starts (total q n) q (startsAt q n) := by
  constructor
  · intro b hb hN
    obtain ⟨i | ⟨j,i⟩,e⟩ := (layout q n).surjective ⟨b,hN⟩
    · exact False.elim ((low_lt q n i).not_ge (show q ≤ (layout q n (.inl i)).val by
        rw [e]; exact hb))
    have he : (high q n j i).val = b := congrArg Fin.val e
    rw [← he, starts_high]
    exact ⟨le_offset q n j, Nat.le_add_right _ _⟩
  · intro a b _ hab _
    exact Finset.sup_mono fun k hk =>
      mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hk).2 hab⟩

end
end Jewel.Block
