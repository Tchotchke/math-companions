import MidpointDegree
import FieldCore

namespace Jewel.Midpoint
open Finset
variable {p s t i j : ℕ} [Fact p.Prime]

/-- The loss of a factor 2p is charged once for each selected neighbor.
Keeping the inequality in this direction avoids integer division. -/
def Sizes (s t i : ℕ) (C : ℕ → Finset (Vec p 8)) :=
  ∀ j, i ≤ j → j ≤ 2^s → t ≤ (2*p)^count i j * (C j).card

private def bad (i j : ℕ) (B : Finset (Vec p 8)) :=
  univ.filter (fun x => 2*p*(nb B x (target i j)).card < B.card)

private def weight (p i j : ℕ) := 1 + if j = 1 ∨ 0 < count i j then 2*p else 0

private theorem bad_bound (hp : 8*(2^s+1) < p) {B : Finset (Vec p 8)}
    (h : j ∈ future s i) (sz : t ≤ (2*p)^count i j * B.card) :
    (bad i j B).card * t ≤ 4*p*p^8 * weight p i j := by
  obtain ⟨hj, he⟩ := mem_future.mp h
  have ij := earlier he
  have h1 := once he
  have scaled : (bad i j B).card * t ≤ (bad i j B).card * B.card * (2*p)^count i j := by
    rw [mul_assoc, mul_comm B.card]
    exact Nat.mul_le_mul_left _ sz
  by_cases hroot : j = 1
  · have hi : i = 0 := by omega
    subst i
    have z : count 0 j = 0 := by simp [count]
    have mix : (bad 0 j B).card * B.card ≤ 4*p^2*p^8 :=
      mixing (by decide) B (target 0 j)
    rw [z, pow_zero, mul_one] at scaled
    refine (scaled.trans mix).trans ?_
    rw [weight, ite_eq_left (Or.inl hroot)]
    rw [show 4*p^2*p^8 = 4*p*p^8*p by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have ht : 0 < target i j ∧ target i j < p := by
    unfold target
    split_ifs <;> omega
  have hn : (target i j : ZMod p) ≠ 0 := by
    intro e
    exact ht.2.not_ge (Nat.le_of_dvd ht.1 ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have mix : (bad i j B).card * B.card ≤ 4*p*p^8 := mixing_nonzero B _ hn
  refine scaled.trans (Nat.mul_le_mul mix ?_)
  rcases show count i j = 0 ∨ count i j = 1 by omega with e|e
  · simp [weight, e, hroot]
  · simp [weight, e]

private theorem weight_sum (hs : 1 ≤ s) (p i : ℕ) :
    ∑ j ∈ future s i, weight p i j ≤ 4*p+2*s := by
  unfold weight
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  change (future s i).card + (costly s i).card * (2*p) ≤ _
  have := Nat.mul_le_mul_right (2*p) (costly_card s i)
  have := degree hs i
  omega

/-- Choose the next vertex so that every affected future set keeps at
least a 1/(2p) fraction. The union bound includes all future constraints. -/
theorem choose_vertex (hs : 1 ≤ s) (hp : 8*(2^s+1) < p)
    (large : 16*p^3*p^8*(4*p+2*s) < t*t)
    {C : ℕ → Finset (Vec p 8)} (sz : Sizes s t i C) (hi : i ≤ 2^s) :
    ∃ x ∈ C i, ∀ j ∈ future s i, viable (C j) (target i j) x := by
  classical
  let D := (future s i).biUnion (fun j => bad i j (C j))
  have cost : D.card * t ≤ 4*p*p^8 * (4*p+2*s) := by
    calc
      _ ≤ (∑ j ∈ future s i, (bad i j (C j)).card) * t :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ j ∈ future s i, 4*p*p^8 * weight p i j := by
        rw [sum_mul]
        apply sum_le_sum
        intro j hj
        obtain ⟨h,he⟩ := mem_future.mp hj
        exact bad_bound hp hj (sz j (earlier he).le h)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (weight_sum hs p i)
  have current : t ≤ (2*p)^2 * (C i).card :=
    (sz i le_rfl hi).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (count_le i i)))
  by_contra! no
  have cover : C i ⊆ D := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := no x hx
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hxj⟩⟩
  apply large.not_ge
  calc
    t*t ≤ (2*p)^2 * (D.card*t) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (current.trans
        (Nat.mul_le_mul_left _ (card_le_card cover)))
    _ ≤ (2*p)^2 * (4*p*p^8 * (4*p+2*s)) := Nat.mul_le_mul_left _ cost
    _ = _ := by ring

end Jewel.Midpoint
