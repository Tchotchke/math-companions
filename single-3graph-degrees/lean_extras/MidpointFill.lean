import MidpointSelect

namespace Jewel.Midpoint
open Finset

variable {p s t : ℕ} [Fact p.Prime]

/-- Fill the suffix starting at i. All constraints from positions before
i are encoded in C. The conclusion supplies all remaining constraints. -/
private theorem fill {i : ℕ} (hs : 1 ≤ s) (hp : 8*(2^s+1) < p)
    (large : 16*p^3*p^8*(4*p+2*s) < t*t)
    {C : ℕ → Finset (Vec p 8)} (sz : Sizes s t i C) :
    ∃ f : ℕ → Vec p 8, ∀ j, i ≤ j → j ≤ 2^s →
      f j ∈ C j ∧ ∀ k ∈ prev j, i ≤ k → dot (f k) (f j) = (target k j : ZMod p) := by
  by_cases hi : i ≤ 2^s
  · obtain ⟨x,hx,ok⟩ := choose_vertex hs hp large sz hi
    let D (j : ℕ) := if i ∈ prev j then nb (C j) x (target i j) else C j
    have next : Sizes s t (i+1) D := by
      intro j hj hj'
      have h := sz j (by omega) hj'
      rw [count_step]
      by_cases he : i ∈ prev j
      · have v := ok j (mem_future.mpr ⟨hj', he⟩)
        simp only [D, he, ↓reduceIte, pow_succ]
        rw [mul_assoc]
        exact h.trans (Nat.mul_le_mul_left _ v)
      · simpa only [D, he, ↓reduceIte] using h
    obtain ⟨f,hf⟩ := fill hs hp large next
    refine ⟨fun j => if j = i then x else f j, ?_⟩
    intro j ij hj
    by_cases e : j = i
    · subst j
      simp only [↓reduceIte]
      exact ⟨hx, fun k hk hki => False.elim ((earlier hk).not_ge hki)⟩
    simp only [ite_eq_right e]
    obtain ⟨hm,eq⟩ := hf j (by omega) hj
    have info : f j ∈ C j ∧ (i ∈ prev j → dot x (f j) = (target i j : ZMod p)) := by
      unfold D at hm
      split at hm
      · obtain ⟨a,b⟩ := unpack hm
        exact ⟨a,fun _ => b⟩
      · exact ⟨hm,fun h => by contradiction⟩
    refine ⟨info.1, ?_⟩
    intro k hk ik
    by_cases eki : k = i
    · subst k
      rw [ite_eq_left rfl]
      exact info.2 hk
    rw [ite_eq_right eki]
    exact eq k hk (by omega)
  · exact ⟨fun _ => 0,fun j hj hj' => False.elim (hi (hj.trans hj'))⟩
termination_by 2^s+1-i
decreasing_by omega

/-- All prescribed pairs are realized in the chosen chunks. -/
theorem select (hs : 1 ≤ s) (hp : 8*(2^s+1) < p)
    (large : 16*p^3*p^8*(4*p+2*s) < t*t)
    {B : ℕ → Finset (Vec p 8)} (bc : ∀ k, k < 2^s+1 → t ≤ (B k).card) :
    ∃ f : ℕ → Vec p 8, (∀ j, j ≤ 2^s → f j ∈ B (pos s j)) ∧
      ∀ j, j ≤ 2^s → ∀ k ∈ prev j, dot (f k) (f j) = (target k j : ZMod p) := by
  have sz : Sizes s t 0 (fun j => B (pos s j)) := by
    intro j _ hj
    simpa [count] using bc (pos s j) (Nat.lt_succ_of_le (pos_le hj))
  obtain ⟨f,hf⟩ := fill hs hp large sz
  exact ⟨f,fun j hj => (hf j (Nat.zero_le _) hj).1,
    fun j hj k hk => (hf j (Nat.zero_le _) hj).2 k hk (Nat.zero_le _)⟩

theorem labels (hp : 8*(2^s+1) < p) {f : ℕ → Vec p 8}
    (hd : ∀ j, j ≤ 2^s → ∀ k ∈ prev j, dot (f k) (f j) = (target k j : ZMod p))
    {b : ℕ} (hb : 0 < b) (hi : b < 2^(s+1)) : dye (f (L b)) (f (R b)) = b := by
  rw [pow_succ] at hi
  by_cases h : b = 1
  · subst b
    rw [root.1, root.2]
    have d := hd 1 (Nat.two_pow_pos _) 0 (by simp [prev])
    rw [show target 0 1 = 0 by simp [target]] at d
    exact dyed d (by omega)
  have hm : 0 < b/2 := by omega
  have mid := hd (b/2+1) (by omega)
  rw [prev_mid hm] at mid
  rcases show b = 2*(b/2) ∨ b = 2*(b/2)+1 by omega with he | he
  · have a := left hm
    rw [← he] at a
    rw [a.1, a.2]
    have d := mid (L (b/2)) (by simp)
    rw [(targets hm).1] at d
    rw [dyed d (by omega)]
    omega
  · have a := right hm
    rw [← he] at a
    rw [a.1, a.2, dye, dot_symm]
    have d := mid (R (b/2)) (by simp)
    rw [(targets hm).2] at d
    exact (dyed d (by omega)).trans he.symm

end Jewel.Midpoint
