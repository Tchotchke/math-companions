import Midpoint

namespace Jewel.Midpoint
open Finset

/-- Exactly the earlier neighbors of vertex j. -/
def prev (j : ℕ) : Finset ℕ :=
  if j = 0 then ∅ else if j = 1 then {0} else {L (j-1), R (j-1)}

theorem prev_mid {b : ℕ} (hb : 0 < b) : prev (b+1) = {L b, R b} := by
  simp [prev, hb.ne']

theorem prev_card {j : ℕ} (hj : 2 ≤ j) : (prev j).card = 2 := by
  rw [prev, ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
    card_pair (endpoints (b:=j-1) (by omega)).1]

theorem prev_le (j : ℕ) : (prev j).card ≤ 2 := by
  by_cases h : 2 ≤ j
  · exact (prev_card h).le
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp [prev]

theorem earlier {i j : ℕ} (h : i ∈ prev j) : i < j := by
  rcases j with _ | b
  · simp [prev] at h
  by_cases hb : b = 0
  · subst b
    simp [prev] at h
    omega
  rw [prev_mid (by omega), mem_insert, mem_singleton] at h
  have := endpoints (b:=b) (by omega)
  omega

/-- A target is the interval label minus one. -/
def target (i j : ℕ) : ℕ :=
  if j = 1 then 0 else if i = L (j-1) then 2*(j-1)-1 else 2*(j-1)

theorem targets {b : ℕ} (hb : 0 < b) :
    target (L b) (b+1) = 2*b-1 ∧ target (R b) (b+1) = 2*b := by
  simp [target, hb.ne', (endpoints hb).1.symm]

def future (s i : ℕ) := (range (2^s+1)).filter (fun j => i ∈ prev j)

theorem mem_future {s i j : ℕ} : j ∈ future s i ↔ j ≤ 2^s ∧ i ∈ prev j := by
  simp [future]

/-- Only the intervals immediately to either side of a vertex in the old
grid can contribute a new neighbor on the next level. -/
private theorem layer {s i j : ℕ} (h : j ∈ future (s+1) i) (hj : 2^s < j) :
    j = 2^s + pos s i ∨ j = 2^s + pos s i + 1 := by
  obtain ⟨hi, hm⟩ := mem_future.mp h
  have := Nat.two_pow_pos s
  have u := unit_interval (s:=s) (b:=j-1) (by omega) (by omega)
  rw [prev, ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
    mem_insert, mem_singleton] at hm
  rcases hm with rfl|rfl <;> omega

private theorem grow (s i : ℕ) : (future (s+1) i).card ≤ (future s i).card + 2 := by
  let a := 2^s + pos s i
  have sub : future (s+1) i ⊆ insert a (insert (a+1) (future s i)) := by
    intro j hj
    rw [mem_insert, mem_insert, mem_future]
    by_cases lo : j ≤ 2^s
    · exact .inr (.inr ⟨lo, (mem_future.mp hj).2⟩)
    exact (layer hj (by omega)).imp_right Or.inl
  have := card_le_card sub
  have := card_insert_le a (insert (a+1) (future s i))
  have := card_insert_le (a+1) (future s i)
  omega

theorem degree {s : ℕ} (hs : 1 ≤ s) (i : ℕ) :
    (prev i).card + (future s i).card ≤ 2*s := by
  induction s, hs using Nat.le_induction with
  | base =>
    have sub : future 1 i ⊆ {1, 2} := by
      intro j hj
      obtain ⟨hj,h⟩ := mem_future.mp hj
      have := earlier h
      simp only [mem_insert, mem_singleton]
      omega
    rcases i with _ | i
    · have := card_le_card sub
      simp [prev] at this ⊢
      exact this
    rcases i with _ | i
    · have sub' : future 1 1 ⊆ {2} := by
        intro j hj
        have := earlier (mem_future.mp hj).2
        have := sub hj
        simp only [mem_insert, mem_singleton] at this ⊢
        omega
      have := card_le_card sub'
      simp [prev] at this ⊢
      omega
    have e : future 1 (i+2) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,h⟩ := mem_future.mp hj
      have := earlier h
      omega
    rw [e, card_empty, add_zero]
    exact prev_le _
  | succ s _ ih =>
    have := grow s i
    omega

/-- Number of restrictions imposed on j before choosing vertex n. -/
def count (n j : ℕ) := ((prev j).filter (· < n)).card

theorem count_le (n j : ℕ) : count n j ≤ 2 :=
  (card_filter_le _ _).trans (prev_le j)

theorem count_step (n j : ℕ) :
    count (n+1) j = if n ∈ prev j then count n j + 1 else count n j := by
  unfold count
  split
  next hn =>
    have e : (prev j).filter (· < n+1) = insert n ((prev j).filter (· < n)) := by
      ext a
      simp only [mem_insert, mem_filter]
      by_cases h : a = n
      · subst a
        simp [hn]
      have : a < n+1 ↔ a < n := by omega
      simp [h, this]
    rw [e, card_insert_of_notMem (by simp)]
  next hn =>
    congr 1
    exact filter_congr fun a ha => by
      have : a ≠ n := by rintro rfl; contradiction
      omega

theorem once {i j : ℕ} (h : i ∈ prev j) : count i j ≤ 1 := by
  have := count_le (i+1) j
  rw [count_step, ite_eq_left h] at this
  omega

/-- Include the unique zero target in the more expensive class. This
lets the same estimate cover the first step as all subsequent steps. -/
def costly (s i : ℕ) := (future s i).filter (fun j => j = 1 ∨ 0 < count i j)

theorem restricted {i j : ℕ} (h : i ∈ prev j) (hr : 0 < count i j) :
    j = 2*i-1 ∨ j = 2*i := by
  obtain ⟨a,ha⟩ := card_pos.mp hr
  obtain ⟨ha,lt⟩ := mem_filter.mp ha
  have ij := earlier h
  rw [prev, ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega),
    mem_insert, mem_singleton] at h ha
  have e := (endpoints (b:=j-1) (by omega)).2.1
  omega

theorem costly_card (s i : ℕ) : (costly s i).card ≤ 2 := by
  have sub : costly s i ⊆ {max 1 (2*i-1), 2*i} := by
    intro j hj
    obtain ⟨h, he⟩ := mem_filter.mp hj
    have h' := (mem_future.mp h).2
    have := earlier h'
    rw [mem_insert, mem_singleton]
    rcases he with he | he
    · omega
    · have := restricted h' he
      omega
  exact (card_le_card sub).trans (card_le_two)

end Jewel.Midpoint
