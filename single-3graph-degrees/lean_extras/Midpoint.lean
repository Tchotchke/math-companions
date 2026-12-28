import Embed

/-!
Vertices are numbered in selection order. Vertices 0 and 1 are the two
outer endpoints. Vertex b + 1 bisects interval b, whose children have
labels 2*b and 2*b+1. The function pos converts selection numbers into
indices in the ordered list of chunks.
-/

namespace Jewel.Midpoint

def ends (b : ℕ) : ℕ × ℕ :=
  if b ≤ 1 then (0, 1)
  else
    let e := ends (b / 2)
    if b % 2 = 0 then (e.1, b / 2 + 1) else (b / 2 + 1, e.2)
termination_by b
decreasing_by omega

def L (b : ℕ) := (ends b).1
def R (b : ℕ) := (ends b).2

theorem root : L 1 = 0 ∧ R 1 = 1 := by
  unfold L R
  rw [ends]
  decide

theorem left {b : ℕ} (hb : 0 < b) : L (2*b) = L b ∧ R (2*b) = b+1 := by
  unfold L R
  rw [ends]
  simp only [ite_eq_right (show ¬ 2*b ≤ 1 by omega), ite_eq_left (show 2*b % 2 = 0 by omega),
    show 2*b / 2 = b by omega, and_self]

theorem right {b : ℕ} (hb : 0 < b) : L (2*b+1) = b+1 ∧ R (2*b+1) = R b := by
  unfold L R
  rw [ends]
  simp only [ite_eq_right (show ¬ 2*b+1 ≤ 1 by omega), ite_eq_right (show ¬ (2*b+1) % 2 = 0 by omega),
    show (2*b+1) / 2 = b by omega, and_self]

/-- The later endpoint of interval b is the midpoint of its parent,
with vertex 1 playing that role at the root. -/
theorem endpoints {b : ℕ} (hb : 0 < b) :
    L b ≠ R b ∧ max (L b) (R b) = b/2+1 ∧ L b ≤ b ∧ R b ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h1 : b = 1
    · subst b
      rw [root.1, root.2]
      decide
    obtain ⟨_,_,hl,hr⟩ := ih (b/2) (by omega) (by omega)
    rcases show b = 2*(b/2) ∨ b = 2*(b/2)+1 by omega with he | he
    · have e := left (b:=b/2) (by omega)
      rw [← he] at e
      omega
    · have e := right (b:=b/2) (by omega)
      rw [← he] at e
      omega

def pos : ℕ → ℕ → ℕ
  | 0, i => i
  | s+1, i => if i ≤ 2^s then 2 * pos s i else 2 * (i-1-2^s) + 1

theorem pos_outer (s : ℕ) : pos s 0 = 0 ∧ pos s 1 = 2^s := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have h := Nat.two_pow_pos s
    rw [pos, pos, ite_eq_left (Nat.zero_le _), ite_eq_left (show 1 ≤ 2^s by omega),
      ih.1, ih.2, pow_succ]
    omega

theorem pos_le {s i : ℕ} (hi : i ≤ 2^s) : pos s i ≤ 2^s := by
  induction s with
  | zero => exact hi
  | succ s ih =>
    rw [pow_succ] at hi ⊢
    rw [pos]
    split
    · have := ih (by assumption)
      omega
    · omega

/-- At the last level the intervals are exactly the consecutive unit pairs. -/
theorem unit_interval {s b : ℕ} (lo : 2^s ≤ b) (hi : b < 2^(s+1)) :
    L b ≤ 2^s ∧ R b ≤ 2^s ∧ pos s (L b) = b - 2^s ∧ pos s (R b) = b - 2^s + 1 := by
  induction s generalizing b with
  | zero =>
    have : b = 1 := by omega
    subst b
    rw [root.1, root.2]
    decide
  | succ s ih =>
    rw [pow_succ] at lo ⊢
    rw [pow_succ, pow_succ] at hi
    have h := Nat.two_pow_pos s
    obtain ⟨l,r,pl,pr⟩ := ih (b:=b/2) (by omega) (by omega)
    have m : ¬ b/2+1 ≤ 2^s := by omega
    rcases show b = 2*(b/2) ∨ b = 2*(b/2)+1 by omega with he | he
    · have e := left (b:=b/2) (by omega)
      rw [← he] at e
      rw [e.1, e.2, pos, pos, ite_eq_left l, ite_eq_right m, pl]
      omega
    · have e := right (b:=b/2) (by omega)
      rw [← he] at e
      rw [e.1, e.2, pos, pos, ite_eq_right m, ite_eq_left r, pr]
      omega

theorem between {s b : ℕ} (hb : 0 < b) (hi : b < 2^s) :
    pos s (L b) < pos s (b+1) ∧ pos s (b+1) < pos s (R b) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : b < 2^s
    · obtain ⟨_,_,l,r⟩ := endpoints hb
      have step := ih h
      rw [pos, pos, pos, ite_eq_left (l.trans h.le), ite_eq_left (show b+1 ≤ 2^s from h), ite_eq_left (r.trans h.le)]
      omega
    · obtain ⟨l,r,pl,pr⟩ := unit_interval (le_of_not_gt h) hi
      rw [pos, pos, pos, ite_eq_left l, ite_eq_right (show ¬ b+1 ≤ 2^s by omega),
        ite_eq_left r, pl, pr]
      omega

end Jewel.Midpoint
