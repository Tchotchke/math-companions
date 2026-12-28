import Midpoint

namespace Jewel.Midpoint

variable {V : Type} {G H : Rel V} {r : V → ℤ} {f : ℕ → V} {s a : ℕ}

/-- The edges of a copy of J_s on the consecutive indices from a to
a + 2^s. The two halves share precisely the midpoint. -/
def Edges (G : Rel V) (f : ℕ → V) : ℕ → ℕ → Prop
  | 0, _ => True
  | d+1, a => G (f a) (f (a+2^d)) (f (a+2^(d+1))) ∧
      Edges G f d a ∧ Edges G f d (a+2^d)

def IncreasingJ (G : Rel V) (r : V → ℤ) (s : ℕ) (f : ℕ → V) :=
  (∀ i j, i < j → j ≤ 2^s → r (f i) < r (f j)) ∧ Edges G f s 0

private theorem reflect_edges (flip : ∀ x y z, G x y z → H z y x)
    (he : Edges G f s a) {b m : ℕ} (align : a+b+2^s = m) :
    Edges H (fun j => f (m-j)) s b := by
  induction s generalizing a b with
  | zero => trivial
  | succ s ih =>
    rw [Edges] at he ⊢
    rw [pow_succ] at align
    refine ⟨?_, ih he.2.2 (by omega), ih he.2.1 (by omega)⟩
    rw [show m-b = a+2^(s+1) by rw [pow_succ]; omega,
      show m-(b+2^s) = a+2^s by omega, show m-(b+2^(s+1)) = a by rw [pow_succ]; omega]
    exact flip _ _ _ he.1

theorem reflect (flip : ∀ x y z, G x y z → H z y x)
    (c : IncreasingJ G (fun v => -r v) s f) :
    IncreasingJ H r s (fun j => f (2^s-j)) := by
  refine ⟨?_, reflect_edges flip c.2 (by omega)⟩
  intro i j ij hj
  have h := c.1 (2^s-j) (2^s-i) (by omega) (by omega)
  exact neg_lt_neg_iff.mp h

/-- Each position in the grid occurs exactly once in the selection order. -/
theorem reindex (s : ℕ) :
    ∃ u : ℕ → ℕ, (∀ k, k ≤ 2^s → u k ≤ 2^s ∧ pos s (u k) = k) ∧
      ∀ i, i ≤ 2^s → u (pos s i) = i := by
  let u (k : ℕ) := if k = 2^s then 1 else L (2^s + k)
  have hu (k : ℕ) (hk : k ≤ 2^s) : u k ≤ 2^s ∧ pos s (u k) = k := by
    unfold u
    split
    next h => exact ⟨Nat.two_pow_pos _, (pos_outer s).2.trans h.symm⟩
    next h =>
      have q := unit_interval (s:=s) (b:=2^s+k) (by omega) (by rw [pow_succ]; omega)
      exact ⟨q.1,by rw [q.2.2.1]; omega⟩
  have inj : Function.Injective (pos s) := by
    clear hu u
    induction s with
    | zero => exact fun _ _ h => h
    | succ s ih =>
      intro i j e
      rw [pos, pos] at e
      split_ifs at e
      · exact ih (by omega)
      all_goals omega
  exact ⟨u,hu,fun i hi => inj (hu _ (pos_le hi)).2⟩

/-- Turn the heap-indexed edges into the usual consecutive-index
description. At the same time verify the length of every interval. -/
private theorem subdivide
    (edges : ∀ b, 0 < b → b < 2^s →
      G (f (pos s (L b))) (f (pos s (b+1))) (f (pos s (R b))))
    {d l b : ℕ} (sum : l+d = s) (lo : 2^l ≤ b) (hi : b < 2^(l+1)) :
    pos s (R b) = pos s (L b) + 2^d ∧ Edges G f d (pos s (L b)) := by
  induction d generalizing l b with
  | zero =>
    rw [Nat.add_zero] at sum
    subst l
    obtain ⟨_,_,pl,pr⟩ := unit_interval lo hi
    exact ⟨by rw [pl,pr,pow_zero], trivial⟩
  | succ d ih =>
    have hb : 0 < b := (Nat.two_pow_pos l).trans_le lo
    have h : b < 2^s := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have a := ih (l:=l+1) (b:=2*b) (by omega) (by rw [pow_succ]; omega)
      (by rw [pow_succ]; omega)
    have c := ih (l:=l+1) (b:=2*b+1) (by omega) (by rw [pow_succ]; omega)
      (by rw [pow_succ]; omega)
    rw [(left hb).1, (left hb).2] at a
    rw [(right hb).1, (right hb).2] at c
    have last : pos s (R b) = pos s (L b) + 2^(d+1) := by rw [pow_succ]; omega
    refine ⟨last, ?_⟩
    rw [Edges, ← last, ← a.1]
    exact ⟨edges b hb h,a.2,c.2⟩

theorem copy_of_heap
    (edges : ∀ b, 0 < b → b < 2^s →
      G (f (pos s (L b))) (f (pos s (b+1))) (f (pos s (R b)))) :
    Edges G f s 0 := by
  have e := (subdivide edges (d:=s) (l:=0) (b:=1) (by omega) le_rfl (by decide)).2
  rw [root.1, (pos_outer s).1] at e
  exact e

end Jewel.Midpoint
