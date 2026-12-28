import TuranK5.Join

namespace TuranK5

variable {n : Nat}

theorem choose3_bound (n : Nat) : 6 * choose3 n ≤ n^3 := by
  apply Nat.le_trans (Nat.mul_div_le _ _)
  rw [Nat.pow_succ, Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)

private theorem complete {α : Type} (l : List α) :
    6 * triples (fun _ _ _ => 1) l + 3 * l.length^2 = l.length^3 + 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [triples,List.length_cons]
    have hp := pairs_const 1 l
    grind

theorem complete_count {α : Type} (l : List α) :
    triples (fun _ _ _ => 1) l = choose3 l.length := by
  have h := complete l
  unfold choose3
  symm
  apply Nat.div_eq_of_eq_mul_left (by decide)
  cases he : l.length with
  | zero => rw [he] at h; simp at h ⊢; omega
  | succ a =>
    cases a with
    | zero => rw [he] at h; simp at h ⊢; omega
    | succ a =>
      rw [he] at h
      rw [show a.succ.succ - 1 = a+1 by omega, show a.succ.succ - 2 = a by omega]
      grind

private theorem triples_bound {α : Type} (f : α → α → α → Bool) (l : List α) :
    triples (fun i j k => (f i j k).toNat) l ≤ triples (fun _ _ _ => 1) l := by
  have hs (g : α → Bool) (t : List α) :
      singles (fun i => (g i).toNat) t ≤ singles (fun _ => 1) t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      simp only [singles]
      exact Nat.add_le_add (by cases g x <;> decide) ih
  have hp (g : α → α → Bool) (t : List α) :
      pairs (fun i j => (g i j).toNat) t ≤ pairs (fun _ _ => 1) t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih => exact Nat.add_le_add (hs (g x) t) ih
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (hp (f x) l) ih

theorem edgeCount_le (H : Graph n) : edgeCount H ≤ choose3 n := by
  simpa only [edgeCount, complete_count, List.length_finRange] using triples_bound H.table (List.finRange n)

/-- A bounded maximum with value zero on the empty set. -/
noncomputable def lastTrue (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | t+1 => by classical exact if p (t+1) then t+1 else lastTrue p t

noncomputable def ex (n k : Nat) : Nat :=
  lastTrue (fun t => ∃ H : Graph n, IsKkFree k H ∧ edgeCount H = t) (choose3 n)

private theorem lastTrue_spec (p : Nat → Prop) (t : Nat) :
    (lastTrue p t = 0 ∨ p (lastTrue p t)) ∧
    ∀ x, x ≤ t → p x → x ≤ lastTrue p t := by
  induction t with
  | zero => simp [lastTrue]
  | succ t ih =>
    rw [lastTrue]
    split
    · exact ⟨.inr ‹_›, fun _ h _ => h⟩
    · refine ⟨ih.1, fun x hx hp => ih.2 x ?_ hp⟩
      have : x ≠ t+1 := by rintro rfl; contradiction
      omega

theorem le_ex {k : Nat} {H : Graph n} (h : IsKkFree k H) : edgeCount H ≤ ex n k :=
  (lastTrue_spec (fun t => ∃ G : Graph n, IsKkFree k G ∧ edgeCount G = t)
    (choose3 n)).2 _ (edgeCount_le H) ⟨H,h,rfl⟩

theorem empty_free (n k : Nat) (hk : 3 ≤ k) :
    IsKkFree k (⟨fun _ _ _ => false⟩ : Graph n) := by
  intro v _ clique
  exact Bool.false_ne_true (clique ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by exact Nat.zero_lt_succ 0) (by exact Nat.lt_succ_self 1))

theorem ex_attained (n k : Nat) (hk : 3 ≤ k) :
    ∃ H : Graph n, IsKkFree k H ∧ edgeCount H = ex n k := by
  rcases (lastTrue_spec (fun t => ∃ G : Graph n, IsKkFree k G ∧ edgeCount G = t)
    (choose3 n)).1 with h|h
  · exact ⟨_, empty_free n k hk, (triples_zero _).trans h.symm⟩
  · exact h


theorem choose3_identity (n : Nat) :
    6 * choose3 n + 3*n^2 = n^3 + 2*n := by
  simpa only [complete_count,List.length_finRange] using complete (List.finRange n)

end TuranK5
