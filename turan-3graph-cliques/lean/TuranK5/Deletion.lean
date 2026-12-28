import TuranK5.Family

namespace TuranK5

variable {α : Type}

/-- Sum over the ways to remove one position, retaining the order. -/
private def deletions (f : List α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f xs + deletions (fun ys => f (x :: ys)) xs

private theorem del_add (f g : List α → Nat) (l : List α) :
    deletions (fun xs => f xs + g xs) l = deletions f l + deletions g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    simp only [deletions]
    rw [ih (fun t => f (x::t)) (fun t => g (x::t))]
    omega

private theorem del_const (c : Nat) (l : List α) :
    deletions (fun _ => c) l = l.length * c := by
  induction l <;> simp_all [deletions,Nat.succ_mul,Nat.add_comm]

private theorem del_singles (f : α → Nat) (l : List α) :
    deletions (singles f) l + singles f l = l.length * singles f l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [deletions,singles,List.length_cons]
    rw [del_add (fun _ => f x) (singles f),del_const]
    grind

private theorem del_pairs (f : α → α → Nat) (l : List α) :
    deletions (pairs f) l + 2*pairs f l = l.length * pairs f l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [deletions,pairs,List.length_cons]
    rw [del_add (singles (f x)) (pairs f)]
    have h := del_singles (f x) l
    grind

private theorem del_triples (f : α → α → α → Nat) (l : List α) :
    deletions (triples f) l = (l.length-3) * triples f l := by
  suffices deletions (triples f) l + 3*triples f l = l.length * triples f l by
    rw [Nat.sub_mul]; omega
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [deletions,triples,List.length_cons]
    rw [del_add (pairs (f x)) (triples f)]
    have h := del_pairs (f x) l
    grind

private theorem del_le (p q : Nat) (f g : List α → Nat) (l : List α)
    (h : ∀ s, s.Sublist l → s.length + 1 = l.length → q * g s ≤ p * f s) :
    q * deletions g l ≤ p * deletions f l := by
  induction l generalizing f g with
  | nil => simp [deletions]
  | cons x l ih =>
    rw [deletions,deletions,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h l ((List.Sublist.refl _).cons x) rfl)
      (ih (fun s => f (x::s)) (fun s => g (x::s))
        (fun s hs hl => h _ (hs.cons_cons x) (congrArg Nat.succ hl)))

private theorem select (p q n : Nat) (f g : α → α → α → Nat) (hn : 3 ≤ n)
    (l : List α) (hl : n ≤ l.length) (h : p * triples f l < q * triples g l) :
    ∃ s, s.Sublist l ∧ s.length = n ∧ p * triples f s < q * triples g s := by
  by_cases eq : l.length = n
  · exact ⟨_,List.Sublist.refl _,eq,h⟩
  have step : ∃ s, s.Sublist l ∧ s.length+1 = l.length ∧
      p * triples f s < q * triples g s := by
    apply Classical.byContradiction
    intro neg
    have le := del_le p q (triples f) (triples g) l
      (fun s sub len => Nat.le_of_not_lt (fun lt => neg ⟨s,sub,len,lt⟩))
    rw [del_triples,del_triples,Nat.mul_left_comm q,Nat.mul_left_comm p] at le
    exact Nat.not_lt.mpr le (Nat.mul_lt_mul_of_pos_left h (by omega))
  obtain ⟨s,sub,len,hs⟩ := step
  obtain ⟨t,sub',len',ht⟩ := select p q n f g hn s (by omega) hs
  exact ⟨t,sub'.trans sub,len',ht⟩
termination_by l.length

/-- Strict edge-density lower bounds pass to every smaller order at least 3. -/
theorem Beats.descend {m n k p q : Nat} (h : Beats k m p q) (hn : 3 ≤ n)
    (hle : n ≤ m) : Beats k n p q := by
  obtain ⟨H,hH,d⟩ := h
  let f := fun x y z => (H.table x y z).toNat
  obtain ⟨s,hs,len,ds⟩ := select p q n (fun _ _ _ => 1) f hn (List.finRange m)
    (by simpa) (by rw [complete_count,List.length_finRange]; exact d)
  let v : Fin n → Fin m := fun i => s[i.val]'(by rw [len]; exact i.isLt)
  have vs : (List.finRange n).map v = s := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [List.getElem_map,List.getElem_finRange]
    rfl
  have sorted : (List.finRange m).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [List.getElem_finRange,List.getElem_finRange]
    exact hij
  have mono {i j : Fin n} (hij : i < j) : v i < v j :=
    List.pairwise_iff_getElem.mp (sorted.sublist hs) i.val j.val _ _ hij
  refine ⟨⟨fun x y z => H.table (v x) (v y) (v z)⟩, ?_, ?_⟩
  · intro u hu
    exact hH (fun i => v (u i)) (fun i j lt => mono (hu i j lt))
  · rw [complete_count,len,← vs,triples_map] at ds
    exact ds

end TuranK5
