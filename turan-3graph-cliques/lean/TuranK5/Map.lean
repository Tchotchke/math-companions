import TuranK5.Defs

namespace TuranK5

section Counting

variable {α β : Type}

theorem singles_map (f : β → Nat) (e : α → β) (xs : List α) :
    singles f (xs.map e) = singles (fun x => f (e x)) xs := by
  induction xs <;> simp_all [singles]

theorem pairs_map (f : β → β → Nat) (e : α → β) (xs : List α) :
    pairs f (xs.map e) = pairs (fun x y => f (e x) (e y)) xs := by
  induction xs <;> simp_all [pairs, singles_map]

theorem triples_map (f : β → β → β → Nat) (e : α → β) (xs : List α) :
    triples f (xs.map e) = triples (fun x y z => f (e x) (e y) (e z)) xs := by
  induction xs <;> simp_all [triples, pairs_map]

end Counting

end TuranK5
