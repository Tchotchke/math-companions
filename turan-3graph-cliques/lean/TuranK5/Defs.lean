import Std

namespace TuranK5

/-- A table on vertices. Only the entries a < b < c are used. -/
structure Graph (n : Nat) where
  table : Fin n → Fin n → Fin n → Bool

variable {n : Nat}

def Graph.edge (H : Graph n) (a b c : Fin n) (_ : a < b) (_ : b < c) : Bool :=
  H.table a b c

/-- Sum over positions in the given order, including repeated values. -/
def singles {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + singles f l

def pairs {α : Type} (f : α → α → Nat) : List α → Nat
  | [] => 0
  | a :: l => singles (f a) l + pairs f l

def triples {α : Type} (f : α → α → α → Nat) : List α → Nat
  | [] => 0
  | a :: l => pairs (f a) l + triples f l

def edgeCount (H : Graph n) : Nat :=
  triples (fun a b c => (H.table a b c).toNat) (List.finRange n)

def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def IsKkFree (k : Nat) (H : Graph n) : Prop :=
  ∀ v : Fin k → Fin n, (∀ i j, i < j → v i < v j) →
    ¬ ∀ i j l, i < j → j < l → H.table (v i) (v j) (v l) = true


def AllTen {α : Type} (f : α → α → α → Bool) (a b c d e : α) : Prop :=
  f a b c ∧ f a b d ∧ f a b e ∧ f a c d ∧ f a c e ∧ f a d e ∧
  f b c d ∧ f b c e ∧ f b d e ∧ f c d e

def IsK5Free {n : Nat} (H : Graph n) : Prop :=
  ∀ a b c d e, a < b → b < c → c < d → d < e → ¬ AllTen H.table a b c d e

theorem isK5Free_iff {n : Nat} (H : Graph n) : IsK5Free H ↔ IsKkFree 5 H := by
  constructor
  · intro h v hv clique
    apply h (v 0) (v 1) (v 2) (v 3) (v 4)
      (hv _ _ (by decide)) (hv _ _ (by decide)) (hv _ _ (by decide)) (hv _ _ (by decide))
    unfold AllTen
    repeat' first | constructor | exact clique _ _ _ (by decide) (by decide)
  · intro h a b c d e hab hbc hcd hde hall
    let v : Fin 5 → Fin n := fun i => [a,b,c,d,e][i.val]'(by simp)
    have v0 : v 0 = a := rfl
    have v1 : v 1 = b := rfl
    have v2 : v 2 = c := rfl
    have v3 : v 3 = d := rfl
    have v4 : v 4 = e := rfl
    apply h v
    · intro i j hij
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
        simp only [v0,v1,v2,v3,v4] <;> omega
    · intro i j l hij hjl
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      have hl : l = 2 ∨ l = 3 ∨ l = 4 := by omega
      unfold AllTen at hall
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
        rcases hl with rfl|rfl|rfl <;> simp only [v0,v1,v2,v3,v4] <;> first | omega | grind

end TuranK5
