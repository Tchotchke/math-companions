import Std
namespace Gate
abbrev Triple := Nat × Nat × Nat
def perms (e : Triple) : List Triple :=
  let (i,j,k) := e
  [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]

def Edge (F : List Triple) (i j k : Nat) := (i,j,k) ∈ F.flatMap perms
instance (F : List Triple) (i j k : Nat) : Decidable (Edge F i j k) := by unfold Edge; infer_instance
abbrev Rel (C : Type) := C → C → C → Prop
def pair {C : Type} (p : Nat → Nat → C) (i j : Nat) := p (min i j) (max i j)
def Good {C : Type} (F : List Triple) (T : Rel C) :=
  ∃ (r : Nat → Int) (p : Nat → Nat → C), (∀ i j, r i = r j → i = j) ∧
    ∀ i j k, Edge F i j k → r i < r j → r j < r k →
      T (pair p i j) (pair p i k) (pair p j k)

def P : Rel (Fin 3) := fun a b c => a < b ∧ c = 0
structure Avoids (F : List Triple) (r : Nat → Int) : Prop where
  inj : ∀ i j, r i = r j → i = j
  short : ∀ a i b j, Edge F a i j → Edge F i b j →
    r a < r i → r i < r b → r b < r j → False
  long : ∀ i j k t u, Edge F i j k → Edge F i k t → Edge F i t u →
    r i < r j → r j < r k → r k < r t → r t < r u → False

theorem avoid {F : List Triple} (g : Good F P) : ∃ r, Avoids F r := by
  obtain ⟨r,p,inj,h⟩ := g
  refine ⟨r,inj,?_,?_⟩
  · intro a i b j e f ha hb hc
    have l := (h a i j e ha (by omega)).2
    have m := (h i b j f hb hc).1
    omega
  · intro i j k t u e f g a b c d
    have x := (h i j k e a b).1
    have y := (h i k t f (by omega) c).1
    have z := (h i t u g (by omega) d).1
    omega

theorem flipLt {F : List Triple} {r : Nat → Int} (h : Avoids F r) (i j : Nat)
    (hne : i ≠ j) (neg : r j < r i → False) : r i < r j := by
  have ne : r i ≠ r j := fun he => hne (h.inj i j he)
  have hn : ¬ r j < r i := neg
  omega

theorem cycle3 {r : Nat → Int} (a b c : Nat) (x : r a < r b)
    (y : r b < r c) (z : r c < r a) : False := by omega
end Gate
