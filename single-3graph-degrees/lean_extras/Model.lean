import Mathlib.Data.Int.Basic

namespace Jewel
abbrev Rel (C : Type) := C → C → C → Prop

def Good {V C : Type} (F : Rel V) (T : Rel C) : Prop :=
  ∃ (r : V → ℤ) (p : V → V → C), Function.Injective r ∧
  (∀ x y, p x y = p y x) ∧ ∀ x y z, F x y z → r x < r y → r y < r z →
    T (p x y) (p x z) (p y z)

def S (h : ℕ) : Rel ℕ := fun a b c => a ≤ h ∧ b ≤ h ∧ c ≤ h ∧ min a c < b

def Tree (h : ℕ) : Rel ℕ :=
  fun a b c => 0 < b ∧ b < 2^(h+1) ∧ a = 2*b ∧ c = 2*b+1

theorem transfer {V C D : Type} {F : Rel V} {T : Rel C} {U : Rel D}
    (g : Good F T) (f : C → D) (hom : ∀ a b c, T a b c → U (f a) (f b) (f c)) :
    Good F U := by
  obtain ⟨r,p,i,s,h⟩ := g
  exact ⟨r,fun a b => f (p a b),i,fun a b => congrArg f (s a b),
    fun a b c he x y => hom _ _ _ (h a b c he x y)⟩
end Jewel
