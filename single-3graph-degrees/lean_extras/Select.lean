import Mixing
import Model
import Mathlib.Data.Fintype.EquivFin

namespace Jewel
open Finset
variable {p d : ℕ} [Fact p.Prime]

def nb (B : Finset (Vec p d)) (x : Vec p d) (c : ℕ) :=
  B.filter fun y => dot x y = (c : ZMod p)

def viable (B : Finset (Vec p d)) (c : ℕ) (x : Vec p d) :=
  B.card ≤ 2*p*(nb B x c).card

theorem unpack {B : Finset (Vec p d)} {x y : Vec p d} {c : ℕ}
    (h : y ∈ nb B x c) : y ∈ B ∧ dot x y = (c : ZMod p) := mem_filter.mp h

omit [Fact p.Prime] in
theorem dot_symm (x y : Vec p d) : dot x y = dot y x := by
  simp only [dot, mul_comm]

def dye (x y : Vec p d) := (dot x y).val + 1
theorem dyed {x y : Vec p d} {c : ℕ} (h : dot x y = (c : ZMod p)) (hc : c < p) :
    dye x y = c+1 := by rw [dye,h,ZMod.val_natCast,Nat.mod_eq_of_lt hc]

def rising (s : Vec p d → ℤ) (h : ℕ) (x y z : Vec p d) :=
  s x < s y ∧ s y < s z ∧ Tree h (dye x y) (dye x z) (dye y z)

def graph (s : Vec p d → ℤ) (h : ℕ) : Rel (Vec p d) := fun x y z =>
  rising s h x y z ∨ rising s h x z y ∨ rising s h y x z ∨
  rising s h y z x ∨ rising s h z x y ∨ rising s h z y x

omit [Fact p.Prime] in
theorem upper {s : Vec p d → ℤ} (si : Function.Injective s) (h : ℕ) :
    Good (graph s h) (Tree h) := by
  refine ⟨s,dye,si,fun a b => by rw [dye,dye,dot_symm],?_⟩
  intro a b c e l m
  rcases e with f|f|f|f|f|f
  · exact f.2.2
  all_goals obtain ⟨_,_,_⟩ := f; omega
end Jewel
