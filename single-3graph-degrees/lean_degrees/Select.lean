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

theorem keep {B : Finset (Vec p d)} {c l : ℕ} {x : Vec p d}
    (h : viable B c x) (bc : l ≤ B.card) : l / (2*p) ≤ (nb B x c).card :=
  Nat.div_le_of_le_mul (bc.trans h)

theorem pick {l m : ℕ} (hd : 0 < d)
    (large : 4*(4*p^2*p^d) < l*m)
    {A B C D E : Finset (Vec p d)}
    (a : l ≤ A.card) (b : m ≤ B.card) (c : m ≤ C.card) (d' : m ≤ D.card)
    (e : m ≤ E.card) (i j k u : ℕ) :
    ∃ x ∈ A, viable B i x ∧ viable C j x ∧ viable D k x ∧ viable E u x := by
  classical
  let bad (F : Finset (Vec p d)) (v : ℕ) := univ.filter fun x => 2*p*(nb F x v).card < F.card
  have low (F : Finset (Vec p d)) (v : ℕ) (f : m ≤ F.card) : (bad F v).card*m ≤ 4*p^2*p^d :=
    (Nat.mul_le_mul_left _ f).trans (mixing hd F v)
  by_contra! neg
  have sub : A ⊆ bad B i ∪ bad C j ∪ bad D k ∪ bad E u := by
    intro x hx
    have hn := neg x hx
    simp only [mem_union,bad,mem_filter,mem_univ,true_and]
    unfold viable at hn
    omega
  have h1 := card_union_le (bad B i) (bad C j)
  have h2 := card_union_le (bad B i ∪ bad C j) (bad D k)
  have h3 := card_union_le (bad B i ∪ bad C j ∪ bad D k) (bad E u)
  have h4 := a.trans (card_le_card sub)
  have le : l ≤ (bad B i).card + (bad C j).card + (bad D k).card + (bad E u).card := by omega
  have eq := Nat.mul_le_mul_right m le
  simp only [add_mul] at eq
  have l1 := low _ i b
  have l2 := low _ j c
  have l3 := low _ k d'
  have l4 := low _ u e
  omega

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
