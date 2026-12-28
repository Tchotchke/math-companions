import Chunks
import Select
import Mathlib.Data.Nat.Digits.Defs

namespace Jewel
open Finset
variable {p d : ℕ} [Fact p.Prime]

def index (x : Vec p d) : ℤ :=
  (Nat.ofDigits p (List.ofFn (fun i => (x i).val)) : ℕ)

theorem injIndex : Function.Injective (index (p:=p) (d:=d)) := by
  intro x y e
  have bound (v : Vec p d) : ∀ l ∈ List.ofFn (fun i => (v i).val), l < p := by
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact ZMod.val_lt _
  have h := Nat.ofDigits_inj_of_len_eq (Fact.out (p:=p.Prime)).one_lt
    (by simp) (bound x) (bound y) (Int.ofNat_inj.mp e)
  funext i
  exact ZMod.val_injective p (congrFun (List.ofFn_injective h) i)

def F (h p d : ℕ) [Fact p.Prime] : Rel (Vec p d) := graph index h

def Test (h : ℕ) (r : Vec p d → ℤ) (q : Vec p d → Vec p d → ℕ) :=
  ∀ x y z, rising index h x y z → r x < r y → r y < r z → S h (q x y) (q x z) (q y z)

theorem orient {h k t : ℕ} (ht : 0 < t) (sz : k*k*(5*t) < p^d)
    (g : Good (F h p d) (S h)) :
    ∃ r q B, Test h r q ∧ Blocks (index (p:=p) (d:=d)) r k t B := by
  obtain ⟨r,q,ri,sym,ok⟩ := g
  rcases chunks index r injIndex ri ht (k:=k) (by rw [cardVec]; exact sz) with ⟨B,H⟩|⟨B,H⟩
  · exact ⟨r,q,B,fun x y z a => ok x y z (Or.inl a),H⟩
  refine ⟨fun x => -r x,q,B,?_,H⟩
  intro x y z a b c
  dsimp only at b c
  have f := ok z y x (.inr (.inr (.inr (.inr (.inr a))))) (by omega) (by omega)
  rw [sym z y, sym z x, sym y x] at f
  exact ⟨f.2.2.1,f.2.1,f.1,by rw [min_comm]; exact f.2.2.2⟩

theorem pickOne {l m : ℕ} (hd : 0 < d)
    (large : 4*p^2*p^d < l*m)
    {A B : Finset (Vec p d)}
    (a : l ≤ A.card) (b : m ≤ B.card) (i : ℕ) :
    ∃ x ∈ A, viable B i x := by
  classical
  by_contra! neg
  have sub : A ⊆ univ.filter (fun x => 2*p*(nb B x i).card < B.card) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (neg x hx)⟩
  exact not_lt.mpr ((Nat.mul_le_mul (a.trans (card_le_card sub)) b).trans
    (mixing hd B i)) large
end Jewel
