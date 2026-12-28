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

end Jewel
