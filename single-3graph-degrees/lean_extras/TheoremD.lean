import GeneralField
import FieldVertices
import TreePalette
import RadicalTower
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace Jewel
open Finset
noncomputable section

variable {V : Type}

def Free (G : Rel V) {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ f : V → Fin n, Function.Injective f ∧
    ∀ a b c, G a b c → {f a, f b, f c} ∈ E

def Uniform {n : ℕ} (E : Finset (Finset (Fin n))) (d μ : ℝ) : Prop :=
  ∀ U : Finset (Fin n), d * (Nat.choose U.card 3 : ℝ) - μ * (n : ℝ)^3 ≤
    ((E.filter (fun e => e ⊆ U)).card : ℝ)

def piUniform (G : Rel V) : ℝ :=
  sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧ ∀ μ > 0, ∀ N : ℕ, ∃ n ≥ N,
    ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧ Free G E ∧ Uniform E d μ}

/-- The specialized equality of Lamaison's Theorem 1.1. -/
def PaletteTheorem (G : Rel V) : Prop := piUniform G = sSup (spectrum G)

variable {h p : ℕ}

/-- Explicit finite palette, including the leaves. -/
abbrev Nodes (h : ℕ) := ↥(Set.Ico (1 : ℕ) (2^(h+2)))
def finiteTree (h : ℕ) : Rel (Nodes h) := fun i j k => Tree h i.val j.val k.val

theorem finite_coloring [Fact p.Prime] (h : ℕ) : Good (F_gen h p) (finiteTree h) := by
  have ht : 1 < 2^(h+2) := one_lt_pow₀ (by decide) (by omega)
  let f (i : ℕ) : Nodes h := if e : 1 ≤ i ∧ i < 2^(h+2) then ⟨i,e⟩ else ⟨1,le_rfl,ht⟩
  have id (i : ℕ) (l : 1 ≤ i) (u : i < 2^(h+2)) : (f i).val = i := by
    simp [f,l,u]
  apply transfer (F_gen_tree h) f
  rintro _ b _ ⟨lo,hi,rfl,rfl⟩
  have ub : 2*b+1 < 2^(h+2) := by rw [pow_succ _ (h+1)]; omega
  unfold finiteTree
  rw [id (2*b) (by omega) (by omega), id b lo (by omega), id _ (by omega) ub]
  exact ⟨lo,hi,rfl,rfl⟩

theorem F_gen_no [Fact p.Prime] (hh : 1 ≤ h) (hp : 8*(2^(h+1)+1) < p) :
    ¬ Good (F_gen h p) (S h) :=
  fun g => field_no hh hp ((F_gen_good_iff _ _).mp g)

theorem F_gen_no_fin [Fact p.Prime] (hh : 1 ≤ h) (hp : 8*(2^(h+1)+1) < p) :
    ¬ Good (F_gen h p) (finS h) :=
  fun g => F_gen_no hh hp (transfer g Fin.val (fun _ _ _ e => e))

theorem field_palette [Fact p.Prime] (hh : 1 ≤ h) (hp : 8*(2^(h+1)+1) < p) :
    sSup (spectrum (F_gen h p)) = a h :=
  tree_palette (F_gen_tree h) (F_gen_no hh hp)

theorem field_density [Fact p.Prime] (hh : 1 ≤ h) (hp : 8*(2^(h+1)+1) < p)
    (lamaison : PaletteTheorem (F_gen h p)) :
    piUniform (F_gen h p) = a h ∧
    (minpoly ℚ (piUniform (F_gen h p))).natDegree = 2^h := by
  have eq := Eq.trans lamaison (field_palette hh hp)
  exact ⟨eq,by rw [eq,a_degree]⟩

/-- The prime and the graph are chosen before invoking Lamaison. -/
theorem theorem_D_general (h : ℕ) (hh : 1 ≤ h) :
    let k := 2^(h+1)+1
    ∃ p : ℕ, p.Prime ∧ 8*k < p ∧ p < 16*k ∧
      (∀ q : ℕ, q.Prime → 8*k < q → p ≤ q) ∧
      p^8 < (16*k)^8 ∧ p^8 ≤ 48^8 * (2^h)^8 ∧
      Simple (F_gen h p) ∧ Good (F_gen h p) (finiteTree h) ∧
      ¬ Good (F_gen h p) (finS h) ∧
      (PaletteTheorem (F_gen h p) →
        piUniform (F_gen h p) = a h ∧
        (minpoly ℚ (piUniform (F_gen h p))).natDegree = 2^h) := by
  obtain ⟨p,pr,lo,hi,least,sz,poly⟩ := field_prime h
  have : Fact p.Prime := ⟨pr⟩
  exact ⟨p,pr,lo,hi,least,sz,poly,F_gen_simple _ _,finite_coloring h,
    F_gen_no_fin hh lo,field_density hh lo⟩

end
end Jewel
