import Density
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card

namespace Gate
open Finset
noncomputable section

/-- The forbidden graph has labels 1 through 17 and the list 'graph' of unordered triples. -/
def Free {n : Nat} (E : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ f : Nat → Fin n, Set.InjOn f (Set.Icc 1 17) ∧
    ∀ e ∈ graph, {f e.1, f e.2.1, f e.2.2} ∈ E

def Uniform {n : Nat} (E : Finset (Finset (Fin n))) (d μ : ℝ) : Prop :=
  ∀ U : Finset (Fin n), d * (Nat.choose U.card 3 : ℝ) - μ * (n : ℝ)^3 ≤
    ((E.filter (fun e => e ⊆ U)).card : ℝ)

def piUniform : ℝ :=
  sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧ ∀ μ > 0, ∀ N : Nat, ∃ n ≥ N,
    ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧ Free E ∧ Uniform E d μ}

/-- Lamaison, Thm 1.1, specialized to this graph. The bridge is a hypothesis. -/
def PaletteTheorem : Prop := piUniform = sSup spectrum
theorem value (bridge : PaletteTheorem) : piUniform = (35 + 13 * √13) / 486 :=
  Eq.trans bridge palette_value
theorem irrational (bridge : PaletteTheorem) : Irrational piUniform := by
  rw [value bridge]
  exact irr
end
end Gate
