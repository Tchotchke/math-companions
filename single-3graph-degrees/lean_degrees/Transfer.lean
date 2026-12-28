import Trees
import Density
import Quartic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card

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

theorem palette1 : sSup (spectrum F1) = 2 * √3 / 9 :=
  one (upper injIndex 1) no1

theorem palette2 : sSup (spectrum F2) = 2 / √(27*(1-2*√3/9)) :=
  two (upper injIndex 2) no2

theorem value1 (bridge : PaletteTheorem F1) : piUniform F1 = 2 * √3 / 9 :=
  Eq.trans bridge palette1

theorem irr1 (bridge : PaletteTheorem F1) : Irrational (piUniform F1) := by
  rw [show piUniform F1 = _ from bridge]
  exact irrational_one (upper injIndex 1) no1

theorem value2 (bridge : PaletteTheorem F2) : piUniform F2 = 2 / √(27*(1-2*√3/9)) :=
  Eq.trans bridge palette2

theorem degree2 (bridge : PaletteTheorem F2) :
    (minpoly ℚ (piUniform F2)).natDegree = 4 := by
  rw [value2 bridge]
  exact quartic_degree

theorem equation2 (bridge : PaletteTheorem F2) : Polynomial.aeval (piUniform F2)
    (621*Polynomial.X^4-216*Polynomial.X^2+16 : Polynomial ℚ) = 0 := by
  rw [value2 bridge]
  exact quartic

end
end Jewel
