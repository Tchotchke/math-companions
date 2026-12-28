import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Slots
set_option maxHeartbeats 1600000

/-- Each terminal stores its occupancy. -/
inductive Tree
  | leaf (n : ℕ)
  | fork (l r : Tree)

def flag (n : ℕ) := min 1 n

namespace Tree

def size : Tree → ℕ
  | .leaf n => n
  | .fork l r => l.size + r.size

def branches : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => l.branches + r.branches + min (flag l.size) (flag r.size)

def repeats : Tree → ℕ
  | .leaf n => n - 1
  | .fork l r => l.repeats + r.repeats

theorem account (t : Tree) : t.size = flag t.size + t.branches + t.repeats := by
  induction t with
  | leaf n => simp only [size, branches, repeats, flag]; omega
  | fork l r hl hr =>
    simp only [size, branches, repeats, flag] at *
    omega
end Tree

/-- The index type enumerates roots. Sums of the active and terminal charges
    are assumed to have been partitioned by slot and by target. -/
theorem capacity {ι σ : Type} [Fintype ι] [Fintype σ] (t : ι → Tree)
    (load : σ → ℕ) (q budget extra : ℕ)
    (book : ∑ i, ((t i).branches + (t i).repeats) = (∑ j, load j) + extra)
    (seed : (∑ i, flag (t i).size) + extra ≤ budget)
    (cap : ∀ j, load j ≤ q) :
    ∑ i, (t i).size ≤ budget + Fintype.card σ * q := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cap j)
  simp at h
  have e : ∑ i, (t i).size =
      (∑ i, flag (t i).size) + ∑ i, ((t i).branches + (t i).repeats) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_assoc]; exact (t i).account
  omega

/-- A repeated terminal needs one pair slot and pays at most two further
    units from losses on its target. -/
theorem terminal (n loss : ℕ) (small : n ≤ 4)
    (triple : 3 ≤ n → 1 ≤ loss) (quartet : 4 ≤ n → 2 ≤ loss) :
    n - 1 ≤ flag (n - 1) + loss := by unfold flag; omega

/-- The split inequality bounds the saving from a weighted binary fork. -/
theorem split (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    14 * (x*y)^2 + x^4 + y^4 ≤ (x+y)^4 := by
  nlinarith [mul_nonneg (mul_nonneg hx hy) (sq_nonneg (x-y))]

def phi (t : ℚ) := (4+t)^3*(9/112+3/(64*t))

theorem four : phi (70865378927827/100000000000000) <
    1529462511494704514995/100000000000000000000 ∧
    1529462511494704514995/100000000000000000000 <
    (432746653540414065961:ℚ)/28294034687878806000 := by norm_num [phi]

def integral (m u : ℚ) : ℚ :=
  let q := 13*m
  3/4*((1+q)^3*u^5/5 + (1-u^5)/5 + 2*q*u^2*(1-u^3)/3 + q^2*u^4*(1-u))

def fiveCost (m u t : ℚ) :=
  120*(1+6*m+2*t)^4*(m*99*u^5+integral m u/(6*t^2))/(1+13*m*u)^5

theorem five : fiveCost (692/1000) (237/1000) (115/100) < 164601/1000 ∧
    (164601:ℚ)/1000 < 5^4*(5/16) := by norm_num [fiveCost, integral]

def sixCost (t : ℚ) : ℚ :=
  let cross := (6^3/t^2-3*12^2*(1/2)*(1/14)/t+24*(1/62))/6
  720*(6+2*t)^5*(132+cross)/12^6

theorem six : sixCost (609/1000) < 1062515/1000 ∧
    (1062515:ℚ)/1000 < 6^5*(17/64) := by norm_num [sixCost]

#print axioms Tree.account
#print axioms capacity
#print axioms terminal
#print axioms split
#print axioms four
#print axioms five
#print axioms six
end Slots
