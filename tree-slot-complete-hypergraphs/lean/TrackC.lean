import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Capacity accounting after the local edge rules, and the rational cost comparison.
   The finite reductions to these hypotheses are checked separately. -/
namespace TrackC
set_option maxHeartbeats 1200000

structure Group where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def flag (a : ℕ) : ℕ := min 1 a

namespace Group
def n (x : Group) := x.a + x.b + x.c + x.d
def occ (x : Group) := flag x.n
def hi (x : Group) := min (flag (x.a + x.b)) (flag (x.c + x.d))
def mid (x : Group) := max (min (flag x.a) (flag x.b)) (min (flag x.c) (flag x.d))
def peak (x : Group) := max (max x.a x.b) (max x.c x.d)
def rep (x : Group) := flag (x.peak - 1)
def due (x : Group) := x.peak - 2

def legal (x : Group) : Prop :=
  (x.a = 0 ∨ x.b = 0 ∨ x.c = 0 ∨ x.d = 0) ∧
  (x.a ≤ 1 ∨ x.b ≤ 1) ∧ (x.a ≤ 1 ∨ x.c ≤ 1) ∧ (x.a ≤ 1 ∨ x.d ≤ 1) ∧
  (x.b ≤ 1 ∨ x.c ≤ 1) ∧ (x.b ≤ 1 ∨ x.d ≤ 1) ∧ (x.c ≤ 1 ∨ x.d ≤ 1)

theorem local_count (x : Group) (h : x.legal) :
    x.n = x.occ + x.hi + x.mid + x.rep + x.due := by
  unfold legal at h
  unfold occ hi mid rep due peak n flag
  omega

theorem combine (x y u v : Group) (h : x.rep + y.rep ≤ 1)
    (hx : x.due + u.occ + v.occ ≤ 2)
    (hy : y.due + u.occ + v.occ ≤ 2) :
    x.due + y.due + u.occ + v.occ ≤ 2 := by
  unfold rep flag at h
  unfold due at *
  omega

/-- Group order 0,1,2,3. Columns 0,1,2 in the collision constraints are
    exactly the three colors. Repeated cells in groups 0,3 target 1,2
    and repeated cells in groups 1,2 target 0,3. -/
theorem capacity (x y z w : Group)
    (hx : x.legal) (hy : y.legal) (hz : z.legal) (hw : w.legal)
    (c0 : x.hi + y.hi + z.mid + w.mid ≤ 1)
    (c1 : x.rep + y.mid + z.hi + w.rep ≤ 1)
    (c2 : x.mid + y.rep + z.rep + w.hi ≤ 1)
    (t0 : x.due + y.occ + z.occ ≤ 2) (t3 : w.due + y.occ + z.occ ≤ 2)
    (t1 : y.due + x.occ + w.occ ≤ 2) (t2 : z.due + x.occ + w.occ ≤ 2) :
    x.n + y.n + z.n + w.n ≤ 7 := by
  have e := combine x w y z (by omega) t0 t3
  have f := combine y z x w (by omega) t1 t2
  rw [x.local_count hx, y.local_count hy, z.local_count hz, w.local_count hw]
  omega
end Group

/-- The cycle argument uses a permutation to sum the incoming column counts. -/
theorem circle {ι : Type} [Fintype ι] (next : Equiv.Perm ι)
    (n cols : ι → ℕ) (localBound : ∀ i, n i + cols (next i) ≤ 3 + cols i) :
    ∑ i, n i ≤ 3 * Fintype.card ι := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp next cols] at s
  simpa [mul_comm] using Nat.le_of_add_le_add_right s

def f (p : ℚ) := p^4 + (1-p)^4 + 3*p^2*(1-p)^2
def r (p : ℚ) := p^3 + 3*p*(1-p)^2/2
def localCost (x p a b : ℚ) :=
  (60 + 4*f p)*(x/4)^4 + x^3*((1-r p)*a+r p*b)/4
def cost (a b p q : ℚ) :=
  2*localCost a p a b + 2*localCost b q a b +
  6*(6*a^4 + 20*a^2*b^2 + 5*b^4)/16

theorem score8 :
    let v := cost (236525/1000000) (263475/1000000) (327981/1000000) (348660/1000000)
    v = 866014601152241569754251161986929971514561 /
          16384000000000000000000000000000000000000000 ∧
    v * 343 / 24 < 765046/1000000 := by
  norm_num [cost, localCost, f, r]

theorem score7 :
    let u : ℚ := (24 + 144/3 + 48*(4/15) + 36 - 256/40 + 4*(1-8/105))/256
    let v := (24+36+4*u+32*(1-2/5)+96)/256
    v = 74359/107520 ∧ 3543/40960 - v/8 = 11/215040 := by norm_num

#print axioms Group.local_count
#print axioms Group.combine
#print axioms Group.capacity
#print axioms circle
#print axioms score8
#print axioms score7
end TrackC
