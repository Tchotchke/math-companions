import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Finite, with-replacement Giraud inequality. Pure repetitions may be
   colored 1 to satisfy the link hypotheses. All weights are rational. -/
open Finset
open scoped BigOperators
namespace Giraud
set_option maxHeartbeats 1000000
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
def Bit (x : ℚ) := x = 0 ∨ x = 1
def Sign (x : ℚ) := x = 1 ∨ x = -1
def degree (U : A → A → B → ℚ) (a : A) (b : B) := 𝔼 i, U a i b
def pureRate (X : A → A → A → ℚ) := 𝔼 a, 𝔼 i, 𝔼 j, X a i j
def mixed (U : A → A → B → ℚ) := 𝔼 b, 𝔼 a, 𝔼 i, U a i b

structure Link (X : A → A → A → ℚ) (U : A → A → B → ℚ) : Prop where
  bx : ∀ a i j, Bit (X a i j)
  bu : ∀ a i b, Bit (U a i b)
  symm : ∀ a i b, U a i b = U i a b
  hit : ∀ a i j b, 1 ≤ X a i j + U a i b + U a j b + U i j b

private lemma triangle {x u v w : ℚ} (hx : Bit x) (hu : Bit u) (hv : Bit v)
    (hw : Bit w) (h : 1 ≤ x+u+v+w) :
    3 + 2*(u*v+u*w+v*w) ≤ 3*(x+u+v+w) := by
  rcases hx with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> norm_num at *

variable {X : A → A → A → ℚ} {U : A → A → B → ℚ}
         {Y : B → B → B → ℚ} {V : B → B → A → ℚ}

omit [Fintype B] [Nonempty B] in
lemma degree_range (h : Link X U) (a : A) (b : B) :
    0 ≤ degree U a b ∧ degree U a b ≤ 1 := by
  unfold degree
  constructor
  · apply expect_nonneg
    intro i _
    rcases h.bu a i b with e|e <;> simp [e]
  · refine expect_le univ_nonempty ?_
    intro i _
    rcases h.bu a i b with e|e <;> simp [e]

lemma link_bound (h : Link X U) :
    1 + 2*(𝔼 b, 𝔼 a, (degree U a b)^2) ≤ pureRate X + 3*mixed U := by
  have fixed (b : B) :
      1 + 2*(𝔼 a, (degree U a b)^2) ≤ pureRate X + 3*(𝔼 a, 𝔼 i, U a i b) := by
    have e := expect_le_expect (s:=univ) fun a _ =>
      expect_le_expect (s:=univ) fun i _ => expect_le_expect (s:=univ) fun j _ =>
        triangle (h.bx a i j) (h.bu a i b) (h.bu a j b) (h.bu i j b) (h.hit a i j b)
    have w₁ : (𝔼 a, 𝔼 i, 𝔼 j, U a i b * U a j b) = (𝔼 a, (degree U a b)^2) := by
      simp only [degree, sq, expect_mul_expect]
    have w₂ : (𝔼 a, 𝔼 i, 𝔼 j, U a i b * U i j b) = (𝔼 a, (degree U a b)^2) := by
      rw [expect_comm, ← w₁]
      exact expect_congr rfl fun i _ => expect_congr rfl fun a _ =>
        expect_congr rfl fun j _ => by rw [h.symm a i b]
    have w₃ : (𝔼 a, 𝔼 i, 𝔼 j, U a j b * U i j b) = (𝔼 a, (degree U a b)^2) := by
      rw [← w₂]
      exact expect_congr rfl fun a _ => by
        rw [expect_comm]
        exact expect_congr rfl fun j _ => expect_congr rfl fun i _ => by rw [h.symm i j b]
    simp only [expect_add_distrib, ← mul_expect, expect_const univ_nonempty] at e
    simp only [← mul_expect] at w₁ w₂ w₃
    unfold pureRate
    linarith only [e,w₁,w₂,w₃]
  have z := expect_le_expect (s:=univ) fun b _ => fixed b
  simp only [expect_add_distrib, ← mul_expect, expect_const univ_nonempty] at z
  exact z

def rect (M : A → B → ℚ) (a i : A) (b j : B) := M a b * M a j * M i b * M i j
def Discrepancy (M : A → B → ℚ) (δ : ℚ) :=
  ∀ (f : A → ℚ) (g : B → ℚ), (∀ i, Sign (f i)) → (∀ j, Sign (g j)) →
    (𝔼 i, 𝔼 j, M i j * f i * g j) ≤ δ
def OddCondition (M : A → B → ℚ) (U : A → A → B → ℚ) (V : B → B → A → ℚ) :=
  ∀ a i b j, rect M a i b j = -1 →
    1 ≤ U a i b + U a i j + V b j a + V b j i ∧
    U a i b + U a i j + V b j a + V b j i ≤ 3

private lemma corner {u v w z r : ℚ} (hr : Sign r)
    (hu : Bit u) (hv : Bit v) (hw : Bit w) (hz : Bit z)
    (h : r = -1 → 1 ≤ u+v+w+z ∧ u+v+w+z ≤ 3) :
    (1-r)*((1-2*u)*(1-2*w)) + (1-r)*((1-2*v)*(1-2*w)) +
    (1-r)*((1-2*u)*(1-2*z)) + (1-r)*((1-2*v)*(1-2*z)) ≤ 0 := by
  rcases hr with rfl|rfl
  · simp
  specialize h rfl
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases hw with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num at *

omit [Nonempty A] [Nonempty B] in
private lemma swap (F : A → B → A → B → ℚ) :
    (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, (F a b i j + F a j i b + F i b a j + F i j a b)) =
        4*(𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, F a b i j) := by
  have row (G : A → B → A → B → ℚ) :
      (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, G i b a j) = (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, G a b i j) := by
    rw [expect_comm, expect_comm (f:=fun a b => 𝔼 i, 𝔼 j, G a b i j)]
    exact expect_congr rfl fun b _ => expect_comm _ _ _
  have col (G : A → B → A → B → ℚ) :
      (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, G a j i b) = (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, G a b i j) := by
    apply expect_congr rfl
    intro a _
    rw [expect_comm, expect_comm (f:=fun b i => 𝔼 j, G a b i j)]
    exact expect_congr rfl fun i _ => expect_comm _ _ _
  simp only [expect_add_distrib]
  rw [row (fun a b i j => F a j i b), row F, col F]
  ring

private lemma sm {x y : ℚ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [Sign]
private lemma sb {x : ℚ} (hx : Bit x) : Sign (1-2*x) := by
  rcases hx with rfl|rfl <;> norm_num [Sign]

variable {M : A → B → ℚ} {δ : ℚ}
lemma coupling (h : Link X U) (k : Link Y V) (m : ∀ a b, Sign (M a b))
    (c : OddCondition M U V) (g : Discrepancy M δ) :
    (𝔼 a, 𝔼 b, (1-2*degree U a b)*(1-2*degree V b a)) ≤ δ := by
  let W := fun a b i j => (1-2*U a i b)*(1-2*V b j a)
  let F := fun a b i j => (1-rect M a i b j)*W a b i j
  have neg (a : A) (b : B) (i : A) (j : B) :
      F a b i j + F a j i b + F i b a j + F i j a b ≤ 0 := by
    have s : Sign (rect M a i b j) := sm (sm (sm (m a b) (m a j)) (m i b)) (m i j)
    have z := corner s (h.bu a i b) (h.bu a i j) (k.bu b j a) (k.bu b j i) (c a i b j)
    unfold F W
    rw [h.symm i a b, h.symm i a j, k.symm j b a, k.symm j b i]
    unfold rect at *
    linarith only [z]
  have bound := expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun b _ =>
    expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun j _ => neg a b i j
  rw [swap F] at bound
  have one (a : A) (b : B) :
      (1-2*degree U a b)*(1-2*degree V b a) - (𝔼 i, 𝔼 j, F a b i j) ≤ δ := by
    have e : (1-2*degree U a b)*(1-2*degree V b a) = (𝔼 i, 𝔼 j, W a b i j) := by
      unfold W degree
      rw [← expect_mul_expect]
      simp only [expect_sub_distrib, ← mul_expect, expect_const univ_nonempty]
    rw [e, ← expect_sub_distrib]
    apply le_trans _ (g (fun i => M a b * M i b * (1-2*U a i b))
      (fun j => M a j * (1-2*V b j a))
      (fun i => sm (sm (m a b) (m i b)) (sb (h.bu a i b)))
      (fun j => sm (m a j) (sb (k.bu b j a))))
    apply expect_le_expect
    intro i _
    rw [← expect_sub_distrib]
    apply expect_le_expect
    intro j _
    unfold F W rect
    exact le_of_eq (by ring)
  have e := expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun b _ => one a b
  simp only [expect_sub_distrib] at e
  linarith only [e, bound]

def rate (X : A → A → A → ℚ) (Y : B → B → B → ℚ)
    (U : A → A → B → ℚ) (V : B → B → A → ℚ) (q : ℚ) :=
  pureRate X + 3*q*mixed U + q^3*pureRate Y + 3*q^2*mixed V

def wedgeSlack (X : A → A → A → ℚ) (U : A → A → B → ℚ) :=
  pureRate X + 3*mixed U - 1 - 2*(𝔼 j, 𝔼 i, degree U i j ^ 2)

/-- The identity is algebraic, even for arbitrary rational arrays. The link
    hypotheses enter only when bounding the two wedge slacks. -/
theorem stability_identity (X : A → A → A → ℚ) (Y : B → B → B → ℚ)
    (U : A → A → B → ℚ) (V : B → B → A → ℚ) (t : ℚ) (ht : 0 ≤ t) :
    let s := 1+t
    let a := min (3*t) 2
    let b := 3*s^2-3-a
    let c := 3*t-a
    let g := t^3-3*t+a
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ g ∧
    wedgeSlack X U + (1+b)*wedgeSlack Y V +
      2*(𝔼 i, 𝔼 j, (degree U i j + degree V j i - 1/2)^2) +
      2*b*(𝔼 i, 𝔼 j, (degree V j i - 1/2)^2) +
      2*a*(𝔼 i, 𝔼 j, degree U i j * degree V j i) + c*mixed U + g*pureRate Y =
    rate X Y U V s - 1 - 3*s^2/2 +
      (1+a/2)*(𝔼 i, 𝔼 j, (1-2*degree U i j)*(1-2*degree V j i)) := by
  have ha := min_le_left (3*t) (2 : ℚ)
  refine ⟨le_min (by positivity) (by norm_num), ?_, sub_nonneg.mpr ha, ?_, ?_⟩
  · linarith only [ha, ht, sq_nonneg t]
  · rcases le_total (3*t) 2 with h|h
    · rw [min_eq_left h]
      linarith only [pow_nonneg ht 3]
    · rw [min_eq_right h]
      linarith only [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by positivity)]
  · have total (d e : ℚ) : (d+e-1/2)^2 = d^2 + e^2 + 2*(d*e) - d - e + 1/4 := by ring
    have single (e : ℚ) : (e-1/2)^2 = e^2 - e + 1/4 := by ring
    have kernel (d e : ℚ) : (1-2*d)*(1-2*e) = 1-2*d-2*e+4*(d*e) := by ring
    simp only [total, single, kernel, expect_add_distrib, expect_sub_distrib,
      ← mul_expect, expect_const univ_nonempty]
    rw [expect_comm (f:=fun i j => degree U i j ^ 2),
        expect_comm (f:=fun i j => degree U i j)]
    unfold rate wedgeSlack mixed degree
    ring

/-- For small t the discrepancy penalty can be strictly smaller than 2δ. -/
theorem unified_bound (h : Link X U) (k : Link Y V) (m : ∀ i j, Sign (M i j))
    (o : OddCondition M U V) (disc : Discrepancy M δ) (t : ℚ) (ht : 0 ≤ t) :
    1 + 3*(1+t)^2/2 ≤ rate X Y U V (1+t) + (1 + min (3*t) 2 / 2)*δ := by
  obtain ⟨ha, hb, hc, hg, identity⟩ := stability_identity X Y U V t ht
  have wA : 0 ≤ wedgeSlack X U := by unfold wedgeSlack; linarith only [link_bound h]
  have wB : 0 ≤ wedgeSlack Y V := by unfold wedgeSlack; linarith only [link_bound k]
  have u : 0 ≤ mixed U := by
    apply expect_nonneg
    intro j _
    exact expect_nonneg fun i _ => (degree_range h i j).1
  have y : 0 ≤ pureRate Y := by
    apply expect_nonneg
    intro j _
    apply expect_nonneg
    intro i _
    apply expect_nonneg
    intro l _
    rcases k.bx j i l with e|e <;> simp [e]
  have joint := expect_nonneg (s:=univ) fun i _ => expect_nonneg (s:=univ) fun j _ =>
    sq_nonneg (degree U i j + degree V j i - 1/2)
  have side := expect_nonneg (s:=univ) fun i _ => expect_nonneg (s:=univ) fun j _ =>
    sq_nonneg (degree V j i - 1/2)
  have cross := expect_nonneg (s:=univ) fun i _ => expect_nonneg (s:=univ) fun j _ =>
    mul_nonneg (degree_range h i j).1 (degree_range k j i).1
  have penalty := mul_le_mul_of_nonneg_left (coupling h k m o disc)
    (show 0 ≤ 1 + min (3*t) 2 / 2 by positivity)
  linarith only [identity, penalty, wA, wB, mul_nonneg hb wB, joint, mul_nonneg hb side,
    mul_nonneg ha cross, mul_nonneg hc u, mul_nonneg hg y]

theorem sharp (h : Link X U) (k : Link Y V) (m : ∀ a b, Sign (M a b))
    (c : OddCondition M U V) (g : Discrepancy M δ) (hd : 0 ≤ δ)
    (t : ℚ) (ht : 0 ≤ t) :
    1 + 3*(1+t)^2/2 ≤ rate X Y U V (1+t) + 2*δ := by
  have small : 1 + min (3*t) 2 / 2 ≤ 2 := by linarith only [min_le_right (3*t) (2 : ℚ)]
  exact le_trans (unified_bound h k m c g t ht)
    (add_le_add_right (mul_le_mul_of_nonneg_right small hd) _)

def fourth (M : A → B → ℚ) := 𝔼 a, 𝔼 i, 𝔼 b, 𝔼 j, rect M a i b j

omit [Fintype B] [Nonempty B] in
private lemma variance (f : A → ℚ) : (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  have z := expect_nonneg (s:=univ) fun i _ => sq_nonneg (f i - 𝔼 a, f a)
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      ← expect_mul, expect_const univ_nonempty] at z
  linarith

omit [Fintype B] [Nonempty B] in
private lemma cs (f g : A → ℚ) (h : ∀ i, Sign (g i)) :
    (𝔼 i, f i * g i)^2 ≤ 𝔼 i, (f i)^2 := by
  apply le_trans (variance (fun i => f i * g i))
  apply expect_le_expect
  intro i _
  rcases h i with e|e <;> simp [e]

theorem discrepancy_of_fourth (d : fourth M ≤ δ^4) (hd : 0 ≤ δ) : Discrepancy M δ := by
  intro f g hf hg
  let z := (𝔼 i, 𝔼 j, M i j * f i * g j)
  let P := fun a i => (𝔼 j, M a j * M i j)
  have z1 : z^2 ≤ 𝔼 a, 𝔼 i, P a i * (f a * f i) := by
    unfold z
    rw [expect_comm]
    simp only [← expect_mul]
    apply le_trans (cs (fun j => 𝔼 i, M i j * f i) g hg)
    apply le_of_eq
    simp only [sq, expect_mul_expect]
    rw [expect_comm]
    apply expect_congr rfl
    intro a _
    rw [expect_comm]
    apply expect_congr rfl
    intro i _
    unfold P
    rw [expect_mul]
    exact expect_congr rfl fun j _ => by ring
  have z2 : (𝔼 a, 𝔼 i, P a i * (f a * f i))^2 ≤ fourth M := by
    apply le_trans (variance _)
    apply expect_le_expect
    intro a _
    apply le_trans (cs (P a) (fun i => f a * f i) (fun i => sm (hf a) (hf i)))
    apply expect_le_expect
    intro i _
    unfold P rect
    rw [sq, expect_mul_expect]
    exact le_of_eq (expect_congr rfl fun b _ => expect_congr rfl fun j _ => by ring)
  have h : (z^2)^2 ≤ (δ^2)^2 := by
    rw [← pow_mul δ]
    exact le_trans (pow_le_pow_left₀ (sq_nonneg z) z1 2) (le_trans z2 d)
  have hh : z^2 ≤ δ^2 := le_of_sq_le_sq h (sq_nonneg _)
  exact le_of_sq_le_sq hh hd

theorem finite_bound (h : Link X U) (k : Link Y V) (m : ∀ a b, Sign (M a b))
    (c : OddCondition M U V) (d : fourth M ≤ δ^4) (hd : 0 ≤ δ)
    (t : ℚ) (ht : 0 ≤ t) :
    1 + 3*(1+t)^2/2 ≤ rate X Y U V (1+t) + 2*δ :=
  sharp h k m c (discrepancy_of_fourth d hd) hd t ht

end Giraud
#print axioms Giraud.triangle
#print axioms Giraud.degree_range
#print axioms Giraud.link_bound
#print axioms Giraud.corner
#print axioms Giraud.swap
#print axioms Giraud.sm
#print axioms Giraud.sb
#print axioms Giraud.coupling
#print axioms Giraud.stability_identity
#print axioms Giraud.unified_bound
#print axioms Giraud.sharp
#print axioms Giraud.variance
#print axioms Giraud.cs
#print axioms Giraud.discrepancy_of_fourth
#print axioms Giraud.finite_bound
