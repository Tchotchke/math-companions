import Model
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

open Finset
noncomputable section
namespace Jewel
set_option maxHeartbeats 800000

variable {C V : Type} {F : Rel V}

open Classical in
def count [Fintype C] (T : Rel C) : ℝ :=
  ∑ a, ∑ b, ∑ c, if T a b c then (1 : ℝ) else 0

def den [Fintype C] (T : Rel C) := count T / (Fintype.card C : ℝ)^3

def spectrum (F : Rel V) : Set ℝ :=
  {d | ∃ (D : Type) (_ : Fintype D) (T : Rel D),
    0 < Fintype.card D ∧ ¬Good F T ∧ den T = d}

/- A color at the root of two (respectively three) levels of branching
   would realize the whole first (respectively second) tree palette. -/
private def live (T : Rel C) (b : C) := ∃ a c, T a b c
private def deep (T : Rel C) (b : C) := ∃ a c, T a b c ∧ live T a ∧ live T c
private def full (T : Rel C) (b : C) := ∃ a c, T a b c ∧ deep T a ∧ deep T c

private theorem useOne {T : Rel C} (g : Good F (Tree 1)) {b : C} (d : deep T b) :
    Good F T := by
  obtain ⟨a,c,t,⟨u,v,s⟩,⟨w,x,r⟩⟩ := d
  let f : ℕ → C := fun i => match i with
    | 1 => b | 2 => a | 3 => c | 4 => u | 5 => v | 6 => w | _ => x
  apply transfer g f
  rintro _ j _ ⟨lo,hi,rfl,rfl⟩
  norm_num at hi
  interval_cases j <;> first | exact t | exact s | exact r

private theorem useTwo {T : Rel C} (g : Good F (Tree 2)) {b : C} (d : full T b) :
    Good F T := by
  obtain ⟨a,c,t,⟨u,v,s,⟨i,j,su⟩,⟨k,l,sv⟩⟩,⟨w,x,r,⟨m,n,rw⟩,⟨o,p,rx⟩⟩⟩ := d
  let f : ℕ → C := fun q => match q with
    | 1 => b | 2 => a | 3 => c | 4 => u | 5 => v | 6 => w | 7 => x
    | 8 => i | 9 => j | 10 => k | 11 => l | 12 => m | 13 => n | 14 => o | _ => p
  apply transfer g f
  rintro _ q _ ⟨lo,hi,rfl,rfl⟩
  norm_num at hi
  interval_cases q <;> first | exact t | exact s | exact r | exact su | exact sv | exact rw | exact rx

open Classical in
private def rank (T : Rel C) (a : C) : ℕ :=
  if deep T a then 2 else if live T a then 1 else 0

private def ranked (r : C → ℕ) : Rel C := fun a b c => min (r a) (r c) < r b

private theorem rank_le (T : Rel C) (a : C) : rank T a ≤ 2 := by
  unfold rank
  split_ifs <;> decide

private theorem induces {T : Rel C} (no : ∀ b, ¬full T b) {a b c : C} (t : T a b c) :
    ranked (rank T) a b c := by
  have lb : live T b := ⟨a,c,t⟩
  have pos (x : C) (h : deep T x) : live T x := by
    obtain ⟨u,v,q,_⟩ := h
    exact ⟨u,v,q⟩
  have d : live T a → live T c → deep T b := fun l r => ⟨a,c,t,l,r⟩
  have f : deep T a → deep T c → False := fun l r => no b ⟨a,c,t,l,r⟩
  unfold ranked rank
  split_ifs <;> first | decide | solve_by_elim

private def weight (r : C → ℕ) (i : ℕ) (a : C) : ℝ := if i ≤ r a then 1 else 0
private def mass [Fintype C] (r : C → ℕ) (i : ℕ) : ℝ :=
  (∑ a, weight r i a) / Fintype.card C

private def poly (x y : ℝ) := x - x^3 + x^2*y - y^3

private theorem mass_nonneg [Fintype C] (r : C → ℕ) (i : ℕ) : 0 ≤ mass r i := by
  unfold mass
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun a _ => by unfold weight; split <;> norm_num

/-- The first threshold counts triples with middle rank positive and
    at least one zero side. The second counts the remaining rank-two triples. -/
private theorem rankedDen [Fintype C] (r : C → ℕ) (hr : ∀ a, r a ≤ 2)
    (hn : 0 < Fintype.card C) : den (ranked r) = poly (mass r 1) (mass r 2) := by
  classical
  have box (x y z : C → ℝ) :
      (∑ a, ∑ b, ∑ c, x a * y b * z c) = (∑ a, x a)*(∑ b, y b)*(∑ c, z c) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have point (a b c : C) :
      (if ranked r a b c then (1:ℝ) else 0) =
      1 * weight r 1 b * 1 - weight r 1 a * weight r 1 b * weight r 1 c +
      weight r 1 a * weight r 2 b * weight r 1 c -
      weight r 2 a * weight r 2 b * weight r 2 c := by
    have cases (i : C) : r i = 0 ∨ r i = 1 ∨ r i = 2 := by have := hr i; omega
    rcases cases a with ha|ha|ha <;> rcases cases b with hb|hb|hb <;>
      rcases cases c with hc|hc|hc <;> norm_num [ranked, weight, ha, hb, hc]
  have hp : (0 : ℝ) < Fintype.card C := by exact_mod_cast hn
  unfold den count poly mass
  simp only [point, sum_add_distrib, sum_sub_distrib]
  rw [box (fun _ => 1) (weight r 1) (fun _ => 1), box, box, box]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  field_simp

private theorem upper [Fintype C] (T : Rel C) (hn : 0 < Fintype.card C)
    (no : ∀ b, ¬full T b) : den T ≤ poly (mass (rank T) 1) (mass (rank T) 2) := by
  classical
  rw [← rankedDen _ (rank_le T) hn]
  unfold den count
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  by_cases h : T a b c
  · simp [h, induces no h]
  simp only [h, ↓reduceIte]
  split <;> norm_num

/- Homogeneous optimization avoids dividing by a possibly empty rank class. -/
private theorem cubic {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (eq : 3*k*t^2 = 1)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x*u^2 - k*x^3 ≤ (2*t/3)*u^3 := by
  apply sub_nonneg.mp
  have gap : (2*t/3)*u^3 - (x*u^2 - k*x^3) = k*(x-t*u)^2*(x+2*t*u) := by
    linear_combination (x*u^2 - 2*t/3*u^3) * eq
  rw [gap]
  positivity

private theorem tight {k t : ℝ} (eq : 3*k*t^2 = 1) (u : ℝ) :
    (t*u)*u^2 - k*(t*u)^3 = (2*t/3)*u^3 := by
  linear_combination (-t/3*u^3) * eq

private def s : ℝ := √3/3
private def v : ℝ := 2*s/3
private def t : ℝ := 3/√(27*(1-v))

private theorem s_mem : 0 ≤ s ∧ s ≤ 1 := by
  unfold s
  constructor
  · positivity
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem s_eq : 3*1*s^2 = 1 := by
  unfold s
  linear_combination (1/3) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

private theorem v_le : v ≤ 2/3 := by unfold v; linarith [s_mem.2]

private theorem t_eq : 3*(1-v)*t^2 = 1 := by
  have hp : 0 < 27*(1-v) := by linarith [v_le]
  unfold t
  rw [div_pow, Real.sq_sqrt hp.le, ← mul_div_assoc, div_eq_iff hp.ne']
  ring

private theorem t_mem : 0 ≤ t ∧ t ≤ 1 := by
  have hp : 0 < 27*(1-v) := by linarith [v_le]
  unfold t
  constructor
  · positivity
  apply (div_le_iff₀ (Real.sqrt_pos.2 hp)).2
  nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (27*(1-v)),v_le]

private theorem at_one : poly s 0 = v := by
  unfold poly v
  linarith [tight s_eq 1]

private theorem at_two : poly t (s*t) = 2*t/3 := by
  have h : s*t*t^2 - 1*(s*t)^3 = v*t^3 := tight s_eq t
  unfold poly
  linarith [tight t_eq 1]

private theorem bound_one (g : Good F (Tree 1)) : ∀ d ∈ spectrum F, d ≤ v := by
  rintro _ ⟨D,inst,T,hn,bad,rfl⟩
  have no (b : D) : ¬deep T b := fun h => bad (useOne g h)
  have no' (b : D) : ¬full T b := by
    rintro ⟨a,c,_,h,_⟩
    exact no a h
  have zero : mass (rank T) 2 = 0 := by
    have w (a : D) : weight (rank T) 2 a = 0 := by
      unfold weight rank
      rw [ite_eq_right (no a)]
      split <;> norm_num
    simp [mass, w]
  apply (upper T hn no').trans
  rw [zero]
  unfold poly v
  linarith [cubic (by norm_num) s_mem.1 s_eq (mass_nonneg (rank T) 1)
    (show (0:ℝ) ≤ 1 by norm_num)]

private theorem bound_two (g : Good F (Tree 2)) : ∀ d ∈ spectrum F, d ≤ 2*t/3 := by
  rintro _ ⟨D,inst,T,hn,bad,rfl⟩
  apply (upper T hn (fun _ h => bad (useTwo g h))).trans
  let x := mass (rank T) 1
  let y := mass (rank T) 2
  have hx : 0 ≤ x := mass_nonneg _ _
  have hy : 0 ≤ y := mass_nonneg _ _
  have a : y*x^2 - 1*y^3 ≤ v*x^3 := cubic (by norm_num) s_mem.1 s_eq hy hx
  have b := cubic (show 0 ≤ 1-v by linarith [v_le]) t_mem.1 t_eq hx
    (show (0:ℝ) ≤ 1 by norm_num)
  change x - x^3 + x^2*y - y^3 ≤ 2*t/3
  linarith

/- For the reverse inequality, take n colors, k at rank at least one and
   l at rank two. The second class is empty for the first palette. -/
private abbrev Copies (m a b : ℕ) := Fin m ⊕ Fin a ⊕ Fin b

private def tag {m a b : ℕ} : Copies m a b → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem samples {h n k l : ℕ} (hh : 1 ≤ h) (bad : ¬Good F (S h))
    (hn : 0 < n) (hk : k ≤ n) (hl : l ≤ k) (empty : h = 1 → l = 0) :
    poly ((k:ℝ)/n) ((l:ℝ)/n) ∈ spectrum F := by
  let D := Copies (n-k) (k-l) l
  let r : D → ℕ := tag
  have cd : Fintype.card D = n := by simp [D,Copies]; omega
  have nd : 0 < Fintype.card D := by rwa [cd]
  have cap (i : D) : r i ≤ h := by
    rcases i with i|i|i
    · exact Nat.zero_le _
    · exact hh
    · change 2 ≤ h
      have il := i.isLt
      omega
  have two_cap (i : D) : r i ≤ 2 := by rcases i with i|i|i <;> norm_num [r,tag]
  have u : mass r 1 = (k:ℝ)/n := by
    unfold mass
    rw [cd]
    simp [D, Copies, Fintype.sum_sum_type, weight, r, tag, Nat.cast_sub hl]
  have w : mass r 2 = (l:ℝ)/n := by
    unfold mass
    rw [cd]
    simp [D, Copies, Fintype.sum_sum_type, weight, r, tag]
  refine ⟨D,inferInstance,ranked r,nd,?_,?_⟩
  · exact fun g => bad (transfer g r fun i j k q => ⟨cap i,cap j,cap k,q⟩)
  rw [rankedDen r two_cap nd,u,w]

private theorem rounding {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 0 < (n:ℝ)) :
    let a := (⌊(n:ℝ)*x⌋₊ : ℝ)/n
    0 ≤ a ∧ a ≤ x ∧ x - a ≤ 1/n := by
  have lo := Nat.floor_le (mul_nonneg hn.le hx)
  have hi := Nat.lt_floor_add_one ((n:ℝ)*x)
  dsimp
  refine ⟨by positivity, (div_le_iff₀ hn).2 (by linarith), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
  linarith

private theorem loss {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ax : a ≤ x) (by' : b ≤ y) (yx : y ≤ x) (x1 : x ≤ 1) :
    poly x y ≤ poly a b + 3*(x-a) + (y-b) := by
  have u : x^2 - a^2 ≤ 2*(x-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ax) (show 0 ≤ 2-x-a by linarith)]
  have v1 := mul_le_mul_of_nonneg_right u hb
  have v2 := mul_le_mul_of_nonneg_left (by'.trans (yx.trans x1))
    (show 0 ≤ 2*(x-a) by linarith)
  have v3 := mul_le_mul_of_nonneg_right (show x^2 ≤ 1 by nlinarith)
    (sub_nonneg.mpr by')
  unfold poly
  linarith [pow_le_pow_left₀ ha ax 3, pow_le_pow_left₀ hb by' 3]

private theorem value {h : ℕ} {x y : ℝ} (hh : 1 ≤ h) (bad : ¬Good F (S h))
    (hy : 0 ≤ y) (yx : y ≤ x) (x1 : x ≤ 1) (empty : h = 1 → y = 0)
    (pos : 0 ≤ poly x y) (top : ∀ d ∈ spectrum F, d ≤ poly x y) :
    sSup (spectrum F) = poly x y := by
  apply le_antisymm (Real.sSup_le top pos)
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨n,hg⟩ := exists_nat_gt (4/ε)
  have hn : (0:ℝ) < n := lt_trans (by positivity) hg
  have step : 4/(n:ℝ) < ε := (div_lt_iff₀ hn).2 (by
    rw [div_lt_iff₀ hp] at hg
    linarith)
  let k := ⌊(n:ℝ)*x⌋₊
  let l := ⌊(n:ℝ)*y⌋₊
  have hk : k ≤ n := by
    have u : (k:ℝ) ≤ n := (Nat.floor_le (mul_nonneg hn.le (hy.trans yx))).trans
      (by nlinarith)
    exact_mod_cast u
  have hl : l ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left yx hn.le)
  have he (h1 : h = 1) : l = 0 := by simp [l, empty h1]
  have mem := samples hh bad (show 0 < n by exact_mod_cast hn) hk hl he
  have sup := le_csSup (show BddAbove (spectrum F) from ⟨poly x y,top⟩) mem
  obtain ⟨ha,ax,dx⟩ := rounding (hy.trans yx) hn
  obtain ⟨hb,by',dy⟩ := rounding hy hn
  have est := loss ha hb ax by' yx x1
  dsimp [k,l] at sup
  have scale : 4/(n:ℝ) = 4*(1/n) := by ring
  linarith

private theorem v_eq : v = 2 * √3 / 9 := by unfold v s; ring

theorem one (g : Good F (Tree 1)) (bad : ¬ Good F (S 1)) :
    sSup (spectrum F) = 2 * √3 / 9 := by
  rw [← v_eq, ← at_one]
  apply value (by decide) bad (by norm_num) s_mem.1 s_mem.2 (fun _ => rfl)
  · rw [at_one,v_eq]
    positivity
  rw [at_one]
  exact bound_one g

theorem two (g : Good F (Tree 2)) (bad : ¬ Good F (S 2)) :
    sSup (spectrum F) = 2 / √(27*(1-2*√3/9)) := by
  have eq : 2*t/3 = 2 / √(27*(1-2*√3/9)) := by
    unfold t
    rw [v_eq]
    ring
  rw [← eq, ← at_two]
  apply value (by decide) bad (mul_nonneg s_mem.1 t_mem.1)
    (mul_le_of_le_one_left t_mem.1 s_mem.2) t_mem.2 (by omega)
  · rw [at_two]
    linarith [t_mem.1]
  rw [at_two]
  exact bound_two g

theorem irrational_one (g : Good F (Tree 1)) (bad : ¬ Good F (S 1)) :
    Irrational (sSup (spectrum F)) := by
  rw [one g bad]
  have h : Irrational (√3) := by norm_num
  simpa using (h.natCast_mul (m := 2) (by decide)).div_natCast (m := 9) (by decide)

end Jewel
