module

public import Daisies.Defs
public import Daisies.Constructions
public import Daisies.Stability

/-!
# Equality and stability for three-uniform daisies

The sampling space is always the full finite vertex set, with replacement.
-/

@[expose] public section
noncomputable section
namespace Daisies

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000
local notation3 "ℰ " (...) ", " r:(scoped f => av f) => r

def extractionError {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    {G : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition G A t) :=
  D_err R + L_err A + p_err R + av (fun x => |h_x A x - hStar t|)

/-! ### The two normal-pair identities
-/

section Extraction
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
  {G : RGraph 3 V} {A : ExceptionalLabels V}

def ResPartition.Q (R : ResPartition G A t) (x y : V) := univ.filter (R.C_x x y)

theorem normal_intersection_identity (A : ExceptionalLabels V) :
    (ℰ x, ℰ y, ind (N_xy A x y) * uMass (H_x A x ∩ H_x A y)) = L_err A := by
  unfold L_err
  rw [ResPartition.rotate]
  refine av_eq fun x => av_eq fun y => ?_
  have e : H_x A x ∩ H_x A y = univ.filter (fun z => A.A x z ∧ A.A y z) := by
    ext; simp [H_x]
  rw [e, ← ind_av, ← av_left]
  refine av_eq fun z => ?_
  rw [← ind_and, A.symm z x, A.symm z y, and_comm, and_assoc]

/-- On a normal pair, split the exceptional neighbors of y outside its part
according as they are exceptional or normal at x. -/
theorem normal_difference_disjoint (R : ResPartition G A t) {x y : V} (n : N_xy A x y) :
    let W := univ.filter fun z => A.A y z ∧ R.cross x y z
    Disjoint (H_x A x ∩ H_x A y) W ∧
      H_x A y \ R.Q x y = (H_x A x ∩ H_x A y) ∪ W := by
  intro W
  constructor
  · apply disjoint_left.mpr
    intro z hz hw
    exact (mem_filter.mp hw).2.2.2.1 (mem_filter.mp (mem_inter.mp hz).1).2
  · ext z
    by_cases h : A.A x z
    · have hc : ¬R.C_x x y z := fun c => R.cn ((R.csymm x y z).mp c) h
      have hw : z ∉ W := fun e => (mem_filter.mp e).2.2.2.1 h
      simp [H_x,ResPartition.Q,h,hc,hw]
    · have m : N_xy A x z := h
      simp [W,H_x,ResPartition.Q,ResPartition.cross,h,n,m]

theorem normal_difference_identity (R : ResPartition G A t) :
    (ℰ x, ℰ y, ind (N_xy A x y) * uMass (H_x A y \ R.Q x y)) = L_err A + D_err R := by
  rw [← normal_intersection_identity, D_err, ← av_add]
  refine av_eq fun x => ?_
  rw [← av_add]
  refine av_eq fun y => ?_
  have e : H_x A x ∩ H_x A y = univ.filter (fun z => A.A x z ∧ A.A y z) := by
    ext; simp [H_x]
  have f : H_x A y \ R.Q x y = univ.filter (fun z => A.A y z ∧ ¬ R.C_x x y z) := by
    ext; simp [H_x, ResPartition.Q]
  rw [e, f, ← ind_av, ← ind_av, ← av_left, ← av_left, ← av_add]
  refine av_eq fun z => ?_
  by_cases hz : A.A x z
  · have hc : ¬R.C_x x y z := fun h => (R.cn ((R.csymm x y z).mp h)) hz
    simp [ResPartition.cross, N_xy, hz, hc]
  · simp [ResPartition.cross, N_xy, hz, ind_and, mul_comm, mul_assoc, mul_left_comm]

theorem extractionError_nn (R : ResPartition G A t) : 0 ≤ extractionError R :=
  add_nonneg (add_nonneg (add_nonneg R.D_nn (ResPartition.L_nn A)) R.p_nn)
    (av_nn fun _ => abs_nonneg _)
end Extraction

/-! ### Sampling without exceptional pairs

Refreshing one coordinate is a measure-preserving involution after adjoining
one independent vertex. The lower bound for normal tuples follows by induction
on the set of exposed coordinates.
-/

namespace Sampling
variable {V I : Type*} [Fintype V] [Fintype I]

theorem av_prod {W : Type*} [Fintype W] (f : V × W → ℝ) :
    av f = ℰ x, ℰ y, f (x,y) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ← sum_mul]
  ring

theorem reindex {W : Type*} [Fintype W] (e : V ≃ W) (f : W → ℝ) :
    (ℰ v, f (e v)) = av f := by
  rw [av, av, Equiv.sum_comp, Fintype.card_congr e]

variable [Nonempty V] [DecidableEq I]

theorem refresh (i : I) (f : (I → V) → ℝ) :
    (ℰ a, ℰ x, f (Function.update a i x)) = av f := by
  let e : ((I → V) × V) ≃ ((I → V) × V) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have h := reindex e (fun p => f p.1)
  rw [av_prod, av_prod] at h
  simp only [av_const] at h
  exact h

theorem one (i : I) (f : V → ℝ) : (ℰ a : I → V, f (a i)) = av f := by
  rw [← refresh i]; simp only [Function.update_self, av_const]

theorem two (i j : I) (h : i ≠ j) (f : V → V → ℝ) :
    (ℰ a : I → V, f (a i) (a j)) = ℰ x, ℰ y, f x y := by
  rw [← refresh j]
  simp only [Function.update_self, Function.update_of_ne h]
  exact one i (fun x => av (f x))

theorem three (i j k : I) (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) (f : V → V → V → ℝ) :
    (ℰ a : I → V, f (a i) (a j) (a k)) = ℰ x, ℰ y, ℰ z, f x y z := by
  rw [← refresh k]
  simp only [Function.update_self, Function.update_of_ne h', Function.update_of_ne h'']
  exact two i j h (fun x y => av (f x y))

end Sampling

namespace Sampling
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V]
  {t : ℕ} {G : RGraph 3 V} {A : ExceptionalLabels V}

def normal (A : ExceptionalLabels V) (s : Finset I) (a : I → V) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → N_xy A (a i) (a j)

omit [DecidableEq I] [Fintype I] in
theorem av_finset {W : Type*} [Fintype W] (s : Finset I) (f : W → I → ℝ) :
    (ℰ w, ∑ i ∈ s, f w i) = ∑ i ∈ s, ℰ w, f w i := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

variable [Nonempty V]
omit [Nonempty V] [Fintype I] in
theorem extension_point (A : ExceptionalLabels V) (s : Finset I) (a : I → V) (i : I)
    (hi : i ∉ s) (x : V) :
    ind (normal A s a) - ∑ j ∈ s, ind (A.A (a j) x) ≤
      ind (normal A (insert i s) (Function.update a i x)) := by
  classical
  have nn (j : I) (_ : j ∈ s) := ind_nn (A.A (a j) x)
  by_cases h : normal A s a
  · by_cases he : ∃ j ∈ s, A.A (a j) x = true
    · obtain ⟨j,hj,e⟩ := he
      have b := single_le_sum nn hj
      rw [ind_yes e] at b
      exact (sub_nonpos.mpr ((ind_one _).trans b)).trans (ind_nn _)
    · push Not at he
      have h' : normal A (insert i s) (Function.update a i x) := by
        intro j hj k hk hjk
        have hn {l} (hl : l ∈ s) : l ≠ i := ne_of_mem_of_not_mem hl hi
        rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
        · contradiction
        · rw [Function.update_self, Function.update_of_ne (hn hk'), N_symm]
          exact he k hk'
        · rw [Function.update_self, Function.update_of_ne (hn hj')]
          exact he j hj'
        · rw [Function.update_of_ne (hn hk'), Function.update_of_ne (hn hj')]
          exact h j hj' k hk' hjk
      rw [ind_yes h', ind_yes h]
      exact sub_le_self _ (sum_nonneg nn)
  · rw [ind_no h]
    exact (sub_nonpos.mpr (sum_nonneg nn)).trans (ind_nn _)

theorem normal_step (A : ExceptionalLabels V) (s : Finset I) (i : I) (hi : i ∉ s) (h : ℝ) :
    (ℰ a, ind (normal A s a)) * (1 - s.card * h) -
      s.card * (ℰ x, |h_x A x - h|) ≤ ℰ a, ind (normal A (insert i s) a) := by
  rw [← refresh i (fun a => ind (normal A (insert i s) a))]
  have e : s.card * (ℰ x, |h_x A x - h|) =
      ℰ a : I → V, ∑ j ∈ s, |h_x A (a j) - h| := by
    rw [av_finset]
    simp only [one (f := fun x => |h_x A x - h|), sum_const, nsmul_eq_mul]
  rw [e, ← av_right, ← av_sub]
  refine av_le fun a => ?_
  by_cases ha : normal A s a
  · refine le_trans ?_ (av_le (extension_point A s a i hi))
    rw [av_sub, av_const, av_finset, ind_yes ha, one_mul]
    have b := sum_le_sum (s := s) fun j _ => show h_x A (a j) ≤ h + |h_x A (a j) - h| by
      linarith [le_abs_self (h_x A (a j) - h)]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at b
    unfold h_x at b ⊢
    linarith
  · rw [ind_no ha, zero_mul]
    exact (sub_nonpos.mpr (sum_nonneg fun _ _ => abs_nonneg _)).trans (av_nn fun _ => ind_nn _)

theorem normal_lower (A : ExceptionalLabels V) (s : Finset I)
    {n : ℕ} (hn : 0 < n) (hs : s.card ≤ n) :
    (n.descFactorial s.card : ℝ) / (n : ℝ)^s.card -
      s.card * (n : ℝ) * (ℰ x, |h_x A x - 1/n|) ≤ ℰ a, ind (normal A s a) := by
  induction s using Finset.induction_on with
  | empty =>
    have h (a : I → V) : normal A ∅ a := by simp [normal]
    simp [h, av_const]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    have hsn : (s.card : ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by omega)
    have hp : (0:ℝ) < n := by positivity
    have h0 : 0 ≤ 1 - s.card * (1 / (n : ℝ)) := by
      rw [mul_one_div]; exact sub_nonneg.mpr ((div_le_one hp).mpr hsn)
    have hu : 1 - s.card * (1 / (n : ℝ)) ≤ 1 := sub_le_self _ (by positivity)
    refine le_trans ?_ (normal_step A s i hi (1/n))
    have b := mul_le_mul_of_nonneg_right (ih (by omega)) h0
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ, Nat.cast_add,
      Nat.cast_one]
    have e : ((n:ℝ) - s.card) * n.descFactorial s.card / ((n:ℝ)^s.card * n) =
        (n.descFactorial s.card : ℝ) / (n : ℝ)^s.card * (1 - s.card * (1 / n : ℝ)) := by
      field_simp
    rw [e]
    have a0 : 0 ≤ (ℰ x, |h_x A x - 1/n|) := av_nn fun _ => abs_nonneg _
    linarith only [b, mul_le_mul_of_nonneg_right hsn a0,
      mul_le_mul_of_nonneg_left hu (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hp.le) a0)]
end Sampling

/-! ### The extraction error on an extended sample

The cost includes the conditional failure probability on three additional
vertices. Averaging over them first gives one estimate for both the plane
and the later comparison of edges.
-/

namespace Sampling
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
  {t : ℕ} {G : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition G A t)

def fault (x y z : V) :=
  (A.A x y ∧ A.A x z ∧ N_xy A y z) ∨ (A.A y z ∧ R.cross x y z) ∨ R.B x y z ∨ R.M x y z

def clean (a : I → V) :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬fault R (a i) (a j) (a k)

def miss (a : I → V) := ℰ b : Fin 3 → V, ind (¬clean R (Sum.elim a b))

def vertexCost (x : V) := |h_x A x - hStar t| + R.p_x x
def pairCost (x y : V) := ind (N_xy A x y) *
  (uMass (H_x A x ∩ H_x A y) + uMass (H_x A y \ R.Q x y))
def cost (a : I → V) :=
  (∑ i, vertexCost R (a i)) + (∑ i, ∑ j, pairCost R (a i) (a j)) + miss R a

def rate (s : ℕ) : ℝ := s + (s:ℝ)^2 * 2 + ((s:ℝ)+3)^3 * 3

theorem vertex_nn (x : V) : 0 ≤ vertexCost R x := add_nonneg (abs_nonneg _) (R.px_nn _)
theorem pair_nn (x y : V) : 0 ≤ pairCost R x y :=
  mul_nonneg (ind_nn _) (by unfold uMass; positivity)
omit [Fintype I] in
theorem miss_nn (a : I → V) : 0 ≤ miss R a := av_nn fun _ => ind_nn _
theorem cost_bounds (a : I → V) :
    0 ≤ cost R a ∧ (∀ i, vertexCost R (a i) ≤ cost R a) ∧
    (∀ i j, pairCost R (a i) (a j) ≤ cost R a) ∧ miss R a ≤ cost R a := by
  have v := fun (i : I) (_ : i ∈ univ) => vertex_nn R (a i)
  have p := fun (i : I) (j : I) (_ : j ∈ univ) => pair_nn R (a i) (a j)
  have z := fun (i : I) (_ : i ∈ univ) => sum_nonneg (p i)
  unfold cost
  have b := miss_nn R a
  have y := sum_nonneg z
  have x := sum_nonneg v
  refine ⟨by linarith, fun i => ?_, fun i j => ?_, by linarith⟩
  · linarith [single_le_sum v (mem_univ i)]
  · linarith [single_le_sum (p i) (mem_univ j), single_le_sum z (mem_univ i)]

theorem fault_bound :
    (ℰ x, ℰ y, ℰ z, ind (fault R x y z)) ≤ 3 * extractionError R := by
  have m : R.m ≤ 2 * p_err R := by
    rw [ResPartition.m, p_err, ← av_left]
    exact av_le fun x => by linarith [R.mp x, R.vx_nn x]
  refine le_trans (b := L_err A + D_err R + R.b + R.m) ?_ ?_
  · simp only [L_err, D_err, ResPartition.b, ResPartition.b_x, ResPartition.m,
      ResPartition.m_x, ← av_add]
    refine av_le fun x => av_le fun y => av_le fun z => ?_
    unfold fault
    have u (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
      by_cases h : p <;> simp [h, ind_nn]
    exact (u _ _).trans (by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl ((u _ _).trans (add_le_add le_rfl (u _ _))))
  · unfold extractionError
    linarith only [R.D_nn, ResPartition.L_nn A, R.bp, m,
      show 0 ≤ (ℰ x, |h_x A x - hStar t|) from av_nn fun _ => abs_nonneg _]

theorem ind_exists_le {J : Type*} [Fintype J] (p : J → Prop) :
    ind (∃ i, p i) ≤ ∑ i, ind (p i) := by
  have n (i : J) (_ : i ∈ univ) := ind_nn (p i)
  by_cases h : ∃ i, p i
  · rw [ind_yes h]
    obtain ⟨i,hi⟩ := h
    exact (ind_yes hi).symm.le.trans (single_le_sum n (mem_univ i))
  · rw [ind_no h]; exact sum_nonneg n

variable [Nonempty V] [DecidableEq I]
theorem unclean_bound :
    (ℰ a : I → V, ind (¬clean R a)) ≤ (Fintype.card I : ℝ)^3 * (3 * extractionError R) := by
  let p (a : I → V) (i j k : I) := i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ fault R (a i) (a j) (a k)
  have pt (a : I → V) : ind (¬clean R a) ≤ ∑ i, ∑ j, ∑ k, ind (p a i j k) := by
    have e : (¬clean R a) ↔ ∃ i j k, p a i j k := by simp [clean,p]
    rw [e]
    exact (ind_exists_le _).trans (sum_le_sum fun i _ =>
      (ind_exists_le _).trans (sum_le_sum fun j _ => ind_exists_le _))
  refine (av_le pt).trans ?_
  simp only [av_sum]
  have b (i j k : I) : (ℰ a, ind (p a i j k)) ≤ 3 * extractionError R := by
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · refine (av_le (fun a => ind_mono (show p a i j k → fault R (a i) (a j) (a k) from fun u => u.2.2.2))).trans ?_
      rw [three i j k h.1 h.2.1 h.2.2 (fun x y z => ind (fault R x y z))]
      exact fault_bound R
    · have e (a : I → V) : ¬p a i j k := fun u => h ⟨u.1,u.2.1,u.2.2.1⟩
      simp only [ind_no (e _), av_const]
      exact mul_nonneg (by norm_num) (extractionError_nn R)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => b i j k).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem cost_bound (diag : ∀ x, A.A x x = true) :
    (ℰ a : I → V, cost R a) ≤ rate (Fintype.card I) * extractionError R := by
  have m : (ℰ a : I → V, miss R a) ≤ ((Fintype.card I:ℝ)+3)^3 * (3 * extractionError R) := by
    have e := reindex (Equiv.sumArrowEquivProdArrow I (Fin 3) V).symm
      (fun a => ind (¬clean R a))
    rw [av_prod] at e
    have b := unclean_bound (I := I ⊕ Fin 3) R
    rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at b
    exact e.le.trans b
  have h := av_nn (fun x => abs_nonneg (h_x A x - hStar t))
  have v (i : I) : (ℰ a : I → V, vertexCost R (a i)) ≤ extractionError R := by
    rw [one i (vertexCost R)]
    change (ℰ x, |h_x A x - hStar t| + R.p_x x) ≤ _
    rw [av_add]
    unfold extractionError p_err
    linarith only [R.D_nn, ResPartition.L_nn A]
  have b (i j : I) : (ℰ a : I → V, pairCost R (a i) (a j)) ≤ 2 * extractionError R := by
    by_cases hi : i = j
    · subst j
      simp only [pairCost, N_xy, diag, not_true_eq_false, ind_no (show ¬False from id),
        zero_mul, av_const]
      exact mul_nonneg (by norm_num) (extractionError_nn R)
    rw [two i j hi (pairCost R)]
    simp only [pairCost, mul_add, av_add, normal_intersection_identity, normal_difference_identity]
    unfold extractionError
    linarith only [R.p_nn, R.D_nn, h]
  simp only [cost, av_add, av_sum]
  refine (add_le_add (add_le_add (sum_le_sum fun i _ => v i)
    (sum_le_sum fun i _ => sum_le_sum fun j _ => b i j)) m).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, rate]
  ring
end Sampling

namespace Sampling

def prob (s : ℕ) : ℝ := s.factorial / (s : ℝ)^s
def coeff (s : ℕ) : ℝ := (rate s + 1) * 4 / prob s
def scale (s : ℕ) : ℝ :=
  min (1/2) (min (1 / (1 + coeff s)) (min (prob s / (4*((s:ℝ)^2 + 1)))
    (1 / (4*((s:ℝ)+1)^2*(s:ℝ)))))
def threshold (s : ℕ) := scale s ^ 4
/-- The nonnegative fourth root, including the exact zero-error case. -/
def tol (e : ℝ) := Real.sqrt (Real.sqrt e)

theorem prob_pos {s : ℕ} (hs : 0 < s) : 0 < prob s := by
  have := Nat.factorial_pos s
  unfold prob
  positivity
theorem coeff_pos {s : ℕ} (hs : 0 < s) : 0 < coeff s := by
  have := prob_pos hs
  unfold coeff rate
  positivity
theorem threshold_pos {s : ℕ} (hs : 0 < s) : 0 < threshold s := by
  have := prob_pos hs
  have := coeff_pos hs
  unfold threshold scale
  positivity

theorem small {s : ℕ} (hs : 0 < s) {e : ℝ} (he : 0 ≤ e) (h : e < threshold s) :
    tol e < 1 ∧ coeff s * e ≤ tol e ^ 2 ∧
    (s:ℝ) * s * e ≤ prob s / 4 ∧ 2 * tol e * ((s:ℝ)+1)^2 < 1 / (s:ℝ) := by
  have hp := prob_pos hs
  have hc := coeff_pos hs
  have hd : 0 ≤ tol e := Real.sqrt_nonneg _
  have eq : tol e ^ 4 = e := by
    unfold tol
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt he]
  have lt : tol e < scale s := by
    by_contra! hn
    exact h.not_ge ((pow_le_pow_left₀ (by unfold scale; positivity) hn 4).trans_eq eq)
  simp only [scale, lt_min_iff] at lt
  have c := (lt_div_iff₀ (by positivity)).mp lt.2.1
  have b := (lt_div_iff₀ (by positivity)).mp lt.2.2.1
  have a := (lt_div_iff₀ (by positivity)).mp lt.2.2.2
  have d1 : tol e < 1 := by linarith [lt.1]
  have d2 : tol e ^ 2 ≤ tol e := by nlinarith
  have d4 : e ≤ tol e := by nlinarith [pow_le_pow_left₀ (sq_nonneg _) d2 2]
  refine ⟨d1, ?_, ?_, (lt_div_iff₀ (by positivity)).mpr (by linarith only [a])⟩
  · have u : coeff s * tol e ^ 2 ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left d2 hc.le]
    linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (tol e)), congrArg (coeff s * ·) eq]
  · linarith [mul_le_mul_of_nonneg_left d4 (sq_nonneg (s:ℝ))]

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
  {G : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition G A t)
local notation "X" => Fin (sParam t)

def efficient (a : X → V) :=
  normal A univ a ∧ cost R a ≤ coeff (sParam t) * extractionError R

theorem efficient_mass [Nonempty V] (diag : ∀ x, A.A x x = true)
    (h : extractionError R < threshold (sParam t)) :
    prob (sParam t) / 2 ≤ ℰ a, ind (efficient R a) := by
  let s := sParam t
  have hs : 0 < s := Nat.succ_pos _
  have hp := prob_pos hs
  have hc := coeff_pos hs
  have he := extractionError_nn R
  have hm := normal_lower (I := X) A univ hs (by simp [s])
  rw [card_univ, Fintype.card_fin, Nat.descFactorial_self] at hm
  have hh : (ℰ x, |h_x A x - hStar t|) ≤ extractionError R := by
    unfold extractionError
    linarith only [R.D_nn, R.p_nn, ResPartition.L_nn A]
  have b : prob s - prob s / 4 ≤ ℰ a : X → V, ind (normal A univ a) := by
    refine le_trans (sub_le_sub_left ((mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (s:ℝ)*s by positivity)).trans (small hs he h).2.2.1) _) hm
  have m := cost_bound (I := X) R diag
  rw [Fintype.card_fin] at m
  have pos (a : X → V) := (cost_bounds R a).1
  by_cases h0 : extractionError R = 0
  · have zero (a : X → V) : cost R a = 0 := by
      rw [h0, mul_zero, av, div_le_iff₀ (by positivity), zero_mul] at m
      exact le_antisymm ((single_le_sum (fun i _ => pos i) (mem_univ a)).trans m) (pos a)
    simp only [efficient,zero,h0,mul_zero,le_refl,and_true]
    linarith
  have p := mul_pos hc (lt_of_le_of_ne he (Ne.symm h0))
  have aux (a : X → V) : (ind (normal A univ a) - ind (efficient R a)) *
      (coeff s * extractionError R) ≤ cost R a := by
    by_cases ha : normal A univ a
    · rw [ind_yes ha]
      by_cases hl : cost R a ≤ coeff s * extractionError R
      · rw [ind_yes (show efficient R a from ⟨ha,hl⟩), sub_self, zero_mul]; exact pos _
      exact le_trans (mul_le_of_le_one_left p.le (sub_le_self _ (ind_nn _))) (le_of_not_ge hl)
    · rw [ind_no ha]
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ind_nn _)) p.le).trans (pos _)
  have a := (av_le aux).trans m
  rw [av_right, av_sub] at a
  have c : prob s / 4 * coeff s = rate s + 1 := by unfold coeff; field_simp
  have l : (ℰ a : X → V, ind (normal A univ a)) - (ℰ a, ind (efficient R a)) ≤ prob s / 4 := by
    apply le_of_mul_le_mul_right _ p
    rw [← mul_assoc (prob s / 4), c]
    exact a.trans (mul_le_mul_of_nonneg_right (by change rate s ≤ rate s + 1; linarith) he)
  change prob s / 2 ≤ _
  linarith only [b,l]

structure Successful (d : ℝ) (a : X → V) : Prop where
  norm : ∀ i j, i ≠ j → N_xy A (a i) (a j)
  size : ∀ i, |h_x A (a i) - hStar t| ≤ 2*d
  part : ∀ i j, |partMass (R.part_x (a i)) j - ((t-1 : ℕ):ℝ) / sParam t| ≤ 2*d
  inter : ∀ i j, i ≠ j → uMass (H_x A (a i) ∩ H_x A (a j)) ≤ 2*d
  outside : ∀ i j, i ≠ j → uMass (H_x A (a j) \ R.Q (a i) (a j)) ≤ 2*d
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    M3 G (a i) (a j) (a k) = ind (R.C_x (a i) (a j) (a k))

theorem clean_compare {I : Type*} {a : I → V} (ha : clean R a)
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (n : N_xy A (a i) (a j)) (m : N_xy A (a i) (a k)) :
    M3 G (a i) (a j) (a k) = ind (R.C_x (a i) (a j) (a k)) := by
  have h := ha i j k ij ik jk
  rw [m_ind]
  apply congrArg ind
  exact propext ⟨fun e => Classical.byContradiction fun c => h (.inr (.inr (.inr ⟨n,m,c,e⟩))),
    fun c e => h (.inr (.inr (.inl ⟨c,e⟩)))⟩

theorem efficient_success [Nonempty V] (ht : 3 ≤ t)
    (h : extractionError R < threshold (sParam t)) {a : X → V} (ha : efficient R a) :
    Successful R (tol (extractionError R)) a := by
  let d := tol (extractionError R)
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have s := small (show 0 < sParam t from Nat.succ_pos _) (extractionError_nn R) h
  have d1 : d < 1 := s.1
  have u : cost R a ≤ d^2 := ha.2.trans s.2.1
  have w : cost R a ≤ d := u.trans (by nlinarith)
  obtain ⟨_,v,p,m⟩ := cost_bounds R a
  have norm (i j : X) (ne : i ≠ j) := ha.1 i (mem_univ _) j (mem_univ _) ne
  have pair (i j : X) (ne : i ≠ j) := (p i j).trans w
  have pp (i j : X) (ne : i ≠ j) := pair i j ne
  replace pair (i j : X) (ne : i ≠ j) : uMass (H_x A (a i) ∩ H_x A (a j)) +
      uMass (H_x A (a j) \ R.Q (a i) (a j)) ≤ d := by
    simpa only [pairCost, ind_yes (norm i j ne), one_mul] using pp i j ne
  unfold vertexCost at v
  have hh (i : X) : |h_x A (a i) - hStar t| ≤ d := by linarith [v i, R.px_nn (a i)]
  change Successful R d a
  refine ⟨norm,fun i => by linarith [hh i],?_,?_,?_,?_⟩
  · intro i j
    have e : aParam t * uStar t = ((t-1 : ℕ):ℝ) / sParam t := by
      unfold aParam uStar hStar
      have ht' : (0:ℝ) < t := by positivity
      rw [cast_sParam ht, Nat.cast_sub (by omega), Nat.cast_one]
      have b : (0:ℝ) < (t:ℝ)^2-t+1 := by nlinarith
      rw [one_sub_div b.ne']
      field_simp [b.ne']
      ring
    have z := single_le_sum (s := univ) (f := fun l =>
      (partMass (R.part_x (a i)) l - aParam t * uMass (U_x A (a i)))^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    have y := z.trans ((le_add_of_nonneg_left (R.bx_nn (a i))).trans (R.bv (a i)))
    rw [← u_mass, u_eq] at y
    have b : 0 ≤ aParam t ∧ aParam t ≤ 1 := by
      unfold aParam
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega)) |>.trans (by norm_num)⟩
    have k := mul_le_mul_of_nonneg_left (hh i) b.1
    have l := k.trans (mul_le_of_le_one_left d0 b.2)
    rw [← abs_of_nonneg b.1, ← abs_mul] at l
    rw [← e]
    unfold uStar
    rw [abs_le] at l ⊢
    have r := (le_add_of_nonneg_left (abs_nonneg _)).trans ((v i).trans u)
    have z' := y.trans r
    constructor <;> nlinarith only [l.1,l.2,z', d0]
  · intro i j ne
    have a' := pair i j ne
    exact (le_add_of_nonneg_right (by unfold uMass; positivity)).trans (a'.trans (by linarith))
  · intro i j ne
    have a' := pair i j ne
    exact (le_add_of_nonneg_left (by unfold uMass; positivity)).trans (a'.trans (by linarith))
  · have ca : clean R a := by
      by_contra hc
      have fail (b : Fin 3 → V) : ¬clean R (Sum.elim a b) := by
        intro h'
        exact hc fun i j k ij ik jk => h' (.inl i) (.inl j) (.inl k)
          (by simpa) (by simpa) (by simpa)
      simp only [miss, ind_yes (fail _), av_const] at m
      linarith
    exact fun i j k ij ik jk => clean_compare R ca ij ik jk (norm i j ij) (norm i k ik)
end Sampling

/-! ### Incidence on the sampled points

Assign each vertex to a representative whose exceptional set contains it,
whenever possible. The overlap loss gives a lower bound on the mass assigned
to each representative. This bounds the number of representatives in a part
without an inclusion-exclusion expansion.
-/

namespace Sampling
variable {V I : Type*} [Fintype V] [DecidableEq V] {A : ExceptionalLabels V}
  {t : ℕ} {G : RGraph 3 V} {R : ResPartition G A t}
local notation "X" => Fin (sParam t)

def loss (A : ExceptionalLabels V) (a : I → V) (f : V → I) (i : I) :=
  ℰ x, ind (A.A (a i) x ∧ f x ≠ i)

theorem assign [Fintype I] [Nonempty I] (a : I → V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, i ≠ j → uMass (H_x A (a i) ∩ H_x A (a j)) ≤ b) :
    ∃ f : V → I, ∀ i, loss A a f i ≤ (Fintype.card I : ℝ) * b := by
  let f (x : V) := if e : ∃ j, A.A (a j) x = true then e.choose else Classical.arbitrary I
  refine ⟨f,fun i => ?_⟩
  let p (x : V) (j : I) := i ≠ j ∧ A.A (a i) x ∧ A.A (a j) x
  have u (x : V) : ind (A.A (a i) x ∧ f x ≠ i) ≤ ∑ j, ind (p x j) := by
    refine le_trans (ind_mono ?_) (ind_exists_le _)
    rintro ⟨e,n⟩
    have ex : ∃ j, A.A (a j) x = true := ⟨_,e⟩
    exact ⟨f x,Ne.symm n,e,by simp only [f,dite_eq_left ex]; exact ex.choose_spec⟩
  refine (av_le u).trans ?_
  rw [av_sum]
  have r (j : I) (_ : j ∈ univ) : (ℰ x, ind (p x j)) ≤ b := by
    by_cases ij : i = j
    · subst j
      have ne : ∀ x, ¬ p x i := fun _ h => h.1 rfl
      simp only [ind_no (ne _), av, sum_const_zero, zero_div]; exact hb
    rw [ind_av]
    convert h i j ij using 2
    ext x
    simp [H_x,p,ij]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum r

def cell (R : ResPartition G A t) (a : X → V) (i : X) (j : Fin t) :=
  univ.filter fun k => R.part_x (a i) (a k) = some j

variable {d : ℝ}
theorem cell_bound {a : Fin (sParam t) → V} (ha : Successful R d a) (diag : ∀ x, A.A x x = true)
    (hd : 0 ≤ d) (tiny : 2*d*((sParam t:ℝ)+1)^2 < hStar t) (i : X) (j : Fin t) :
    (cell R a i j).card ≤ t-1 := by
  have : Nonempty X := ⟨i⟩
  obtain ⟨f,hf⟩ := Sampling.assign a (by positivity : 0 ≤ 2*d) ha.inter
  let S := cell R a i j
  let p (x : V) := R.part_x (a i) x = some j
  let g (k : X) (x : V) := ind (f x = k ∧ p x)
  have lower (k : X) (hk : k ∈ S) :
      hStar t - 2*d - sParam t * (2*d) - 2*d ≤ av (g k) := by
    have e := (mem_filter.mp hk).2
    have n := (R.supp_iff (a i) (a k)).mp ⟨j,e⟩
    have ne : i ≠ k := by rintro rfl; exact n (diag _)
    have l := hf k
    rw [Fintype.card_fin] at l
    have outside := ha.outside i k ne
    have eq : H_x A (a k) \ R.Q (a i) (a k) =
        univ.filter fun x => A.A (a k) x ∧ ¬p x := by
      ext; simp [H_x, ResPartition.Q, R.same, n, e, p]
    rw [eq, ← ind_av] at outside
    have u : h_x A (a k) ≤ av (g k) + loss A a f k +
        (ℰ x, ind (A.A (a k) x ∧ ¬p x)) := by
      unfold h_x loss
      rw [← av_add, ← av_add]
      refine av_le fun x => ?_
      by_cases h : A.A (a k) x <;> by_cases e : f x = k <;> by_cases b : p x <;>
        simp [g,h,e,b]
    linarith only [u, l, outside, (abs_le.mp (ha.size k)).1]
  have up : (∑ k ∈ S, av (g k)) ≤ partMass (R.part_x (a i)) j := by
    rw [← av_finset S (fun x k => g k x)]
    change _ ≤ uMass (univ.filter p)
    rw [← ind_av]
    refine av_le fun x => ?_
    by_cases h : f x ∈ S
    · rw [sum_eq_single_of_mem _ h (fun k _ ne => by simp [g, Ne.symm ne])]
      simp [g]
    · rw [sum_eq_zero (fun k hk => by simp [g,ne_of_mem_of_not_mem hk h |>.symm])]
      exact ind_nn _
  have u := (sum_le_sum lower).trans up
  rw [sum_const, nsmul_eq_mul] at u
  have hs : (S.card : ℝ) ≤ sParam t := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  have v := (abs_le.mp (ha.part i j)).2
  by_contra! hn
  have b : ((t-1:ℕ):ℝ) + 1 ≤ S.card := by exact_mod_cast hn
  have h0 : 0 ≤ hStar t := by unfold hStar; positivity
  rw [← mul_one_div] at v
  change partMass _ _ - _ * hStar t ≤ _ at v
  linarith only [u,v,tiny,mul_le_mul_of_nonneg_right b h0,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*d*((sParam t : ℝ)+2) by positivity)]

theorem cell_card {a : Fin (sParam t) → V} (ha : Successful R d a) (diag : ∀ x, A.A x x = true)
    (hd : 0 ≤ d) (tiny : 2*d*((sParam t:ℝ)+1)^2 < hStar t) (i : X) (j : Fin t) :
    (cell R a i j).card = t-1 := by
  have eq : ∑ k, (cell R a i k).card = ∑ _ : Fin t, (t-1) := by
    have s := sum_card_fiberwise_eq_card_filter (univ : Finset X)
      (univ.image (@some (Fin t))) (fun k => R.part_x (a i) (a k))
    rw [sum_image (Option.some_injective _).injOn] at s
    have e : univ.filter (fun k : X => R.part_x (a i) (a k) ∈ univ.image (@some (Fin t))) =
        univ.erase i := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true]
      constructor
      · rintro ⟨l,h⟩ rfl
        exact (R.supp_iff ..).mp ⟨l,h.symm⟩ (diag _)
      · intro ne
        obtain ⟨l,h⟩ := (R.supp_iff ..).mpr (ha.norm i k ne.symm)
        exact ⟨l,h.symm⟩
    rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at s
    refine s.trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sParam, Nat.add_sub_cancel]
    conv => rhs; lhs; rw [show t = (t-1)+1 by have := R.ht; omega]
    ring
  have b := cell_bound ha diag hd tiny i
  exact (b j).eq_or_lt.resolve_right fun lt =>
    (sum_lt_sum (fun k _ => b k) ⟨j,mem_univ _,lt⟩).ne eq
end Sampling

namespace Sampling
variable {V : Type*} [Fintype V] [DecidableEq V] {A : ExceptionalLabels V}
  {t : ℕ} {G : RGraph 3 V} {R : ResPartition G A t} {d : ℝ}
local notation "X" => Fin (sParam t)
variable {a : Fin (sParam t) → V}

def line (G : RGraph 3 V) (a : X → V) (i j : X) :=
  univ.filter fun k => M3 G (a i) (a j) (a k) = 1

theorem line_sym (G : RGraph 3 V) (a : X → V) (i j : X) : line G a i j = line G a j i := by
  ext k
  unfold line
  rw [mem_filter,mem_filter,M3,M3,I3_symm G (a i) (a j)]

theorem left_line (G : RGraph 3 V) (a : X → V) (i j : X) : i ∈ line G a i j := by
  simp [line,m_iff,I3Prop]

theorem mem_line (ha : Successful R d a) {i j : X} (ne : i ≠ j) (k : X) :
    k ∈ line G a i j ↔ k = i ∨ R.part_x (a i) (a k) = R.part_x (a i) (a j) := by
  by_cases h : i = k
  · subst k; simp [left_line]
  by_cases u : j = k
  · subst k; rw [line_sym]; simp [left_line]
  simp [line, ha.triple i j k ne h u, R.same, ha.norm i j ne, ind, Ne.symm h]

theorem line_same (ha : Successful R d a) {i j k : X}
    (ij : i ≠ j) (ik : i ≠ k) (hk : k ∈ line G a i j) : line G a i k = line G a i j := by
  ext z
  rw [mem_line ha ik, mem_line ha ij, ((mem_line ha ij k).mp hk).resolve_left ik.symm]

theorem line_unique (ha : Successful R d a) {i j u v : X}
    (ij : i ≠ j) (uv : u ≠ v) (hu : u ∈ line G a i j) (hv : v ∈ line G a i j) :
    line G a u v = line G a i j := by
  by_cases e : i = u
  · subst u; exact line_same ha ij uv hv
  have h := line_same ha ij e hu
  rw [← h, line_sym G a i u] at hv ⊢
  exact line_same ha (Ne.symm e) uv hv

theorem plane_of_success (ht : 3 ≤ t) (ha : Successful R d a) (diag : ∀ x, A.A x x = true)
    (hd : 0 ≤ d) (tiny : 2*d*((sParam t:ℝ)+1)^2 < hStar t) :
    Nonempty (ProjectivePlane (t-1)) ∧ ∃ P : ProjectivePlane (t-1),
      ∀ i j k, I3 G (a i) (a j) (a k) =
        I3 (planeHypergraph (t := t) P) i j k := by
  let B := univ.filter fun L : Finset X => ∃ i j, i ≠ j ∧ L = line G a i j
  have mem (L : Finset X) : L ∈ B ↔ ∃ i j, i ≠ j ∧ L = line G a i j := by simp [B]
  have hc (L : Finset X) (hL : L ∈ B) : L.card = (t-1)+1 := by
    obtain ⟨i,j,ij,rfl⟩ := (mem L).mp hL
    obtain ⟨l,hl⟩ := (R.supp_iff ..).mpr (ha.norm i j ij)
    have e : line G a i j = insert i (cell R a i l) := by
      ext k
      rw [mem_line ha ij,hl]; simp [cell]
    have hi : i ∉ cell R a i l := fun h =>
      (R.supp_iff ..).mp ⟨l,(mem_filter.mp h).2⟩ (diag _)
    rw [e,card_insert_of_notMem hi,cell_card ha diag hd tiny]
  have hu (i j : X) (ne : i ≠ j) : ∃! L ∈ B, i ∈ L ∧ j ∈ L := by
    refine ⟨line G a i j, ⟨(mem _).mpr ⟨_,_,ne,rfl⟩,left_line ..,?_⟩,?_⟩
    · rw [line_sym]; exact left_line ..
    · rintro L ⟨hL,hi,hj⟩
      obtain ⟨u,v,e,rfl⟩ := (mem _).mp hL
      exact (line_unique ha e ne hi hj).symm
  have hi (L : Finset X) (hL : L ∈ B) (M : Finset X) (hM : M ∈ B) (ne : L ≠ M) :
      (L ∩ M).card = 1 := by
    have dis (x : X) (hx : x ∈ L) (hx' : x ∈ M) (y : X) (hy : y ∈ L) (hy' : y ∈ M) :
        x = y := by
      by_contra xy
      exact ne ((hu x y xy).unique ⟨hL,hx,hy⟩ ⟨hM,hx',hy'⟩)
    refine le_antisymm (card_le_one.mpr fun x hx y hy =>
      dis x (mem_inter.mp hx).1 (mem_inter.mp hx).2 y (mem_inter.mp hy).1 (mem_inter.mp hy).2)
      (card_pos.mpr ?_)
    by_contra hem
    have nm (x : X) (h : x ∈ L) : x ∉ M := fun k => hem ⟨x,mem_inter.mpr ⟨h,k⟩⟩
    obtain ⟨i,j,ij,rfl⟩ := (mem _).mp hL
    have ni := nm i (left_line ..)
    have nj := nm j (by rw [line_sym]; exact left_line ..)
    let f (x : X) := R.part_x (a i) (a x)
    have map : Set.MapsTo f (↑(insert j M : Finset X)) (↑(univ.image (@some (Fin t)))) := by
      intro k hk
      have u : i ≠ k := by rintro rfl; exact ni ((mem_insert.mp hk).resolve_left ij)
      obtain ⟨l,hl⟩ := (R.supp_iff ..).mpr (ha.norm i k u)
      exact mem_image.mpr ⟨l,mem_univ _,hl.symm⟩
    have lt : (univ.image (@some (Fin t))).card < (insert j M).card := by
      rw [card_insert_of_notMem nj,hc M hM,card_image_of_injective _ (Option.some_injective _),
        card_univ,Fintype.card_fin]
      omega
    obtain ⟨u,hu',v,hv',uv,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt map
    have no (k : X) (hk : k ∈ M) (e : f k = f j) : False :=
      nm k ((mem_line ha ij k).mpr (.inr e)) hk
    rcases mem_insert.mp hu' with rfl | hU <;> rcases mem_insert.mp hv' with rfl | hV
    · contradiction
    · exact no _ hV eq.symm
    · exact no _ hU eq
    · have iu : i ≠ u := by rintro rfl; contradiction
      have lv := (mem_line ha iu v).mpr (.inr eq.symm)
      have e : line G a i u = M := (hu u v uv).unique
        ⟨(mem _).mpr ⟨_,_,iu,rfl⟩,by rw [line_sym]; exact left_line ..,lv⟩ ⟨hM,hU,hV⟩
      exact ni (e ▸ left_line G a i u)
  have hq : 2 ≤ t - 1 := by omega
  let P : ProjectivePlane (t-1) := ⟨hq,B,hc,hu,hi⟩
  refine ⟨⟨ProjectivePlane.ofIncidence hq (Fintype.card_fin _) B hc hu hi⟩,P,?_⟩
  intro i j k
  rw [i_ind,i_ind]
  apply congrArg ind
  apply propext
  constructor
  · intro e
    have ij := ne_of_apply_ne a e.1
    have ik := ne_of_apply_ne a e.2.1
    have jk := ne_of_apply_ne a e.2.2.1
    refine ⟨ij,ik,jk,(mem_planeHypergraph P).mpr ⟨card_triple_eq_three_iff.mpr ⟨ij,ik,jk⟩,?_⟩⟩
    intro L hL sub
    obtain ⟨u,v,uv,rfl⟩ := (mem L).mp hL
    have l := line_unique ha uv ij (sub (by simp)) (sub (by simp))
    have m : k ∈ line G a i j := l.symm ▸ sub (by simp)
    exact (m_iff ..).mp (mem_filter.mp m).2 e
  · rintro ⟨ij,ik,jk,e⟩
    by_contra h
    apply ((mem_planeHypergraph P).mp e).2 (line G a i j) ((mem _).mpr ⟨_,_,ij,rfl⟩)
    have hj : j ∈ line G a i j := by rw [line_sym]; exact left_line ..
    have hk : k ∈ line G a i j := mem_filter.mpr ⟨mem_univ _,(m_iff ..).mpr h⟩
    simp [insert_subset_iff,left_line,hj,hk]
end Sampling

namespace Sampling

def editCoeff (s : ℕ) := (1 + 9 * (s:ℝ) * (s+1)) * coeff s

theorem editCoeff_pos {s : ℕ} (hs : 0 < s) : 0 < editCoeff s :=
  mul_pos (by positivity) (coeff_pos hs)

theorem obtain_efficient {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {t : ℕ} {G : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition G A t)
    (diag : ∀ x, A.A x x = true) (h : extractionError R < threshold (sParam t)) :
    ∃ a, efficient R a := by
  by_contra! no
  have b := efficient_mass R diag h
  simp only [ind_no (no _),av_const] at b
  linarith [prob_pos (show 0 < sParam t from Nat.succ_pos _)]
end Sampling

section ExtractionTheorem
open Sampling
variable {t : ℕ}

/-- Finite extraction with an explicit threshold and an explicit lower bound on the
fraction of successful tuples. The plane's labels agree with the tuple indices. -/
theorem extract_plane_finite (ht : 3 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      {G : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition G A t),
      (∀ x, A.A x x = true) → extractionError R < ε₀ →
      let good := Successful R (tol (extractionError R))
      0 < (sParam t).factorial / (2 * (sParam t : ℝ) ^ sParam t) ∧
      (sParam t).factorial / (2 * (sParam t : ℝ) ^ sParam t) ≤ (ℰ a, ind (good a)) ∧
      (∀ a, good a → ∃ P : ProjectivePlane (t-1), ∀ i j k,
        I3 G (a i) (a j) (a k) = I3 (planeHypergraph (t := t) P) i j k) ∧
      Nonempty (ProjectivePlane (t-1)) := by
  have hs : 0 < sParam t := Nat.succ_pos _
  refine ⟨threshold _,threshold_pos hs,?_⟩
  intro V _ _ _ G A R diag h good
  have p : (sParam t).factorial / (2 * (sParam t : ℝ) ^ sParam t) = prob (sParam t) / 2 := by
    unfold prob; ring
  have build (a) (ha : good a) := plane_of_success ht ha diag (Real.sqrt_nonneg _)
    (small hs (extractionError_nn R) h).2.2.2
  obtain ⟨a,ha⟩ := obtain_efficient R diag h
  rw [p]
  exact ⟨half_pos (prob_pos hs), (efficient_mass R diag h).trans
    (av_le fun _ => ind_mono (efficient_success R ht h)), fun b hb => (build b hb).2,
    (build a (efficient_success R ht h ha)).1⟩

theorem extract_nonempty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition G A t) (ht : 3 ≤ t)
    (diag : ∀ x, A.A x x = true) (h : extractionError R < threshold (sParam t)) :
    Nonempty (ProjectivePlane (t-1)) := by
  obtain ⟨a,ha⟩ := obtain_efficient R diag h
  exact (plane_of_success ht (efficient_success R ht h ha) diag (Real.sqrt_nonneg _)
    (small (Nat.succ_pos _) (extractionError_nn R) h).2.2.2).1
end ExtractionTheorem

/-! ### Ordinary density and pruning
-/

namespace Pruning
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

def tripleCount (G : RGraph 3 V) (S : Finset V) :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, I3 G x y z

def rowCount (G : RGraph 3 V) (S : Finset V) (x : V) :=
  ∑ y ∈ S, ∑ z ∈ S, I3 G x y z

theorem restricted_density (G : RGraph 3 V) (S : Finset V) :
    dbar (pullGraph G (Subtype.val : S → V)) = tripleCount G S / (S.card : ℝ)^3 := by
  simp only [dbar_eq_sum,tripleCount,I3_pullGraph,Fintype.card_coe,← S.sum_coe_sort]

theorem restricted_degree (G : RGraph 3 V) (S : Finset V) (x : S) :
    dx (pullGraph G (Subtype.val : S → V)) x = rowCount G S x / (S.card : ℝ)^2 := by
  simp only [dx,rowCount,I3_pullGraph,Fintype.card_coe,← S.sum_coe_sort]

theorem erase_count (G : RGraph 3 V) {S : Finset V} {x : V} (hx : x ∈ S) :
    tripleCount G S = tripleCount G (S.erase x) + 3 * rowCount G S x := by
  have h (f : V → ℝ) : (∑ i ∈ S, f i) = (∑ i ∈ S.erase x, f i) + f x :=
    (sum_erase_add _ _ hx).symm
  have h₁ (y : V) : I3 G x y x = 0 := by simp [I3,I3Prop]
  have h₂ (y : V) : I3 G x x y = 0 := by simp [I3,I3Prop]
  have h₃ (y : V) : I3 G y x x = 0 := by simp [I3,I3Prop]
  simp only [tripleCount, rowCount, h, h₁, h₂, h₃, add_zero, sum_const_zero,
    sum_add_distrib]
  simp_rw [I3_symm G _ x, ← irot G x]
  ring

theorem restricted_upper (ht : 32 ≤ t) (hG : IsDaisyFree 3 t G) (S : Finset V) :
    tripleCount G S ≤ rhoStar t * (S.card : ℝ)^3 := by
  by_cases hs : S.Nonempty
  · let : Nonempty ↥S := by obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,hx⟩⟩
    have e := ordered_density_le_pi3 (show 2 ≤ t by omega)
      (pullGraph_daisyFree (by omega) hG (Subtype.val : S → V))
    rw [← dbar_eq_ordered_density, restricted_density] at e
    have z := card_pos.mpr hs
    exact (div_le_iff₀ (by positivity)).mp (e.trans (theorem_A_upper ht).2)
  · simp [not_nonempty_iff_eq_empty.mp hs,tripleCount]

def potential (G : RGraph 3 V) (t : ℕ) (a : ℝ) (S : Finset V) :=
  tripleCount G S - (rhoStar t - a) * (S.card : ℝ)^3

theorem dense_of_max (ht : 32 ≤ t) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/10^8)
    {S : Finset V} (hs : (5*10^7 : ℝ) ≤ S.card)
    (hm : ∀ T : Finset V, potential G t a T ≤ potential G t a S) :
    Dense (pullGraph G (Subtype.val : S → V)) t := by
  intro x
  have hc : 1 ≤ S.card := card_pos.mpr ⟨x.1,x.2⟩
  have h := hm (S.erase x.1)
  unfold potential at h
  rw [card_erase_of_mem x.2, Nat.cast_sub hc, Nat.cast_one, erase_count G x.2] at h
  have hr : rhoStar t ≤ 1 := by
    unfold rhoStar sParam
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) (t-1)]
  have u : rhoStar t - 1/10^7 ≤ dx (pullGraph G (Subtype.val : S → V)) x := by
    rw [restricted_degree,le_div_iff₀ (by positivity)]
    have hn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith only [h, mul_le_mul_of_nonneg_right hb (sq_nonneg (S.card : ℝ)),
      mul_le_mul_of_nonneg_right (show rhoStar t - a ≤ 1 by linarith only [hr,ha])
        (show 0 ≤ (S.card : ℝ) - 1/3 by linarith only [hs]),
      mul_le_mul_of_nonneg_right hs hn,hn]
  linarith only [u,one_sub_a_sub_rhoStar_lt_two_a2 (by omega : 3 ≤ t)]

end Pruning

namespace Pruning
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

theorem prune_dense (ht : 32 ≤ t) (hG : IsDaisyFree 3 t G)
    {a d : ℝ} (ha : 0 < a) (hb : a ≤ 1/10^8) (hd : d ≤ 1/2)
    (hn : 10^8 ≤ Fintype.card V) (hg : rhoStar t - a*d ≤ dbar G) :
    ∃ S : Finset V, S.Nonempty ∧
      ((Fintype.card V : ℝ) - S.card ≤ d * Fintype.card V) ∧
      Dense (pullGraph G (Subtype.val : S → V)) t ∧
      rhoStar t - a ≤ dbar (pullGraph G (Subtype.val : S → V)) := by
  have hn' : (10^8:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0:ℝ) < Fintype.card V := by linarith only [hn']
  obtain ⟨S,_,hm⟩ := exists_max_image univ (potential G t a) univ_nonempty
  have hmax (T) := hm T (mem_univ _)
  have l : a * (1-d) * (Fintype.card V : ℝ)^3 ≤ potential G t a S := by
    refine le_trans ?_ (hmax univ)
    rw [potential,card_univ,tripleCount]
    rw [dbar_eq_sum, le_div_iff₀ (by positivity)] at hg
    linarith only [hg]
  have u : potential G t a S ≤ a * (S.card : ℝ)^3 := by
    unfold potential
    linarith only [restricted_upper ht hG S]
  have hsize : (Fintype.card V : ℝ) - S.card ≤ d * Fintype.card V := by
    have e : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    have f := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) S.card) e 2
    apply le_of_mul_le_mul_left _ (mul_pos ha (pow_pos hp 2))
    linarith only [l,u,mul_le_mul_of_nonneg_left f
      (show 0 ≤ a * S.card by positivity)]
  have hs : (5*10^7:ℝ) ≤ S.card := by
    linarith only [hsize,hn',mul_le_mul_of_nonneg_right hd hp.le]
  have ps : (0:ℝ) < S.card := by linarith only [hs]
  refine ⟨S,card_pos.mp (by exact_mod_cast ps),hsize,dense_of_max ht ha hb hs hmax,?_⟩
  rw [restricted_density,le_div_iff₀ (by positivity)]
  have pos : 0 < 1-d := by linarith only [hd]
  exact sub_nonneg.mp ((by positivity : 0 ≤ a * (1-d) * (Fintype.card V : ℝ)^3).trans l)

theorem extraction_dense [Nonempty V] (ht : 32 ≤ t) (hG : IsDaisyFree 3 t G)
    (hg : Dense G t) {δ a : ℝ} (hd : 0 < δ) (ha : 0 < a)
    (h₁ : a ≤ δ/10^6) (h₂ : a ≤ δ^2/10^6) (h₃ : rhoStar t - a ≤ dbar G) :
    ∃ R : ResPartition G (thresholdLabels G) t, extractionError R < δ := by
  let A := thresholdLabels G
  obtain ⟨r,cut,_,b,w⟩ := stability_and_wedge ht hG hg (threshold_valid G)
  have hJ : 0 ≤ J A := av_nn fun _ => sq_nonneg _
  have up : stabError G A t ≤ a := by
    unfold stabError
    have h := star_range ht
    apply le_trans (b := (1+hStar t)/2*a)
    · apply mul_le_mul_of_nonneg_left _ (by linarith only [h.1])
      linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (theorem_A_upper ht).2) hJ]
    · nlinarith only [ha,h.2]
  have k := mul_le_mul_of_nonneg_right (k_min ht) (moment_nn A t)
  have e : D_err r + L_err A + p_err r < δ/2 := by
    change 0.83224*L_err A ≤ _ at w
    change _ + _ + _ * moment A t ≤ stabError G A t at b
    linarith only [k,b,r.D_nn,r.p_nn,w,up,h₁,hd,moment_nn A t]
  have m : (ℰ x, |h_x A x - hStar t|)^2 < (δ/2)^2 := by
    have c : (ℰ x, |h_x A x - hStar t|)^2 ≤ 2 * moment A t := by
      apply (av_sq _).trans
      rw [moment,← av_left]
      refine av_le fun x => ?_
      rw [sq_abs]
      have hl : 1 ≤ 2 * u_x A x := by
        rw [u_eq]
        linarith only [cut x]
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (h_x A x - hStar t))]
    change _ + _ + _ * moment A t ≤ stabError G A t at b
    linarith only [c,k,b,r.D_nn,r.p_nn,up,h₂,sq_pos_of_pos hd]
  refine ⟨r,?_⟩
  have f : (ℰ x, |h_x A x - hStar t|) < δ/2 := by nlinarith only [m,hd]
  change D_err r + L_err A + p_err r + (ℰ x, |h_x A x-hStar t|) < δ
  linarith only [e,f]

end Pruning

section OrdinaryPrune
universe u

/-- Uniform finite pruning. The excess potential of a maximizing set controls
both its discarded mass and its ordered density deficit. -/
theorem ordinary_prune_general {t : ℕ} (ht : 32 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : RGraph 3 V), N ≤ Fintype.card V → IsDaisyFree 3 t G → rhoStar t - ε ≤ dbar G →
        ∃ S : Finset V, S.Nonempty ∧
          ((Fintype.card V : ℝ) - S.card ≤ δ * Fintype.card V) ∧
          ∃ R : ResPartition (pullGraph G (Subtype.val : S → V))
            (thresholdLabels (pullGraph G (Subtype.val : S → V))) t, extractionError R < δ := by
  let a := min (1/10^8) (min (δ/10^6) (δ^2/10^6))
  have ha : 0 < a := by unfold a; positivity
  have hbc := le_min_iff.mp (min_le_right (1/10^8) (min (δ/10^6) (δ^2/10^6)))
  refine ⟨a * min δ (1/2), by positivity, 10^8, ?_⟩
  intro V _ _ G hn hG hg
  obtain ⟨S,hs,hsize,hden,hnear⟩ := Pruning.prune_dense ht hG ha (min_le_left ..)
    (min_le_right ..) hn hg
  let : Nonempty ↥S := by obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,hx⟩⟩
  refine ⟨S,hs,hsize.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)),?_⟩
  exact Pruning.extraction_dense ht (pullGraph_daisyFree (by omega) hG _)
    hden hd ha hbc.1 hbc.2 hnear

theorem ordinary_prune {t : ℕ} (ht : 32 ≤ t) (_eq : piDaisy 3 t = rhoStar t)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : RGraph 3 V), N ≤ Fintype.card V → IsDaisyFree 3 t G → rhoStar t - ε ≤ dbar G →
        ∃ S : Finset V, S.Nonempty ∧
          ((Fintype.card V : ℝ) - S.card ≤ δ * Fintype.card V) ∧
          ∃ R : ResPartition (pullGraph G (Subtype.val : S → V))
            (thresholdLabels (pullGraph G (Subtype.val : S → V))) t, extractionError R < δ :=
  ordinary_prune_general ht hd
end OrdinaryPrune

section DensityBridge
universe u

theorem ordered_density_of_ratio {t : ℕ} {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : RGraph 3 V),
      N ≤ Fintype.card V →
      rhoStar t - δ/2 ≤ (G.edges.card : ℝ) / (Fintype.card V).choose 3 →
      rhoStar t - δ ≤ dbar G := by
  have hl := (tendsto_distinct_ratio 3).const_mul (rhoStar t - δ/2)
  have he := hl.eventually (lt_mem_nhds
    (show rhoStar t - δ < (rhoStar t - δ/2)*1 by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop 3))
  refine ⟨N,?_⟩
  intro V _ _ G hn hG
  obtain ⟨h,h3⟩ := hN _ hn
  have hc : (0 : ℝ) < (Fintype.card V).choose 3 := Nat.cast_pos.mpr (Nat.choose_pos h3)
  apply h.le.trans
  refine (mul_le_mul_of_nonneg_right hG (by positivity)).trans_eq ?_
  rw [dbar_eq_ordered_density,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    ← mul_div_assoc,mul_comm ((3:ℕ).factorial : ℝ) ((Fintype.card V).choose 3 : ℝ),
    ← mul_assoc,div_mul_cancel₀ _ hc.ne',mul_comm]
  norm_num [Nat.factorial]

/-- Finite form of the ordinary-density bridge, with the conventional
unordered density as hypothesis. -/
theorem ordinary_density_bridge {t : ℕ} (ht : 32 ≤ t) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : RGraph 3 V), N ≤ Fintype.card V → IsDaisyFree 3 t G →
        rhoStar t - ε ≤ (G.edges.card : ℝ) / (Fintype.card V).choose 3 →
        ∃ S : Finset V, S.Nonempty ∧
          ((Fintype.card V : ℝ) - S.card ≤ δ * Fintype.card V) ∧
          ∃ R : ResPartition (pullGraph G (Subtype.val : S → V))
            (thresholdLabels (pullGraph G (Subtype.val : S → V))) t, extractionError R < δ := by
  obtain ⟨a,ha,N,hN⟩ := ordinary_prune_general.{u} ht hd
  obtain ⟨M,hM⟩ := ordered_density_of_ratio.{u} (t := t) ha
  refine ⟨a/2,by positivity,max N M,?_⟩
  intro V _ _ G hn hg he
  exact hN G (le_trans (le_max_left ..) hn) hg (hM G (le_trans (le_max_right ..) hn) he)

theorem ordinary_density_sequence {t : ℕ} (ht : 32 ≤ t)
    {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, RGraph 3 (V n))
    (hn : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (hg : ∀ᶠ n in atTop, IsDaisyFree 3 t (G n))
    (he : Tendsto (fun n => ((G n).edges.card : ℝ) / (Fintype.card (V n)).choose 3)
      atTop (𝓝 (rhoStar t))) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ S : Finset (V n), S.Nonempty ∧
      ((Fintype.card (V n) : ℝ) - S.card ≤ δ * Fintype.card (V n)) ∧
      ∃ R : ResPartition (pullGraph (G n) (Subtype.val : S → V n))
        (thresholdLabels (pullGraph (G n) (Subtype.val : S → V n))) t,
        extractionError R < δ := by
  obtain ⟨a,ha,N,hN⟩ := ordinary_density_bridge.{u} ht hd
  filter_upwards [hg,hn.eventually (eventually_ge_atTop N),
    he.eventually (lt_mem_nhds (show rhoStar t - a < rhoStar t by linarith))] with n h k l
  exact hN (G n) k h l.le

end DensityBridge

/-! ### Lemma 3. Weighted two-graph pairing
-/

namespace Luo
variable {V : Type*} [Fintype V]

private def deg (M : V → V → ℝ) (w : V → ℝ) (x : V) := ∑ y, w y * M x y
private def form (M : V → V → ℝ) (w : V → ℝ) := ∑ x, w x * deg M w x

/-- The perturbation away from a point in the support is feasible for
sufficiently small positive parameters. -/
private theorem minimize (M : V → V → ℝ) (sym : ∀ x y, M x y = M y x)
    (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) (h1 : ∑ x, v x = 1) (bad : form M v < 1) :
    ∃ w : V → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ ∀ x, 0 < w x → deg M w x < 1 := by
  let S := Set.Icc (0 : V → ℝ) (fun _ => 1) ∩ {w | ∑ x, w x = 1}
  have mem (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) : w ∈ S := by
    refine ⟨⟨hw,fun x => ?_⟩,hs⟩
    exact (single_le_sum (f := w) (fun i _ => hw i) (mem_univ x)).trans_eq hs
  have hc : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun x _ =>
      continuous_apply x) continuous_const)
  have hf : Continuous (form M) := by
    unfold form deg
    exact continuous_finsetSum _ fun x _ => (continuous_apply x).mul
      (continuous_finsetSum _ fun y _ => (continuous_apply y).mul continuous_const)
  obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn ⟨v,mem v hv h1⟩ hf.continuousOn
  have hcost := lt_of_le_of_lt (hm (mem v hv h1)) bad
  have hw0 : ∀ x, 0 ≤ w x := hw.1.1
  have hw1 : ∑ x, w x = 1 := hw.2
  refine ⟨w,hw0,hw1,fun a ha => ?_⟩
  by_contra! h
  let f (d : ℝ) := 2 * (form M w - deg M w a) + d * (form M w - 2 * deg M w a + M a a)
  have hfc : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  have hneg := (hfc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds (show f 0 < 0 by dsimp [f]; linarith))
  have ev : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  have ev' : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < w a := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  obtain ⟨d,hd,hd',hdn⟩ := (ev.and (ev'.and hneg)).exists
  change 0 < d at hd
  change d < w a at hd'
  let u (x : V) := (1+d) * w x - if x = a then d else 0
  have shift (g : V → ℝ) :
      (∑ x, u x * g x) = (1+d) * (∑ x, w x * g x) - d * g a := by
    simp [u, sub_mul, ite_mul, sum_sub_distrib, mul_assoc, mul_sum]
  have hu : u ∈ S := by
    refine mem _ (fun x => ?_) ?_
    · unfold u
      split
      · subst x; nlinarith
      · rw [sub_zero]; exact mul_nonneg (by linarith) (hw0 x)
    · simpa [hw1] using shift (fun _ => 1)
  have eq (x : V) : deg M u x = (1+d) * deg M w x - d * M x a := shift (M x)
  have main : form M u = form M w + d * f d := by
    unfold form
    rw [shift,eq]
    simp only [eq, mul_sub, sum_sub_distrib, mul_left_comm (w _), ← mul_sum,
      show ∀ x, M x a = M a x from fun x => sym x a]
    dsimp [f,form,deg]
    ring
  exact (not_lt.mpr (hm hu)) (main.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hd hdn)))

end Luo

namespace Luo
variable {V : Type*} [Fintype V] {q : ℕ}

private theorem replace_clique (hq : 2 ≤ q) (G H : V → V → Prop)
    (gs : ∀ ⦃x y⦄, G x y → G y x) (gi : ∀ x, ¬ G x x) (gf : IsCliqueFree (q+1) G)
    (hs : ∀ ⦃x y⦄, H x y → H y x) (hi : ∀ x, ¬ H x x) (hf : IsCliqueFree (q+1) H)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (h : V → ℝ) (hh : ∀ x, h x = ∑ y, if ¬G x y ∧ ¬H x y then w y else 0)
    (low : ∀ x, 0 < w x →
      ((q : ℝ) - 1) * (∑ y, if ¬ G x y then w y else 0) + q * h x < 1) : False := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  have hn (x) : 0 ≤ h x := by
    rw [hh]
    exact sum_nonneg fun y _ => by split <;> simp [hw]
  let C (J : Finset V) := J.card ≤ q - 1 ∧ (∀ x ∈ J, 0 < w x) ∧
    ∀ x ∈ J, ∀ y ∈ J, x ≠ y → G x y
  have ne : (univ.filter C).Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image _ (fun J => ∑ x ∈ J, (h x + 1)) ne
  obtain ⟨cj,pj,cl⟩ := (mem_filter.mp hJ).2
  let W (u : V) := 0 < w u ∧ ∀ x ∈ J, G x u
  have out {u} (hu : W u) : u ∉ J := fun e => gi u (hu.2 u e)
  have ins {u} (hu : W u) {I : Finset V} (hI : I ⊆ J) (hc : I.card < q-1) :
      h u + 1 + ∑ x ∈ I, (h x + 1) ≤ ∑ x ∈ J, (h x + 1) := by
    have uI : u ∉ I := fun e => out hu (hI e)
    rw [← sum_insert (f := fun x => h x + 1) uI]
    apply hmax
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · rw [card_insert_of_notMem uI]; omega
    · intro x hx
      rcases mem_insert.mp hx with rfl | e
      · exact hu.1
      · exact pj x (hI e)
    · intro x hx y hy xy
      rcases mem_insert.mp hx with rfl | a <;> rcases mem_insert.mp hy with rfl | b
      · exact False.elim (xy rfl)
      · exact gs (hu.2 y (hI b))
      · exact hu.2 x (hI a)
      · exact cl x (hI a) y (hI b) xy
  have jp : J.Nonempty := by
    by_contra e
    have c0 : J.card = 0 := by rw [not_nonempty_iff_eq_empty.mp e]; rfl
    have ex : ∃ u, 0 < w u := by
      by_contra! a
      have : ∑ x, w x ≤ 0 := sum_nonpos fun x _ => a x
      linarith
    obtain ⟨u,hu⟩ := ex
    have wu : W u := ⟨hu,fun x hx => False.elim (e ⟨x,hx⟩)⟩
    linarith only [ins wu (Subset.refl J) (by omega),hn u]
  let b (x : V) := ∑ y, if ¬ G x y then w y else 0
  let z (y : V) := if W y then w y else 0
  have zn (y) : 0 ≤ z y := by unfold z; split <;> simp [hw]
  have zb : 1 - (∑ y, z y) ≤ ∑ x ∈ J, b x := by
    conv_lhs => lhs; rw [← hw1]
    unfold b
    rw [← sum_sub_distrib,sum_comm]
    refine sum_le_sum fun y _ => ?_
    have nn (x : V) (_ : x ∈ J) : 0 ≤ if ¬ G x y then w y else 0 := by split <;> simp [hw]
    by_cases e : W y
    · simpa [z,e] using sum_nonneg nn
    by_cases yp : 0 < w y
    · obtain ⟨x,hx⟩ := not_forall.mp (show ¬∀ x ∈ J, G x y from fun a => e ⟨yp,a⟩)
      obtain ⟨hx,m⟩ := not_forall.mp hx
      simpa [z,e,m] using single_le_sum nn hx
    · have ye := (hw y).antisymm (le_of_not_gt yp)
      simp [z,e,← ye]
  have js : (J.card : ℝ) ≤ (q : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show J.card + 1 ≤ q by omega)
  have bound : (q : ℝ) * ∑ x ∈ J, h x < ((q : ℝ)-1) * ∑ y, z y := by
    have a := sum_lt_sum_of_nonempty jp (fun x hx => low x (pj x hx))
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at a
    change ((q : ℝ)-1) * (∑ x ∈ J, b x) + q * ∑ x ∈ J, h x < J.card at a
    linarith only [a,js,mul_le_mul_of_nonneg_left zb (show 0 ≤ (q : ℝ)-1 by linarith)]
  have zp : 0 < ∑ y, z y := by
    by_contra! a
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) a))
      ((mul_nonneg q0.le (sum_nonneg fun x _ => hn x)).trans_lt bound)
  have zex : ∃ x ∈ univ, 0 < z x := by
    by_contra! a
    exact zp.not_ge (sum_nonpos a)
  have jcard : J.card = q - 1 := by
    obtain ⟨u,_,hu⟩ := zex
    have wu : W u := by by_contra e; simp [z,e] at hu
    by_contra e
    linarith only [ins wu (Subset.refl J) (by omega),hn u]
  have indep (u v : V) (hu : W u) (hv : W v) : ¬G u v := by
    intro e
    have uv : u ≠ v := by intro a; subst v; exact gi u e
    refine gf ⟨insert u (insert v J), ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [uv,out hu]),card_insert_of_notMem (out hv)]
      omega
    · intro x hx y hy xy
      simp only [mem_insert] at hx hy
      rcases hx with rfl | rfl | a <;> rcases hy with rfl | rfl | b
      · exact False.elim (xy rfl)
      · exact e
      · exact gs (hu.2 y b)
      · exact gs e
      · exact False.elim (xy rfl)
      · exact gs (hv.2 y b)
      · exact hu.2 x a
      · exact hv.2 x a
      · exact cl x a y b xy
  have mx (u : V) (hu : W u) : (q : ℝ) * h u < ∑ y, z y := by
    have a (x : V) (hx : x ∈ J) : h u ≤ h x := by
      have t := ins hu (erase_subset x J) (by rw [card_erase_of_mem hx]; omega)
      rw [sum_erase_eq_sub hx] at t
      linarith
    have ss := sum_le_sum a
    rw [sum_const,nsmul_eq_mul,jcard,Nat.cast_sub (by omega),Nat.cast_one] at ss
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q : ℝ)-1 by linarith)
    linarith only [bound,mul_le_mul_of_nonneg_left ss q0.le]
  have tu := weighted_turan_missing H hs hi (show 1 ≤ q by omega) hf z zn
  have chk (x : V) : (∑ y, if ¬ H x y then z x * z y else 0) ≤ z x * h x := by
    by_cases hx : W x
    · rw [hh,mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : W y
      · simp [z,hy,indep _ _ hx hy,mul_ite]
      · simp only [z,ite_eq_right hy,mul_zero,ite_self]
        exact mul_nonneg (zn x) (by split <;> simp [hw])
    · simp [z,hx]
  have bad : (∑ x, z x * h x) < (∑ x, z x) ^ 2 / (q : ℝ) := by
    rw [lt_div_iff₀ q0, sq,sum_mul,sum_mul]
    apply sum_lt_sum
    · intro x _
      by_cases hx : W x
      · rw [mul_assoc,mul_comm (h x)]
        exact mul_le_mul_of_nonneg_left (mx x hx).le (zn x)
      · simp [z,hx]
    · obtain ⟨x,hx,hp⟩ := zex
      have e : W x := by by_contra e; simp [z,e] at hp
      exact ⟨x,hx,by rw [mul_assoc,mul_comm (h x)]; exact mul_lt_mul_of_pos_left (mx x e) hp⟩
  exact (not_lt.mpr (tu.trans (sum_le_sum fun x _ => chk x))) bad

end Luo

namespace Luo
variable {V : Type*} [Fintype V] {q : ℕ}

/-- Its mean is (q − 1)(1 − p) + qh in the notation of Lemma 3.
Minimizing this quadratic form maximizes the objective in the paper. -/
private def kernel (q : ℕ) (g h : Prop) : ℝ :=
  ((q : ℝ)-1) * ind (¬g) + q * ind (¬g ∧ ¬h)

private theorem pairing_one (hq : 2 ≤ q) (G H : V → V → Prop)
    (gs : ∀ ⦃x y⦄, G x y → G y x) (gi : ∀ x, ¬ G x x) (gf : IsCliqueFree (q+1) G)
    (hs : ∀ ⦃x y⦄, H x y → H y x) (hi : ∀ x, ¬ H x x) (hf : IsCliqueFree (q+1) H)
    (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (∑ x, v x)^2 ≤ ∑ x, ∑ y, v x * v y * kernel q (G x y) (H x y) := by
  by_cases z : ∑ x, v x = 0
  · have e (x) : v x = 0 := (le_trans (single_le_sum (f := v) (fun i _ => hv i)
      (mem_univ x)) z.le).antisymm (hv x)
    simp [e]
  let M (x y : V) := kernel q (G x y) (H x y)
  have sy (x y) : M x y = M y x := by
    have a : G x y = G y x := propext ⟨fun e => gs e, fun e => gs e⟩
    have b : H x y = H y x := propext ⟨fun e => hs e, fun e => hs e⟩
    simp only [M,a,b]
  let u x := v x / ∑ i, v i
  have hu (x) : 0 ≤ u x := div_nonneg (hv x) (sum_nonneg fun i _ => hv i)
  have h1 : ∑ x, u x = 1 := by simp only [u,div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ z]
  have hc : 1 ≤ form M u := by
    by_contra! bad
    obtain ⟨w,hw,hw1,hd⟩ := minimize M sy u hu h1 bad
    apply replace_clique hq G H gs gi gf hs hi hf w hw hw1 _ (fun _ => rfl)
    intro x hx
    refine Eq.trans_lt ?_ (hd x hx)
    unfold deg M kernel
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by
      by_cases g : G x y <;> by_cases h : H x y <;> simp [g,h] <;> ring
  have he : form M u =
      (∑ x, ∑ y, v x * v y * kernel q (G x y) (H x y)) / (∑ x, v x)^2 := by
    simp only [form,deg,M,u,mul_sum,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [he,le_div_iff₀ (sq_pos_of_ne_zero z),one_mul] at hc
  exact hc

def ell (G H : V → V → Prop) (w : V → ℝ) :=
  ∑ x, ∑ y, w x * w y * ((1 - ind (G x y)) / (1 + ind (G x y) + ind (H x y)))

def edgeProb (G : V → V → Prop) (w : V → ℝ) :=
  ∑ x, ∑ y, w x * w y * ind (G x y)

private theorem pair_ell (hq : 2 ≤ q) (G H : V → V → Prop)
    (gs : ∀ ⦃x y⦄, G x y → G y x) (gi : ∀ x, ¬ G x x) (gf : IsCliqueFree (q+1) G)
    (hs : ∀ ⦃x y⦄, H x y → H y x) (hi : ∀ x, ¬ H x x) (hf : IsCliqueFree (q+1) H)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
    (2 - edgeProb G w) / (2 * q) ≤ ell G H w := by
  have q0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h := pairing_one hq G H gs gi gf hs hi hf w hw
  have eq : (∑ x, ∑ y, w x * w y * kernel q (G x y) (H x y)) =
      2 * (q : ℝ) * ell G H w + edgeProb G w - (∑ x, w x)^2 := by
    unfold ell edgeProb
    simp only [sq, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases g : G x y <;> by_cases a : H x y <;> simp [kernel,g,a] <;> ring
  rw [eq,h1] at h
  rw [div_le_iff₀ (by positivity)]
  linarith
end Luo

/-- Lemma 3 for finite probability spaces. The two samples are independent,
and all sums include the diagonal. -/
theorem lemma_3_two_graph_pairing {V : Type*} [Fintype V] {q : ℕ} (hq : 2 ≤ q)
    (G H : V → V → Prop)
    (gs : ∀ ⦃x y⦄, G x y → G y x) (gi : ∀ x, ¬ G x x) (gf : IsCliqueFree (q+1) G)
    (hs : ∀ ⦃x y⦄, H x y → H y x) (hi : ∀ x, ¬ H x x) (hf : IsCliqueFree (q+1) H)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
    (2 - Luo.edgeProb G w) / (2 * q) ≤ Luo.ell G H w ∧
    (2 - Luo.edgeProb H w) / (2 * q) ≤ Luo.ell H G w :=
  ⟨Luo.pair_ell hq G H gs gi gf hs hi hf w hw h1,
   Luo.pair_ell hq H G hs hi hf gs gi gf w hw h1⟩

/-! ### Restricted links and the exact four-set count
-/

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph 3 V)

def r (x y : V) := av (I3 G x y)
def P (t : ℕ) : ℝ := 1 - 1 / ((t - 1 : ℕ) : ℝ)
def tau (t : ℕ) (x y : V) := P t * r G x y ^ 2 -
    (ℰ u, ℰ v, I3 G x y u * I3 G x y v * I3 G x u v)
def R (x : V) := av (r G x)
def S (c : ℝ) (x : V) := ℰ y, r G x y * (r G x y - c)
def T (t : ℕ) (x : V) := av (tau G t x)

theorem r_symm (x y : V) : r G x y = r G y x :=
  av_eq fun z => I3_symm G x y z

theorem r_nn (x y : V) : 0 ≤ r G x y :=
  av_nn fun z => by rw [i_ind]; exact ind_nn _

theorem completions (x y : V) :
    univ.filter (I3Prop G x y) =
      univ.filter (fun v => v ∉ ({x,y} : Finset V) ∧ insert v {x,y} ∈ G.edges) := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
  rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
  exact ⟨fun h => ⟨⟨h.2.1.symm, h.2.2.1.symm⟩, h.2.2.2⟩,
    fun h => ⟨(card_triple_eq_three_iff.mp (G.uniform _ h.2)).1, Ne.symm h.1.1, Ne.symm h.1.2, h.2⟩⟩

theorem r_codegree (x y : V) :
    r G x y = (codegree G {x, y} : ℝ) / Fintype.card V := by
  change (ℰ z, I3 G x y z) = _
  simp only [i_ind, ind_av, uMass, completions, codegree]

variable {G} {t : ℕ}

theorem neighbor_free (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) (x y : V) :
    IsCliqueFree ((t-1)+1) (induced (I3Prop G x) (univ.filter (I3Prop G x y))) := by
  rintro ⟨K,hk,hcl⟩
  have hm (z : V) (hz : z ∈ K) : I3Prop G x y z := by
    obtain ⟨w,hw,hwz⟩ := exists_mem_ne (s := K) (by omega : 1 < K.card) z
    exact (mem_filter.mp (hcl z hz w hw hwz.symm).1).2
  have hy : y ∉ K := fun h => (hm y h).2.2.1 rfl
  refine i_free hG x ⟨insert y K, by rw [card_insert_of_notMem hy]; omega, ?_⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact False.elim (hab rfl)
  · exact hm b hb'
  · rw [i_swap]; exact hm a ha'
  · exact (hcl a ha' b hb' hab).2.2

theorem tau_eq (G : RGraph 3 V) (t : ℕ) (x y : V) :
    tau G t x y = pMass (t-1) (I3Prop G x) (univ.filter (I3Prop G x y)) := by
  unfold tau P pMass aParam edgeMass
  rw [show r G x y = (ℰ z, I3 G x y z) by rfl]
  rw [← pairMass _ (I3Prop G x)]
  simp only [mem_filter, mem_univ, true_and, i_ind, ind_av, ind_and, mul_assoc]

theorem tau_nn (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) (x y : V) : 0 ≤ tau G t x y := by
  obtain ⟨part, _, _, _, _, hb, _⟩ := greedy_partition (show 1 ≤ t-1 by omega)
    (fun a b e => by rw [i_swap]; exact e) (fun a e => e.2.2.1 rfl)
    (neighbor_free ht hG x y)
  rw [tau_eq]
  exact le_trans (add_nonneg (by unfold bMass; positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)) hb

end Luo

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph 3 V)

def singles := (univ.powersetCard 4).filter fun X => (G.edges.filter (· ⊆ X)).card = 1

private def omitted (v : V) : RGraph 3 V where
  edges := G.edges.filter fun e => v ∉ e ∧ G.edges.filter (· ⊆ insert v e) = {e}
  uniform e he := G.uniform e (mem_filter.mp he).1

private theorem count_omitted : (∑ v, (omitted G v).edges.card) = (singles G).card := by
  rw [← card_sigma]
  refine card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
  · rintro ⟨v,e⟩ h
    obtain ⟨he,hv,hs⟩ := mem_filter.mp (mem_sigma.mp h).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_insert_of_notMem hv,G.uniform _ he]⟩, by rw [hs,card_singleton]⟩
  · rintro ⟨v,e⟩ h ⟨u,f⟩ k eq
    obtain ⟨_,hv,hs⟩ := mem_filter.mp (mem_sigma.mp h).2
    obtain ⟨_,hu,ht⟩ := mem_filter.mp (mem_sigma.mp k).2
    change insert v e = insert u f at eq
    change G.edges.filter (· ⊆ insert v e) = {e} at hs
    rw [eq,ht] at hs
    obtain rfl := singleton_inj.mp hs
    have : v ∈ insert u f := eq ▸ (mem_insert_self v f)
    rw [(mem_insert.mp this).resolve_right hv]
  · intro X h
    obtain ⟨hc,hs⟩ := mem_filter.mp h
    obtain ⟨e,he⟩ := card_eq_one.mp hs
    have a := mem_filter.mp (show e ∈ G.edges.filter (· ⊆ X) by rw [he]; simp)
    have b : (X \ e).card = 1 := by
      rw [card_sdiff_of_subset a.2,(mem_powersetCard.mp hc).2,G.uniform _ a.1]
    obtain ⟨v,hv⟩ := card_eq_one.mp b
    have vn := (mem_sdiff.mp (show v ∈ X \ e by rw [hv]; simp)).2
    have eX : insert v e = X := by
      rw [← singleton_union,← hv,sdiff_union_of_subset a.2]
    exact ⟨⟨v,e⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨a.1,vn,by rw [eX,he]⟩⟩,eX⟩

private theorem tri_mem (x y z : V) : I3Prop G x y z ↔ ({x,y,z} : Finset V) ∈ G.edges :=
  ⟨fun h => h.2.2.2, fun h => by
    obtain ⟨a,b,c⟩ := card_triple_eq_three_iff.mp (G.uniform _ h)
    exact ⟨a,b,c,h⟩⟩

private theorem omitted_iff (v x y z : V) :
    I3Prop (omitted G v) x y z ↔ I3Prop G x y z ∧
      ¬I3Prop G x y v ∧ ¬I3Prop G x z v ∧ ¬I3Prop G y z v := by
  rw [tri_mem,tri_mem,tri_mem,tri_mem,tri_mem]
  change {x,y,z} ∈ G.edges.filter _ ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨he,hv,hs⟩
    have no (e : Finset V) (h : v ∈ e) (s : e ⊆ insert v {x,y,z}) : e ∉ G.edges := by
      intro a
      have b : e ∈ G.edges.filter (· ⊆ insert v {x,y,z}) := mem_filter.mpr ⟨a,s⟩
      rw [hs,mem_singleton] at b
      exact hv (b ▸ h)
    exact ⟨he,no _ (by simp) (by intro i; simp; tauto),
      no _ (by simp) (by intro i; simp; tauto),no _ (by simp) (by intro i; simp; tauto)⟩
  · rintro ⟨he,a,b,c⟩
    refine ⟨he,?_,?_⟩
    · simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact c (by rwa [show ({y,z,v} : Finset V) = {v,y,z} by ext; simp; tauto])
      · exact b (by rwa [show ({x,z,v} : Finset V) = {x,v,z} by ext; simp; tauto])
      · exact a he
    ext f
    simp only [mem_filter,mem_singleton]
    refine ⟨fun ⟨hf,s⟩ => ?_,fun e => e.symm ▸ ⟨he,subset_insert _ _⟩⟩
    have le (u w d : V) (h : f ⊆ {u,w,d}) : f = {u,w,d} := by
      apply eq_of_subset_of_card_le h
      rw [G.uniform _ hf]
      have l := card_insert_le u ({w,d} : Finset V)
      have m := card_insert_le w ({d} : Finset V)
      rw [card_singleton] at m
      omega
    have s' (i) (hi : i ∈ f) : i = v ∨ i = x ∨ i = y ∨ i = z := by
      simpa using s hi
    by_cases hx : x ∈ f
    · by_cases hy : y ∈ f
      · by_cases hz : z ∈ f
        · exact (eq_of_subset_of_card_le (show ({x,y,z} : Finset V) ⊆ f by
            intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> assumption)
            (by rw [G.uniform _ hf,G.uniform _ he])).symm
        · apply False.elim ∘ a
          rw [← le x y v (by intro i hi; simp; have := s' i hi; grind)]
          exact hf
      · apply False.elim ∘ b
        rw [← le x z v (by intro i hi; simp; have := s' i hi; grind)]
        exact hf
    · apply False.elim ∘ c
      rw [← le y z v (by intro i hi; simp; have := s' i hi; grind)]
      exact hf

end Luo

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph 3 V)

def charge (x y u v : V) := I3 G x y u * I3 G x y v /
    (1 + I3 G x u v + I3 G y u v)

def score (x y : V) := ∑ u, ∑ v, charge G x y u v

private theorem split_charge (x y u v : V) :
    charge G x y u v + charge G x u y v + charge G y u x v =
      I3 G x y u - I3 (omitted G v) x y u := by
  unfold charge
  rw [I3_swap23 G x u y,I3_symm G u y v,← irot G x y u,I3_symm G y x v,
    I3_symm G u x v]
  simp only [i_ind,omitted_iff]
  by_cases a : I3Prop G x y u <;> by_cases b : I3Prop G x y v <;>
    by_cases c : I3Prop G x u v <;> by_cases d : I3Prop G y u v <;> norm_num [a,b,c,d]

private theorem sum_triples (G : RGraph 3 V) :
    (∑ x, ∑ y, ∑ z, I3 G x y z) = 6 * (G.edges.card : ℝ) := by
  by_cases n : 0 < Fintype.card V
  · exact (div_left_inj₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr n.ne'))).mp
      ((dbar_eq_sum G).symm.trans (dbar_eq_ordered_density G))
  have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos n)
  have e : G.edges = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have a := e.card_le_univ
    rw [G.uniform _ he] at a
    omega
  simp [e]

theorem ordered_identity : (∑ x, ∑ y, score G x y) =
    2 * ((Fintype.card V : ℝ) * G.edges.card - (singles G).card) := by
  have per (v : V) : 3 * (∑ x, ∑ y, ∑ u, charge G x y u v) =
      6 * (G.edges.card : ℝ) - 6 * (omitted G v).edges.card := by
    have a : (∑ x, ∑ y, ∑ u, charge G x u y v) = ∑ x, ∑ y, ∑ u, charge G x y u v :=
      sum_congr rfl fun _ _ => sum_comm
    have b : (∑ x, ∑ y, ∑ u, charge G y u x v) = ∑ x, ∑ y, ∑ u, charge G x y u v := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    have c := sum_congr (s₁ := univ) rfl fun x _ =>
      sum_congr (s₁ := univ) rfl fun y _ =>
        sum_congr (s₁ := univ) rfl fun u _ => split_charge G x y u v
    simp only [sum_add_distrib,sum_sub_distrib,sum_triples,a,b] at c
    linarith
  have all := sum_congr (s₁ := univ) rfl fun v _ => per v
  rw [← mul_sum, sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,
    count_omitted] at all
  have eq : (∑ v, ∑ x, ∑ y, ∑ u, charge G x y u v) = ∑ x, ∑ y, score G x y := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq] at all
  linarith

end Luo

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph 3 V)

def covered := univ.filter (fun F : Finset V => 0 < codegree G F)

/-- Normalize the total charge on all ordered completions. The choice of
order for the two endpoints does not change the average. -/
def pairAverage (F : Finset V) : ℝ :=
  if h : ∃ p : V × V, F = {p.1,p.2} then score G h.choose.1 h.choose.2 / (codegree G F : ℝ)^2
  else 0

private theorem score_congr (a b x y : V) (hab : a ≠ b) (e : ({a,b} : Finset V) = {x,y}) :
    score G a b = score G x y := by
  have m : a = x ∨ a = y := by simpa using (e ▸ (mem_insert_self a ({b} : Finset V)) :
    a ∈ ({x,y} : Finset V))
  have n : b = x ∨ b = y := by
    have h : b ∈ ({a,b} : Finset V) := by simp
    rw [e] at h
    simpa using h
  rcases m with rfl | rfl <;> rcases n with h | h
  · exact False.elim (hab h.symm)
  · rw [h]
  · rw [h]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      unfold charge
      rw [I3_symm G a x u,I3_symm G a x v,add_right_comm]
  · exact False.elim (hab h.symm)

theorem score_sum : (∑ x, ∑ y, score G x y) =
    2 * ∑ F ∈ covered G, (codegree G F : ℝ)^2 * pairAverage G F := by
  let p (z : V × V) := ({z.1,z.2} : Finset V)
  let f (z : V × V) := score G z.1 z.2
  have eq : (∑ x, ∑ y, score G x y) = ∑ z ∈ univ.filter (fun z => p z ∈ covered G), f z := by
    rw [← Fintype.sum_prod_type' (fun x y => score G x y)]
    change ∑ z, f z = _
    symm
    refine sum_subset (filter_subset _ _) ?_
    rintro ⟨x,y⟩ _ e
    have z : ¬0 < codegree G {x,y} := fun c =>
      e (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,c⟩⟩)
    have none (u) : ¬I3Prop G x y u := by
      intro h
      apply z
      have a : u ∈ univ.filter (I3Prop G x y) := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [completions] at a
      exact card_pos.mpr ⟨u,a⟩
    simp [f,score,charge,I3,none]
  rw [eq,← sum_fiberwise_eq_sum_filter _ _ p f,mul_sum]
  refine sum_congr rfl fun F hF => ?_
  have pos := (mem_filter.mp hF).2
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp
    (show F.card = 2 by have := card_of_codegree_pos pos; omega)
  have he : ∃ z : V × V, ({a,b} : Finset V) = {z.1,z.2} := ⟨(a,b),rfl⟩
  have hs := score_congr G _ _ _ _ hab he.choose_spec
  have s : univ.filter (fun z => p z = {a,b}) = {(a,b),(b,a)} := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_univ,true_and,p,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · intro e
      have m : a = x ∨ a = y := by
        simpa using (show a ∈ ({x,y} : Finset V) by rw [e]; simp)
      have n : b = x ∨ b = y := by
        simpa using (show b ∈ ({x,y} : Finset V) by rw [e]; simp)
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ext <;> simp [or_comm]
  rw [s,sum_insert (by simp [hab]),sum_singleton]
  unfold pairAverage
  rw [dite_eq_left he,← hs,mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr pos.ne'))]
  change score G a b + score G b a = _
  rw [← score_congr G a b b a hab (by ext; simp [or_comm]),two_mul]

end Luo

theorem luo_lemma_1_identity {V : Type*} [Fintype V] [DecidableEq V] (G : RGraph 3 V) :
    (∑ F ∈ Luo.covered G, (codegree G F : ℝ)^2 * Luo.pairAverage G F) =
      (Fintype.card V : ℝ) * G.edges.card - (Luo.singles G).card ∧
    (∑ F ∈ Luo.covered G, (codegree G F : ℝ)^2 * Luo.pairAverage G F) ≤
      (Fintype.card V : ℝ) * G.edges.card := by
  constructor <;> linarith only [Luo.score_sum G,Luo.ordered_identity G,
    Nat.cast_nonneg (α := ℝ) (Luo.singles G).card]

namespace Luo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : RGraph 3 V} {t : ℕ}

private def contribution (G : RGraph 3 V) (t : ℕ) (x y u v : V) :=
  I3 G x y u * I3 G x y v * kernel (t-1) (I3Prop G x u v) (I3Prop G y u v)

private theorem lower (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) (x y : V) :
    r G x y ^ 2 ≤ ℰ u, ℰ v, contribution G t x y u v := by
  let U := univ.filter (I3Prop G x y)
  let L (a : V) := induced (I3Prop G a) U
  have sym (a : V) : ∀ ⦃u v⦄, L a u v → L a v u :=
    fun u v h => ⟨h.2.1,h.1,by rw [i_swap]; exact h.2.2⟩
  have irr (a u) : ¬L a u u := fun h => h.2.2.2.2.1 rfl
  have free : IsCliqueFree ((t-1)+1) (L y) := by
    have e : U = univ.filter (I3Prop G y x) := by
      ext z
      simp only [U,mem_filter,mem_univ,true_and,← i_iff,I3_symm G x y z]
    unfold L
    rw [e]; exact neighbor_free ht hG y x
  have k := pairing_one (show 2 ≤ t-1 by omega) (L x) (L y) (sym x) (irr x)
    (neighbor_free ht hG x y) (sym y) (irr y) free (I3 G x y)
    (fun u => by rw [i_ind]; exact ind_nn _)
  rw [av2]
  unfold r av
  rw [div_pow]
  refine div_le_div_of_nonneg_right (k.trans_eq ?_) (by positivity)
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases a : I3Prop G x y u <;> by_cases b : I3Prop G x y v <;>
    simp [I3,contribution,L,induced,U,a,b]

private theorem combine (ht : 3 ≤ t) (G : RGraph 3 V) (x y u v : V) :
    2 * (I3 G x y u * I3 G x y v) +
      cStar t / ((t-1 : ℕ) : ℝ) *
       ((P t * (I3 G x y u * I3 G x y v) - I3 G x y u * I3 G x y v * I3 G x u v) +
        (P t * (I3 G x y u * I3 G x y v) - I3 G x y u * I3 G x y v * I3 G y u v)) +
      cStar t / ((t-1 : ℕ) : ℝ) *
       ((contribution G t x y u v - I3 G x y u * I3 G x y v) +
        (contribution G t y x u v - I3 G x y u * I3 G x y v)) =
      6 * cStar t * charge G x y u v := by
  have q0 : (0 : ℝ) < (t-1 : ℕ) := Nat.cast_pos.mpr (by omega)
  unfold contribution charge kernel P cStar sParam
  rw [I3_symm G y x u,I3_symm G y x v]
  push_cast
  generalize I3 G x y u = l
  generalize I3 G x y v = m
  by_cases g : I3Prop G x u v <;> by_cases h : I3Prop G y u v <;>
    simp only [i_ind,g,h,not_true_eq_false,not_false_eq_true,ind_yes,ind_no,
      false_and,true_and] <;> norm_num [ind] <;> field_simp <;> ring

theorem pair_lower (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) (x y : V) :
    2 * r G x y ^ 2 + cStar t / ((t-1 : ℕ) : ℝ) * (tau G t x y + tau G t y x) ≤
      6 * cStar t * (score G x y / (Fintype.card V : ℝ)^2) := by
  have e := av_eq fun u => av_eq fun v => combine ht G x y u v
  simp only [av_add,av_left,av_sub,av_right,show av (I3 G x y) = r G x y by rfl,
    ← sq] at e
  have b : (ℰ u, ℰ v, charge G x y u v) = score G x y / (Fintype.card V : ℝ)^2 := av2 _
  rw [b] at e
  unfold tau
  simp only [r_symm G y x,I3_symm G y x]
  have a := lower ht hG x y
  have a' := lower ht hG y x
  rw [r_symm G y x] at a'
  rw [← e]
  have hn : 0 ≤ cStar t / ((t-1 : ℕ) : ℝ) := by unfold cStar; positivity
  exact le_add_of_nonneg_right (mul_nonneg hn
    (add_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr a')))

end Luo

/-! ### Uncovered pairs, the transfer inequality (T) and the integrated identities (I)
-/

section Uncovered
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

def uncoveredLabels (G : RGraph 3 V) : ExceptionalLabels V where
  A x y := decide (¬∃ z, I3Prop G x y z)
  symm x y := by simp only [← i_iff, I3_symm G x y]

theorem uncovered_diag (G : RGraph 3 V) (x : V) : (uncoveredLabels G).A x x = true := by
  simp [uncoveredLabels, I3Prop]

theorem uncovered_normal (G : RGraph 3 V) (x y : V) :
    N_xy (uncoveredLabels G) x y ↔ ∃ z, I3Prop G x y z := by
  simp [uncoveredLabels, N_xy]

theorem covered_of_edge {x y z : V} (e : I3Prop G x y z) :
    N_xy (uncoveredLabels G) x y := (uncovered_normal ..).mpr ⟨z, e⟩

theorem edge_rotate {x y z : V} (e : I3Prop G x y z) : I3Prop G y z x := by
  rwa [← i_iff, ← irot G x, i_iff]

theorem uncovered_D (r : ResPartition G (uncoveredLabels G) t) : D_err r ≤ r.m :=
  av_le fun _ => av_le fun _ => av_le fun _ => ind_mono fun h =>
    ⟨h.2.1, h.2.2.1, h.2.2.2, fun e =>
      covered_of_edge (edge_rotate e) h.1⟩

namespace Luo

/-- An induced edge plus an isolated vertex, in the specified order. -/
def triad (L : V → V → Prop) (U : Finset V) (y z v : V) :=
  y ∈ U ∧ z ∈ U ∧ v ∈ U ∧ ¬L y z ∧ ¬L z v ∧ L y v

def triadMass (L : V → V → Prop) (U : Finset V) :=
  ℰ y, ℰ z, ℰ v, ind (triad L U y z v)

theorem triad_bound [Nonempty V] (L : V → V → Prop) (U : Finset V)
    (p : V → Option (Fin t)) :
    triadMass L U ≤ 2 * mMass L U p + bMass L U p := by
  let M := fun y z => ind (y ∈ U ∧ z ∈ U ∧ p z ≠ p y ∧ ¬L y z)
  let B := fun y z => ind (y ∈ U ∧ z ∈ U ∧ p z = p y ∧ L y z)
  have hm : (ℰ y, ℰ z, M y z) = mMass L U p := by
    unfold M mMass
    convert pairMass U (fun y z => p z ≠ p y ∧ ¬L y z) using 1
    congr 4; funext y; congr 2
  have hb : (ℰ y, ℰ z, B y z) = bMass L U p := by
    unfold B bMass
    convert pairMass U (fun y z => p z = p y ∧ L y z) using 1
    congr 4; funext y; congr 2
  calc
    _ ≤ ℰ y, ℰ z, ℰ v, M y z + M z v + B y v := by
      refine av_le fun y => av_le fun z => av_le fun v => ?_
      have n₁ : 0 ≤ M y z := ind_nn _
      have n₂ : 0 ≤ M z v := ind_nn _
      have n₃ : 0 ≤ B y v := ind_nn _
      by_cases h : triad L U y z v
      · rw [ind_yes h]
        obtain ⟨hy,hz,hv,h₁,h₂,h₃⟩ := h
        by_cases e : p z = p y
        · by_cases f : p v = p z
          · have : B y v = 1 := ind_yes ⟨hy,hv,f.trans e,h₃⟩
            linarith
          · have : M z v = 1 := ind_yes ⟨hz,hv,f,h₂⟩
            linarith
        · have : M y z = 1 := ind_yes ⟨hy,hz,e,h₁⟩
          linarith
      · rw [ind_no h]
        exact add_nonneg (add_nonneg n₁ n₂) n₃
    _ = _ := by simp only [av_add, av_const, hm, hb, two_mul]

omit [DecidableEq V] in
theorem turn_four (f : V → V → V → V → ℝ) :
    (ℰ w, ℰ y, ℰ z, ℰ v, f w y z v) = (ℰ y, ℰ z, ℰ v, ℰ w, f w y z v) := by
  rw [av_comm]
  exact av_eq fun _ => ResPartition.rotate _

end Luo
end Uncovered

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

/-- The lower index on W refers to a second vertex of the same link. -/
def diff (G : RGraph 3 V) (x y z : V) :=
  ℰ w, ind (I3Prop G x y w ∧ ¬ I3Prop G x z w)

def B (G : RGraph 3 V) (x : V) :=
  ℰ y, ℰ z, ind (N_xy (uncoveredLabels G) x z ∧ ¬ I3Prop G x y z) * diff G x y z

def kappa (t : ℕ) : ℝ := 1 + 1 / ((t-1 : ℕ) : ℝ)

def minRatio (G : RGraph 3 V) := (minPosCodegree G : ℝ) / Fintype.card V

theorem r_min {x y : V} (e : N_xy (uncoveredLabels G) x y) : minRatio G ≤ r G x y := by
  obtain ⟨z,hz⟩ := (uncovered_normal ..).mp e
  have pos : 0 < codegree G {x,y} := by
    unfold codegree
    rw [← completions]
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  rw [r_codegree]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (minPosCodegree_le_of_pos pos))
    (Nat.cast_nonneg _)

theorem r_vanish {x y : V} (e : ¬ N_xy (uncoveredLabels G) x y) : r G x y = 0 := by
  have h (z : V) : ¬ I3Prop G x y z := fun h => e (covered_of_edge h)
  simp [r,I3,h,av]

theorem r_le_u (G : RGraph 3 V) (x y : V) : r G x y ≤ u_x (uncoveredLabels G) x :=
  av_le fun z => by
    rw [i_ind]
    exact ind_mono fun e => covered_of_edge ((i_swap ..).mp e)

theorem diff_nn (G : RGraph 3 V) (x y z : V) : 0 ≤ diff G x y z :=
  av_nn fun _ => ind_nn _

theorem B_nn (G : RGraph 3 V) (x : V) : 0 ≤ B G x :=
  av_nn fun y => av_nn fun z => mul_nonneg (ind_nn _) (diff_nn G x y z)

private theorem subgraph_turan (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    (x y : V) (F : V → Prop) (h : ∀ w, F w → I3Prop G x y w) :
    (ℰ w, ℰ v, ind (F w ∧ F v ∧ I3Prop G x w v)) ≤ P t * (ℰ w, ind (F w)) ^ 2 := by
  let U := univ.filter F
  have hu : IsCliqueFree ((t-1)+1) (induced (I3Prop G x) U) := by
    rintro ⟨K,hk,hcl⟩
    have he (w : V) (hw : w ∈ U) : w ∈ univ.filter (I3Prop G x y) :=
      mem_filter.mpr ⟨mem_univ _,h w (mem_filter.mp hw).2⟩
    exact neighbor_free ht hG x y ⟨K,hk,fun w hw v hv hne =>
      let e := hcl w hw v hv hne
      ⟨he _ e.1, he _ e.2.1, e.2.2⟩⟩
  obtain ⟨p, _, _, _, _, hb, _⟩ := greedy_partition (show 1 ≤ t-1 by omega)
    (fun a b e => by rw [i_swap]; exact e) (fun a e => e.2.2.1 rfl) hu
  have nn : 0 ≤ pMass (t-1) (I3Prop G x) U :=
    (add_nonneg (by unfold bMass; positivity) (sum_nonneg fun _ _ => sq_nonneg _)).trans hb
  unfold pMass edgeMass at nn
  rw [← pairMass U (I3Prop G x)] at nn
  simp only [U, mem_filter, mem_univ, true_and] at nn
  rw [ind_av F]
  exact sub_nonneg.mp nn

private theorem crossing_lower (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    (x y z : V) (F J : V → Prop) (hF : ∀ w, F w ↔ I3Prop G x y w ∧ I3Prop G x z w)
    (hJ : ∀ w, J w ↔ I3Prop G x y w ∧ ¬ I3Prop G x z w) :
    P t * (ℰ w, ind (F w)) * (ℰ w, ind (J w)) ≤
      (ℰ w, ℰ v, ind (F w ∧ J v ∧ I3Prop G x w v)) + tau G t x y / 2 := by
  have a := subgraph_turan ht hG x y F (fun w h => ((hF w).mp h).1)
  have b := subgraph_turan ht hG x y J (fun w h => ((hJ w).mp h).1)
  have e (w : V) : I3 G x y w = ind (F w) + ind (J w) := by
    by_cases h : I3Prop G x z w <;> simp [hF, hJ, h, i_ind]
  have d : r G x y = (ℰ w, ind (F w)) + (ℰ w, ind (J w)) := by
    rw [← av_add]
    exact av_eq e
  have g (w v : V) : I3 G x y w * I3 G x y v * I3 G x w v =
      ind (F w ∧ F v ∧ I3Prop G x w v) + ind (J w ∧ J v ∧ I3Prop G x w v) +
      ind (F w ∧ J v ∧ I3Prop G x w v) + ind (F v ∧ J w ∧ I3Prop G x v w) := by
    rw [e w,e v,i_ind G x w,i_swap G x v w]
    simp only [ind_and]
    ring
  have f : (ℰ w, ℰ v, ind (F v ∧ J w ∧ I3Prop G x v w)) =
      (ℰ w, ℰ v, ind (F w ∧ J v ∧ I3Prop G x w v)) := av_comm _
  unfold tau
  simp only [d, g, av_add, f]
  linarith only [a,b]

theorem P_bounds (ht : 3 ≤ t) : 1/2 ≤ P t ∧ P t ≤ 1 := by
  have h : (2 : ℝ) ≤ ((t-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t-1 by omega)
  unfold P
  have h' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h
  have h'' : (0 : ℝ) ≤ 1 / ((t-1 : ℕ) : ℝ) := by positivity
  constructor <;> linarith

variable [Nonempty V]

private theorem crossing_point (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    {c : ℝ} (hc : c ≤ minRatio G) (x y z : V) :
    P t * (2*c-1) * (ind (N_xy (uncoveredLabels G) x z ∧ ¬ I3Prop G x y z) * diff G x y z)
      ≤ (ℰ w, ℰ v, ind (triad (I3Prop G x) (univ.filter (I3Prop G x w)) y z v)) +
        tau G t x y / 2 := by
  have nn : 0 ≤ (ℰ w, ℰ v, ind (triad (I3Prop G x) (univ.filter (I3Prop G x w)) y z v)) +
        tau G t x y / 2 :=
    add_nonneg (av_nn fun _ => av_nn fun _ => ind_nn _) (div_nonneg (tau_nn ht hG x y) (by norm_num))
  by_cases h : N_xy (uncoveredLabels G) x z ∧ ¬ I3Prop G x y z
  · rw [ind_yes h, one_mul]
    by_cases e : N_xy (uncoveredLabels G) x y
    · let F := fun w => I3Prop G x y w ∧ I3Prop G x z w
      let J := fun w => I3Prop G x y w ∧ ¬ I3Prop G x z w
      have ha : 2*c-1 ≤ (ℰ w, ind (F w)) := by
        have q : r G x y + r G x z - 1 ≤ (ℰ w, ind (F w)) := by
          rw [r, r, ← av_add, ← av_const (V := V) 1, ← av_sub]
          refine av_le fun w => ?_
          by_cases hy : I3Prop G x y w <;> by_cases hz : I3Prop G x z w <;>
            norm_num [F,I3,hy,hz]
        linarith only [q,hc,r_min e,r_min h.1]
      apply le_trans _ ((crossing_lower ht hG x y z F J (fun _ => Iff.rfl)
        (fun _ => Iff.rfl)).trans _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
          (by linarith only [(P_bounds ht).1])) (diff_nn ..)
      · refine add_le_add_left ?_ _
        refine av_le fun w => av_le fun v => ind_mono fun h' => ?_
        simp only [triad,mem_filter,mem_univ,true_and]
        exact ⟨(i_swap ..).mp h'.1.1, (i_swap ..).mp h'.1.2, h'.2.2, h.2, h'.2.1.2,
          h'.2.1.1⟩
    · have z' : diff G x y z = 0 := by
        have a (w : V) : ¬ I3Prop G x y w := fun p => e (covered_of_edge p)
        simp [diff,a,av_const]
      rwa [z',mul_zero]
  · rwa [ind_no h, zero_mul, mul_zero]

private theorem triad_restricted (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) (x w : V) :
    triadMass (I3Prop G x) (univ.filter (I3Prop G x w)) ≤ 5 * tau G t x w := by
  obtain ⟨p,_,_,_,_,hb,hm,_⟩ := greedy_partition (show 1 ≤ t-1 by omega)
    (fun a b e => by rw [i_swap]; exact e) (fun a e => e.2.2.1 rfl) (neighbor_free ht hG x w)
  have hv : 0 ≤ vMass (univ.filter (I3Prop G x w)) p := sum_nonneg fun _ _ => sq_nonneg _
  rw [tau_eq]
  linarith only [triad_bound (I3Prop G x) (univ.filter (I3Prop G x w)) p,hb,hm,hv]

end Luo

open Luo in
theorem eq_T_transfer {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : RGraph 3 V} {t : ℕ} (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    {c : ℝ} (hc : c ≤ minRatio G) (x : V) :
    P t * (2*c-1) * B G x ≤ 11/2 * T G t x := by
  have hl := av_le fun y => av_le fun z => crossing_point ht hG hc x y z
  have hu := av_le fun w => triad_restricted ht hG x w
  simp only [av_left,av_add,av_const,av_div] at hl
  unfold triadMass at hu
  rw [av_left, ResPartition.rotate] at hu
  unfold B T
  linarith only [hl,hu]

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

private theorem diff_expand (G : RGraph 3 V) (x y z : V) :
    ind (N_xy (uncoveredLabels G) x z ∧ ¬I3Prop G x y z) * diff G x y z =
      ind (N_xy (uncoveredLabels G) x z) * r G x y -
      I3 G x y z * r G x y - (ℰ w, I3 G x y w * I3 G x w z) +
      (ℰ w, I3 G x y z * I3 G x y w * I3 G x z w) := by
  unfold diff r
  rw [← av_left, ← av_left, ← av_left, ← av_sub, ← av_sub, ← av_add]
  refine av_eq fun w => ?_
  rw [I3_swap23 G x w z]
  by_cases h : N_xy (uncoveredLabels G) x z
  · by_cases e : I3Prop G x y z <;> by_cases f : I3Prop G x z w <;>
      simp [h,e,f,i_ind]
  · have e : ¬ I3Prop G x y z := fun e => h (covered_of_edge ((i_swap ..).mp e))
    have f : ¬ I3Prop G x z w := fun f => h (covered_of_edge f)
    simp [h,e,f,i_ind]

private theorem two_walks (G : RGraph 3 V) (x : V) :
    (ℰ y, ℰ z, ℰ w, I3 G x y w * I3 G x w z) = (ℰ y, r G x y ^ 2) := by
  rw [ResPartition.rotate, av_comm]
  refine av_eq fun w => ?_
  simp only [I3_swap23 G x _ w, av_right, av_left, sq, r]

theorem kappa_P (t : ℕ) : kappa t = 2 - P t := by unfold kappa P; ring

theorem kappa_bounds (ht : 3 ≤ t) : 1 ≤ kappa t ∧ kappa t ≤ 3/2 := by
  rw [kappa_P]
  constructor <;> linarith only [(P_bounds ht).1,(P_bounds ht).2]

theorem kappa_identity (ht : 3 ≤ t) : (1-aParam t) * kappa t = 1 := by
  have h : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  unfold kappa aParam
  rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have h' : (0:ℝ) < t-1 := by linarith
  field_simp
  ring

theorem kappa_star (ht : 3 ≤ t) : kappa t * cStar t = uStar t := by
  rw [cStar_eq ht, ← mul_assoc, mul_comm (kappa t), kappa_identity ht, one_mul]

theorem S_nn {c : ℝ} (hc : c ≤ minRatio G) (x : V) : 0 ≤ S G c x := by
  refine av_nn fun y => ?_
  by_cases h : N_xy (uncoveredLabels G) x y
  · exact mul_nonneg (r_nn ..) (sub_nonneg.mpr (hc.trans (r_min h)))
  · rw [r_vanish h,zero_mul]

theorem R_min {c : ℝ} (hc : c ≤ minRatio G) (x : V) :
    c * u_x (uncoveredLabels G) x ≤ R G x := by
  rw [u_x, ← av_left]
  refine av_le fun y => ?_
  by_cases h : N_xy (uncoveredLabels G) x y
  · rw [ind_yes h, mul_one]
    exact hc.trans (r_min h)
  · rw [ind_no h, mul_zero]
    exact r_nn ..

def Active (G : RGraph 3 V) (x : V) := ∃ y, N_xy (uncoveredLabels G) x y

theorem active_u {c : ℝ} (hc : c ≤ minRatio G) {x : V} (ha : Active G x) :
    c ≤ u_x (uncoveredLabels G) x := by
  obtain ⟨y,hy⟩ := ha
  exact (hc.trans (r_min hy)).trans (r_le_u ..)

theorem p_link (r' : ResPartition G (uncoveredLabels G) t) (x : V) :
    r'.p_x x = (1-aParam t) * u_x (uncoveredLabels G) x ^ 2 - R G x := by
  rw [r'.p_eq]
  congr 1
  refine av_eq fun y => av_eq fun z => ?_
  rw [i_ind]
  exact congrArg ind (propext ⟨fun h => h.2.2, fun h =>
    ⟨covered_of_edge h, covered_of_edge ((i_swap ..).mp h), h⟩⟩)

end Luo

section Integrated
open Luo
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

theorem eq_I_identities (G : RGraph 3 V) (t : ℕ) (c : ℝ) (x : V) :
    B G x + T G t x = u_x (uncoveredLabels G) x * R G x -
      kappa t * (ℰ y, r G x y ^ 2) ∧
    (u_x (uncoveredLabels G) x - kappa t * c) * R G x =
      B G x + T G t x + kappa t * S G c x := by
  have a (y : V) : (ℰ z, I3 G x y z * r G x y) = r G x y ^ 2 := by
    rw [av_right, sq]; rfl
  have b (y : V) : (ℰ z, ind (N_xy (uncoveredLabels G) x z) * r G x y) =
      u_x (uncoveredLabels G) x * r G x y := av_right ..
  have s : S G c x = (ℰ y, r G x y ^ 2) - R G x * c := by
    simp only [S,mul_sub,← sq,av_sub,av_right,R]
  have e : B G x + T G t x = u_x (uncoveredLabels G) x * R G x -
      kappa t * (ℰ y, r G x y ^ 2) := by
    unfold B T tau
    simp only [diff_expand,av_add,av_sub,a,b,two_walks,av_left,kappa_P,R]
    ring
  exact ⟨e,by rw [e,s]; ring⟩

theorem eq_I_bounds (r' : ResPartition G (uncoveredLabels G) t)
    (ht : 3 ≤ t) {c : ℝ} (pos : 0 < c) (hc : c ≤ minRatio G) {x : V} (ha : Active G x) :
    kappa t * c ≤ u_x (uncoveredLabels G) x ∧
    0 ≤ r'.p_x x ∧ r'.p_x x ≤ (1-aParam t) * u_x (uncoveredLabels G) x *
      (u_x (uncoveredLabels G) x - kappa t * c) := by
  have l := R_min hc x
  refine ⟨?_,r'.px_nn x,?_⟩
  · have hr : 0 < R G x := (mul_pos pos (pos.trans_le (active_u hc ha))).trans_le l
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hr
    rw [(eq_I_identities G t c x).2]
    exact add_nonneg (add_nonneg (B_nn ..) (av_nn (tau_nn ht r'.free x)))
      (mul_nonneg (by linarith only [(kappa_bounds ht).1]) (S_nn hc x))
  · rw [p_link]
    linarith only [l, congrArg (fun d => d * u_x (uncoveredLabels G) x * c)
      (kappa_identity ht)]

end Integrated

/-! ### The deficit (F) and the finite positive codegree bound
-/

section PairDeficit

open Luo
variable {V : Type*} [Fintype V] [DecidableEq V] {G : RGraph 3 V} {t : ℕ}

theorem Luo.R_average (G : RGraph 3 V) :
    av (Luo.R G) = 6 * (G.edges.card : ℝ) / (Fintype.card V : ℝ)^3 := by
  rw [← dbar_eq_ordered_density,dbar_eq_sum]
  simp only [Luo.R,Luo.r,av,div_eq_mul_inv, ← sum_mul]
  ring

private theorem score_av (G : RGraph 3 V) :
    (ℰ x, ℰ y, score G x y / (Fintype.card V : ℝ)^2) ≤ av (Luo.R G) / 3 := by
  simp only [av_div]
  rw [av2,Luo.ordered_identity,Luo.R_average]
  by_cases n : (Fintype.card V : ℝ) = 0
  · simp [n]
  refine le_trans (b := 2 * ((Fintype.card V : ℝ) * G.edges.card) /
    (Fintype.card V : ℝ)^2 / (Fintype.card V : ℝ)^2) ?_ ?_
  · exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (by norm_num))
      (sq_nonneg _)) (sq_nonneg _)
  · apply le_of_eq
    field_simp
    ring

/-- The pair deficit (F) holds on the original ambient set as well as on
the induced graph obtained by discarding isolates. -/
theorem eq_F_pair_deficit (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) (c : ℝ) :
    av (Luo.S G c) + (cStar t / ((t-1 : ℕ) : ℝ)) * av (Luo.T G t) ≤
      (cStar t - c) * av (Luo.R G) := by
  have h := av_le fun x => av_le fun y => pair_lower ht hG x y
  simp only [av_add,av_left] at h
  have flip : (ℰ x, ℰ y, tau G t y x) = av (Luo.T G t) := av_comm _
  rw [flip] at h
  have s : av (Luo.S G c) = (ℰ x, ℰ y, r G x y ^ 2) - av (Luo.R G) * c := by
    unfold Luo.S Luo.R
    simp only [mul_sub,← sq,av_sub,av_right]
  rw [s]
  have a := mul_le_mul_of_nonneg_left (score_av G) (show 0 ≤ 6 * cStar t by
    unfold cStar; positivity)
  unfold Luo.T at *
  linarith only [h,a]

theorem luo_positive_codegree_upper (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    (hne : G.edges.Nonempty) :
    (minPosCodegree G : ℝ) / Fintype.card V ≤ cStar t := by
  have n : 0 < Fintype.card V := lt_of_lt_of_le (minPosCodegree_pos (by decide) hne)
    (minPosCodegree_le_card G)
  have m : 0 < av (Luo.R G) := by
    rw [Luo.R_average]
    have e := card_pos.mpr hne
    positivity
  have s : 0 ≤ av (Luo.S G (minRatio G)) := av_nn (S_nn le_rfl)
  have a : 0 ≤ av (Luo.T G t) := av_nn fun x => av_nn (tau_nn ht hG x)
  have b := eq_F_pair_deficit ht hG (minRatio G)
  have j := (add_nonneg s (mul_nonneg
    (show 0 ≤ cStar t / ((t-1 : ℕ) : ℝ) by unfold cStar; positivity) a)).trans b
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left j m)

theorem gammaPlus_le_cStar (ht : 3 ≤ t) : gammaPlus 3 t ≤ cStar t := by
  unfold gammaPlus
  by_cases h : (maxPosCodegreeRatio 3 t).Nonempty
  · apply csSup_le h
    rintro _ ⟨n,G,hne,hG,rfl⟩
    simpa using luo_positive_codegree_upper ht hG hne
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    unfold cStar
    positivity

end PairDeficit

/-! ### The wedge estimate and the contribution of isolated vertices
-/

namespace Luo
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {t : ℕ} {G : RGraph 3 V}

def isolatedMass (G : RGraph 3 V) := ℰ y, ind (¬Active G y)

omit [Nonempty V] in
private theorem wedge_inside {x y z w : V}
    (a : (uncoveredLabels G).A y z) (b : (uncoveredLabels G).A y w)
    (e : I3Prop G z w x) (h : N_xy (uncoveredLabels G) y x) :
    triad (I3Prop G x) (U_x (uncoveredLabels G) x) z y w := by
  have f := edge_rotate (edge_rotate e)
  simp only [triad, mem_U]
  refine ⟨covered_of_edge f, (N_symm ..).mp h, covered_of_edge ((i_swap ..).mp f),
    fun i => ?_, fun i => covered_of_edge (edge_rotate i) b, f⟩
  exact covered_of_edge (edge_rotate ((i_swap ..).mp i)) a

private theorem wedge_point {c : ℝ} (hc : c ≤ minRatio G) (y z w : V) :
    (2*c-1) * ind ((uncoveredLabels G).A y z ∧ (uncoveredLabels G).A y w ∧
      N_xy (uncoveredLabels G) z w) ≤
      (ℰ x, ind (triad (I3Prop G x) (U_x (uncoveredLabels G) x) z y w)) +
      ind (¬Active G y) := by
  have h₀ := av_nn fun x => ind_nn (triad (I3Prop G x) (U_x (uncoveredLabels G) x) z y w)
  by_cases h : (uncoveredLabels G).A y z ∧ (uncoveredLabels G).A y w ∧
      N_xy (uncoveredLabels G) z w
  · rw [ind_yes h, mul_one]
    have e := hc.trans (r_min h.2.2)
    by_cases ha : Active G y
    · have low : r G z w + u_x (uncoveredLabels G) y - 1 ≤
          (ℰ x, ind (triad (I3Prop G x) (U_x (uncoveredLabels G) x) z y w)) := by
        rw [r,u_x,← av_add,← av_const (V := V) 1,← av_sub]
        refine av_le fun x => ?_
        rw [i_ind]
        by_cases g : I3Prop G z w x
        · by_cases n : N_xy (uncoveredLabels G) y x
          · rw [ind_yes (wedge_inside h.1 h.2.1 g n), ind_yes g, ind_yes n]
            norm_num
          · rw [ind_no n,ind_yes g,add_zero,sub_self]
            exact ind_nn _
        · rw [ind_no g,zero_add]
          exact (sub_nonpos.mpr (ind_one _)).trans (ind_nn _)
      linarith only [ind_nn (¬Active G y),active_u hc ha,low,e]
    · rw [ind_yes ha]
      linarith only [e,r_le_u G z w,u_le (uncoveredLabels G) z,h₀]
  · rw [ind_no h,mul_zero]
    exact add_nonneg h₀ (ind_nn _)

theorem wedge_with_isolates (r' : ResPartition G (uncoveredLabels G) t)
    {c : ℝ} (hc : c ≤ minRatio G) :
    (2*c-1) * L_err (uncoveredLabels G) ≤ 2*r'.m + r'.b + isolatedMass G := by
  have e := av_le fun y => av_le fun z => av_le fun w => wedge_point hc y z w
  simp only [av_left,av_add,av_const] at e
  refine e.trans (add_le_add_left ?_ _)
  rw [av_comm]
  have b (x : V) := triad_bound (I3Prop G x) (U_x (uncoveredLabels G) x) (r'.part_x x)
  have f := av_le b
  simp only [triadMass,← r'.m_eq,← r'.b_eq,av_add,av_left] at f
  rw [turn_four] at f
  exact f

end Luo

open Luo in
theorem uncovered_wedge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : RGraph 3 V} {t : ℕ} (r' : ResPartition G (uncoveredLabels G) t)
    {c : ℝ} (hc : c ≤ minRatio G) (ha : ∀ x, Active G x) :
    (2*c-1) * L_err (uncoveredLabels G) ≤ 2*r'.m + r'.b := by
  simpa [isolatedMass,ha,av_const] using wedge_with_isolates r' hc

section Isolates
variable {V : Type*} [Fintype V] [DecidableEq V] {G : RGraph 3 V} {t : ℕ}

theorem cStar_lower (ht : 3 ≤ t) : 4/7 ≤ cStar t := by
  have h : (2:ℝ) ≤ ((t-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t-1 by omega)
  unfold cStar sParam
  push_cast
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [h]

namespace Luo

theorem active_of_mem {E : Finset V} {x : V} (he : E ∈ G.edges) (hx : x ∈ E) :
    Active G x := by
  have h : (E.erase x).card = 2 := by rw [card_erase_of_mem hx,G.uniform _ he]
  obtain ⟨y,z,hyz,e⟩ := card_eq_two.mp h
  have nx : x ∉ ({y,z} : Finset V) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton,not_or] at nx
  refine ⟨y,covered_of_edge (z := z) ⟨nx.1,nx.2,hyz,?_⟩⟩
  rwa [← e,insert_erase hx]

/-- Restricting to the support preserves every completion. -/
theorem restrict_active (hne : G.edges.Nonempty) :
    let H := pullGraph G (fun x : {v // Active G v} => x.1)
    H.edges.Nonempty ∧ minPosCodegree G ≤ minPosCodegree H := by
  let f := fun x : {v // Active G v} => x.1
  let H := pullGraph G f
  have hne' : H.edges.Nonempty := by
    obtain ⟨E,he⟩ := hne
    let g := fun x : ↥E => (⟨x.1,active_of_mem he x.2⟩ : {v // Active G v})
    have inj : Function.Injective g := fun _ _ h => Subtype.ext (congrArg f h)
    refine ⟨univ.image g,mem_pullGraph.mpr ⟨?_,?_⟩⟩
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe, G.uniform _ he]
    · have hi : (univ.image g).image f = E := by
        rw [image_image]
        ext x
        exact ⟨fun h => by obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact y.2,
          fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩
      rwa [hi]
  refine ⟨hne',(le_minPosCodegree_iff (by decide) hne').mpr ?_⟩
  intro F _ h
  have hc := card_of_codegree_pos h
  apply (minPosCodegree_le_of_pos (codegree_pos_image_of_pullGraph h)).trans
  unfold codegree
  let S := univ.filter fun x => x ∉ F.image f ∧ insert x (F.image f) ∈ G.edges
  let g := fun x : ↥S => (⟨x.1,active_of_mem (mem_filter.mp x.2).2.2
    (mem_insert_self ..)⟩ : {v // Active G v})
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (congrArg f h)
  have size : (univ.image g).card = S.card := by
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
  apply size.ge.trans
  refine card_le_card (image_subset_iff.mpr fun x _ => ?_)
  obtain ⟨hx,he⟩ := (mem_filter.mp x.2).2
  have no : g x ∉ F := fun h => hx (mem_image_of_mem f h)
  exact mem_filter.mpr ⟨mem_univ _,no,mem_pullGraph.mpr
    ⟨by rw [card_insert_of_notMem no,hc],by rw [image_insert]; exact he⟩⟩

theorem isolated_bound [Nonempty V] (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    (hne : G.edges.Nonempty)
    (upper : ∀ H : RGraph 3 {v // Active G v}, IsDaisyFree 3 t H →
      H.edges.Nonempty → minRatio H ≤ cStar t) :
    isolatedMass G ≤ 2 * (cStar t - minRatio G) := by
  let f := fun x : {v // Active G v} => x.1
  let H := pullGraph G f
  obtain ⟨he,hm⟩ := restrict_active hne
  have ub := upper H (pullGraph_daisyFree (by omega) hG f) he
  have hpos : 0 < Fintype.card {v // Active G v} :=
    lt_of_lt_of_le (minPosCodegree_pos (by decide) he) (minPosCodegree_le_card H)
  have b : (minPosCodegree G : ℝ) ≤ cStar t * Fintype.card {v // Active G v} :=
    (Nat.cast_le.mpr hm).trans ((div_le_iff₀ (by positivity)).mp ub)
  have c : minRatio G ≤ cStar t * (ℰ x, ind (Active G x)) := by
    rw [ind_av, uMass, ← mul_div_assoc, ← Fintype.card_subtype]
    exact div_le_div_of_nonneg_right b (Nat.cast_nonneg _)
  have d : (ℰ x, ind (Active G x)) = 1 - isolatedMass G := by
    rw [isolatedMass,← av_const (V := V) 1, ← av_sub]
    exact av_eq fun x => by by_cases h : Active G x <;> simp [h]
  rw [d] at c
  have nn : 0 ≤ isolatedMass G := av_nn fun _ => ind_nn _
  linarith only [c,mul_le_mul_of_nonneg_right (cStar_lower ht) nn,nn]

end Luo
end Isolates

namespace Luo

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {t : ℕ} {G : RGraph 3 V}

/-- The local loss includes an explicit charge for an inactive center. -/
theorem local_loss (r' : ResPartition G (uncoveredLabels G) t) (ht : 3 ≤ t)
    {c : ℝ} (hc : 11/20 ≤ c) (hm : c ≤ minRatio G) (hu : c ≤ cStar t) (x : V) :
    r'.p_x x + |h_x (uncoveredLabels G) x - hStar t| ≤
      8 * (B G x + T G t x + 2 * S G c x) +
        2 * (cStar t - c) + ind (¬ Active G x) := by
  have hB := B_nn G x
  have hT : 0 ≤ T G t x := av_nn (tau_nn ht r'.free x)
  have hS := S_nn hm x
  have hh := h_nn (uncoveredLabels G) x
  have hn := u_nn (uncoveredLabels G) x
  have he := u_eq (uncoveredLabels G) x
  have hk := kappa_bounds ht
  have hs := kappa_star ht
  unfold uStar at hs
  by_cases ha : Active G x
  · have cpos : 0 < c := by linarith
    obtain ⟨ug,_,hp⟩ := eq_I_bounds r' ht cpos hm ha
    have hr : 1/4 ≤ R G x := by
      have b := active_u hm ha
      nlinarith only [R_min hm x,b,hc]
    have d := sub_nonneg.mpr ug
    have gap := mul_le_mul_of_nonneg_left hr d
    rw [(eq_I_identities G t c x).2] at gap
    have ap : 0 ≤ aParam t := by unfold aParam; positivity
    have au : (1-aParam t) * u_x (uncoveredLabels G) x ≤ 1 := by
      nlinarith only [mul_nonneg ap hn,he,hh]
    have hg := mul_le_mul_of_nonneg_right au d
    have k₁ := mul_le_mul_of_nonneg_right hk.2 hS
    have k₂ := mul_le_mul_of_nonneg_right hk.2 (sub_nonneg.mpr hu)
    have k₃ := mul_le_mul_of_nonneg_right hk.1 (sub_nonneg.mpr hu)
    rw [ind_no (not_not.mpr ha)]
    rcases le_total 0 (h_x (uncoveredLabels G) x - hStar t) with h | h
    · rw [abs_of_nonneg h]
      linarith only [gap,hg,ug,he,hs,hp,k₁,k₂,hS,hu]
    · rw [abs_of_nonpos h]
      linarith only [gap,hg,he,hs,hp,k₁,k₃,hS,hu]
  · have hz : u_x (uncoveredLabels G) x = 0 := by
      have h (y : V) : ¬ N_xy (uncoveredLabels G) x y := fun h => ha ⟨y,h⟩
      simp [u_x,h,av_const]
    have p : r'.p_x x ≤ 0 := by
      rw [p_link,hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact sub_nonpos.mpr (av_nn (r_nn G x))
    have h₁ : 0 ≤ hStar t := by unfold hStar; positivity
    have h₂ : hStar t ≤ 1 := by
      have k : 0 ≤ kappa t := by linarith only [hk.1]
      linarith only [hs,mul_nonneg k (show 0 ≤ cStar t by linarith only [hu,hc])]
    rw [ind_yes ha,abs_of_nonneg (by linarith only [h₂,he,hz])]
    linarith only [p,h₁,he,hz,hB,hT,hS,hu]

theorem transferred_bound (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G)
    {c : ℝ} (hc : 11/20 ≤ c) (hm : c ≤ minRatio G) :
    av (B G) ≤ 110 * av (T G t) := by
  have e : 1/20 ≤ P t * (2*c-1) := by
    nlinarith only [hc,(P_bounds ht).1]
  rw [← av_left]
  exact av_le fun x => by
    linarith only [eq_T_transfer ht hG hm x,mul_le_mul_of_nonneg_right e (B_nn G x)]

omit [Nonempty V] in
theorem T_small (ht : 3 ≤ t) (hG : IsDaisyFree 3 t G) {d : ℝ}
    (hd : cStar t / ((t-1 : ℕ) : ℝ) * av (T G t) ≤ d) :
    av (T G t) ≤ 2 * t * d := by
  have h : (0:ℝ) < ((t-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t-1 by omega)
  have b : 1 ≤ 2 * (t:ℝ) * (cStar t / ((t-1 : ℕ) : ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ h,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
    nlinarith only [cStar_lower ht,Nat.cast_nonneg (α := ℝ) t]
  have n : 0 ≤ av (T G t) := av_nn fun x => av_nn (tau_nn ht hG x)
  have e := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * (t:ℝ) by positivity)
  linarith only [e,mul_le_mul_of_nonneg_right b n]

theorem extraction_from_losses (r' : ResPartition G (uncoveredLabels G) t) (ht : 3 ≤ t)
    {c : ℝ} (hc : 11/20 ≤ c) (hm : c ≤ minRatio G)
    (hi : isolatedMass G ≤ 2 * (cStar t - c))
    (hf : av (S G c) + cStar t / ((t-1 : ℕ) : ℝ) * av (T G t) ≤
      (cStar t - c) * av (R G)) :
    extractionError r' ≤ (10^9 * (t : ℝ)) * (cStar t - c) := by
  have hu : c ≤ cStar t := by
    have n : 0 ≤ isolatedMass G := av_nn fun _ => ind_nn _
    linarith
  have hS := av_nn (S_nn hm)
  have hT : 0 ≤ av (T G t) := av_nn fun x => av_nn (tau_nn ht r'.free x)
  have hR : av (R G) ≤ 1 := by
    have h (x : V) : R G x ≤ 1 :=
      (av_le fun y => (r_le_u G x y).trans (u_le _ _)).trans_eq (av_const _)
    exact (av_le h).trans_eq (av_const _)
  have b := hf.trans ((mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hu)).trans_eq (mul_one _))
  have d₁ := T_small ht r'.free ((le_add_of_nonneg_left hS).trans b)
  have d₂ := transferred_bound ht r'.free hc hm
  have d₃ : av (S G c) ≤ cStar t - c := (le_add_of_nonneg_right
    (mul_nonneg (by unfold cStar; positivity) hT)).trans b
  have hw := wedge_with_isolates r' hm
  have hl := mul_le_mul_of_nonneg_right hc (ResPartition.L_nn (uncoveredLabels G))
  have hp := av_le (local_loss r' ht hc hm hu)
  simp only [av_add,av_left,av_const] at hp
  have hmp : r'.m ≤ 2 * p_err r' := by
    rw [p_err,← av_left]
    exact av_le fun x => by linarith only [r'.mp x,r'.vx_nn x]
  have h₀ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ t by exact_mod_cast
    (show 1 ≤ t by omega)) (sub_nonneg.mpr hu)
  have h₁ := av_nn fun x => abs_nonneg (h_x (uncoveredLabels G) x - hStar t)
  unfold extractionError
  unfold isolatedMass at hi hw
  unfold p_err at hmp ⊢
  have hb := r'.bp
  unfold p_err at hb
  linarith only [hi,d₁,d₂,d₃,hw,hl,hp,hmp,h₀,h₁,hb,uncovered_D r',hu]

end Luo

open Luo in
theorem positive_extraction_of_deficit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : RGraph 3 V} {t : ℕ} (r' : ResPartition G (uncoveredLabels G) t) (ht : 3 ≤ t)
    (hc : 11/20 ≤ (minPosCodegree G : ℝ) / Fintype.card V)
    (upper : ∀ H : RGraph 3 {v // Active G v}, IsDaisyFree 3 t H →
      H.edges.Nonempty → minRatio H ≤ cStar t)
    (hf : av (S G (minRatio G)) + cStar t / ((t-1 : ℕ) : ℝ) * av (T G t) ≤
      (cStar t - minRatio G) * av (R G)) :
    extractionError r' ≤ (10^9 * (t : ℝ)) * (cStar t - (minPosCodegree G : ℝ) / Fintype.card V) := by
  have hne : G.edges.Nonempty := by
    by_contra he
    rw [minPosCodegree_of_empty (not_nonempty_iff_eq_empty.mp he)] at hc
    norm_num at hc
  exact extraction_from_losses r' ht hc le_rfl (isolated_bound ht r'.free hne upper) hf

/-! ### Theorem C and the strict inequalities
-/

theorem positive_extraction_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : RGraph 3 V} {t : ℕ} (R : ResPartition G (uncoveredLabels G) t)
    (ht : 3 ≤ t) (hc : 11/20 ≤ (minPosCodegree G : ℝ) / Fintype.card V) :
    extractionError R ≤ (10^9 * (t : ℝ)) * (cStar t - (minPosCodegree G : ℝ) / Fintype.card V) :=
  positive_extraction_of_deficit R ht hc (fun _ hG hne => luo_positive_codegree_upper ht hG hne)
    (eq_F_pair_deficit ht R.free _)

section EqualityCases
variable {t : ℕ}

theorem theorem_C_positive_codegree (ht : 3 ≤ t) :
    gammaPlus 3 t = cStar t ↔ Nonempty (ProjectivePlane (t-1)) := by
  refine ⟨fun h => ?_,fun h =>
    (gammaPlus_le_cStar ht).antisymm (plane_imp_gammaPlus_ge_cStar ht h)⟩
  have ne : (maxPosCodegreeRatio 3 t).Nonempty := by
    by_contra he
    rw [gammaPlus,Set.not_nonempty_iff_eq_empty.mp he,Real.sSup_empty] at h
    linarith only [h,cStar_lower ht]
  let b := Sampling.threshold (sParam t)
  have hb : 0 < b := Sampling.threshold_pos (Nat.succ_pos _)
  have k : 0 < 10^9 * (t : ℝ) := by positivity
  have close : max (11/20) (cStar t - b / (10^9 * (t : ℝ))) < gammaPlus 3 t := by
    rw [h]
    exact max_lt (by linarith only [cStar_lower ht]) (sub_lt_self _ (div_pos hb k))
  obtain ⟨_,⟨n,G,hne,hG,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ne close
  have hn : 0 < Fintype.card (Fin n) :=
    (minPosCodegree_pos (by decide) hne).trans_le (minPosCodegree_le_card G)
  have := Fintype.card_pos_iff.mp hn
  rw [show (n : ℝ) = Fintype.card (Fin n) by simp] at hm
  let R := residual (show 2 ≤ t by omega) hG (uncoveredLabels G)
  have hmin := max_lt_iff.mp hm
  refine extract_nonempty R ht (uncovered_diag G) ((positive_extraction_bound R ht hmin.1.le).trans_lt ?_)
  rw [mul_comm,← lt_div_iff₀ k]
  exact sub_lt_comm.mp hmin.2

theorem gammaPlus_seven_lt : gammaPlus 3 7 < 36 / 43 := by
  have h := lt_of_le_of_ne (gammaPlus_le_cStar (t := 7) (by decide)) fun e =>
    no_plane_six ((theorem_C_positive_codegree (by decide : 3 ≤ 7)).mp e)
  norm_num [cStar,sParam] at h
  exact h

theorem theorem_C_ordinary_density (ht : 32 ≤ t) :
    (piDaisy 3 t = rhoStar t ↔ Nonempty (ProjectivePlane (t-1))) ∧
    (piLink t = rhoStar t ↔ Nonempty (ProjectivePlane (t-1))) := by
  obtain ⟨hlink,hupper⟩ := theorem_A_upper ht
  have ht' : 3 ≤ t := by omega
  have forward (eq : piDaisy 3 t = rhoStar t) : Nonempty (ProjectivePlane (t-1)) := by
    obtain ⟨ε,he,N,hN⟩ := ordinary_prune_general.{0} ht
      (Sampling.threshold_pos (s := sParam t) (Nat.succ_pos _))
    have ht2 : 2 ≤ t := by omega
    have lim := tendsto_ordered_extremal 3 ht2
    rw [eq] at lim
    obtain ⟨n,hn,hnear⟩ := ((eventually_ge_atTop N).and
      (lim.eventually (lt_mem_nhds (sub_lt_self (rhoStar t) he)))).exists
    obtain ⟨G,hG,hmax⟩ := exists_exDaisy 3 n ht2
    have hd : rhoStar t - ε ≤ dbar G := by
      rw [dbar_eq_ordered_density,hmax,Fintype.card_fin]
      rw [show Nat.factorial 3 = 6 by decide] at hnear
      norm_num only [Nat.cast_ofNat] at hnear
      exact hnear.le
    obtain ⟨S,hs,_,R,hR⟩ := hN G (by simpa) hG hd
    have : Nonempty ↥S := by obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,hx⟩⟩
    exact extract_nonempty R ht' (threshold_valid _).diag hR
  exact ⟨⟨forward,fun hp => hupper.antisymm (plane_imp_piDaisy_ge_rhoStar ht' hp)⟩,
    ⟨fun eq => forward (hupper.antisymm (eq ▸ hlink)),
      fun hp => (hlink.trans hupper).antisymm (plane_imp_piLink_ge_rhoStar ht' hp)⟩⟩

theorem theorem_C_plane_equivalence (ht : 32 ≤ t) :
    (gammaPlus 3 t = cStar t ↔ Nonempty (ProjectivePlane (t-1))) ∧
    (piDaisy 3 t = rhoStar t ↔ Nonempty (ProjectivePlane (t-1))) ∧
    (piLink t = rhoStar t ↔ Nonempty (ProjectivePlane (t-1))) :=
  ⟨theorem_C_positive_codegree (by omega),theorem_C_ordinary_density ht⟩

theorem piDaisy_34_lt : piLink 34 ≤ piDaisy 3 34 ∧ piDaisy 3 34 < 1089 / 1124 := by
  obtain ⟨h,u⟩ := theorem_A_upper (by decide : 32 ≤ 34)
  have hlt := lt_of_le_of_ne u fun e =>
    no_plane_33 ((theorem_C_ordinary_density (by decide : 32 ≤ 34)).1.mp e)
  norm_num [rhoStar,sParam] at hlt
  exact ⟨h,hlt⟩

end EqualityCases

/-! ### Equitable partitions and edit distance -/

section EditDistance
variable {V : Type*} [Fintype V] {I : Type*} [DecidableEq I]

def classSize (f : V → I) (a : I) : ℕ := (univ.filter fun x => f x = a).card

def Equitable (f : V → I) : Prop := ∀ i j, classSize f i ≤ classSize f j + 1

theorem sum_classSize [Fintype I] (f : V → I) :
    ∑ i, classSize f i = Fintype.card V := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)).symm

theorem Equitable.balanced [Fintype I] {f : V → I} (h : Equitable f)
    {b : ℕ} (hb : Fintype.card V = Fintype.card I * b) (i : I) : classSize f i = b := by
  have e : ∑ j, classSize f j = ∑ _ : I, b := by simp [sum_classSize, hb]
  rcases lt_trichotomy (classSize f i) b with hi|hi|hi
  · exact ((sum_lt_sum (fun j _ => show classSize f j ≤ b by have := h j i; omega)
      ⟨i, mem_univ _, hi⟩).ne e).elim
  · exact hi
  · exact ((sum_lt_sum (fun j _ => show b ≤ classSize f j by have := h i j; omega)
      ⟨i, mem_univ _, hi⟩).ne e.symm).elim

variable [DecidableEq V] {q : ℕ}

/-- The edge rule for a projection onto the points of a plane. -/
theorem mem_plane_blowup (P : ProjectivePlane q) (f : V → Fin (sParam (q+1))) (x y z : V) :
    ({x,y,z} : Finset V) ∈ (pullGraph (planeHypergraph (t := q+1) P) f).edges ↔
      (f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z) ∧
      ∀ L ∈ P.lines, ¬ ({f x,f y,f z} : Finset _) ⊆ L := by
  rw [mem_pullGraph,image_insert,image_insert,image_singleton,mem_planeHypergraph (t := q+1) P,
    card_triple_eq_three_iff,card_triple_eq_three_iff]
  exact ⟨And.right,fun h => ⟨⟨ne_of_apply_ne f h.1.1,ne_of_apply_ne f h.1.2.1,
    ne_of_apply_ne f h.1.2.2⟩,h⟩⟩

/-- All edges are preimages of noncollinear triples. The uniformity condition
in the pullback excludes triples using a class twice. -/
def IsBalancedPlaneBlowup (q : ℕ) (H : RGraph 3 V) : Prop :=
  ∃ (P : ProjectivePlane q) (f : V → Fin (q^2+q+1)),
    (∀ i j, classSize f i = classSize f j) ∧ H = pullGraph (planeHypergraph (t := q+1) P) f

def IsEquitablePlaneBlowup (q : ℕ) (H : RGraph 3 V) : Prop :=
  ∃ (P : ProjectivePlane q) (f : V → Fin (q^2+q+1)),
    Equitable f ∧ H = pullGraph (planeHypergraph (t := q+1) P) f

universe uEd
inductive IsEquitableRecursive (q : ℕ) :
    ∀ {V : Type uEd} [Fintype V] [DecidableEq V], RGraph 3 V → Prop where
  | leaf {V : Type uEd} [Fintype V] [DecidableEq V] {H : RGraph 3 V}
      (h : Fintype.card V < q^2+q+1) (he : H.edges = ∅) : IsEquitableRecursive q H
  | node {V : Type uEd} [Fintype V] [DecidableEq V] {H : RGraph 3 V}
      (P : ProjectivePlane q) (f : V → Fin (q^2+q+1)) (hs : q^2+q+1 ≤ Fintype.card V)
      (he : Equitable f)
      (hc : ∀ x y z, ¬ (f x = f z ∧ f y = f z) →
        I3 H x y z = I3 (planeHypergraph (t := q+1) P) (f x) (f y) (f z))
      (hi : ∀ i, IsEquitableRecursive q (pullGraph H (Subtype.val : {x // f x = i} → V))) :
      IsEquitableRecursive q H

def editDist (H G : RGraph 3 V) : ℕ :=
  (H.edges \ G.edges).card + (G.edges \ H.edges).card

def minBlowupEditDist (q : ℕ) (H : RGraph 3 V) : ℕ :=
  sInf {d : ℕ | ∃ G, IsEquitablePlaneBlowup q G ∧ d = editDist H G}

def minRecursiveEditDist (q : ℕ) (H : RGraph 3 V) : ℕ :=
  sInf {d : ℕ | ∃ G, IsEquitableRecursive q G ∧ d = editDist H G}

theorem minBlowupEditDist_le (H : RGraph 3 V) {G : RGraph 3 V} (hG : IsEquitablePlaneBlowup q G) :
    minBlowupEditDist q H ≤ editDist H G :=
  Nat.sInf_le (s := {d : ℕ | ∃ G, IsEquitablePlaneBlowup q G ∧ d = editDist H G}) ⟨G, hG, rfl⟩

theorem minRecursiveEditDist_le (H : RGraph 3 V) {G : RGraph 3 V} (hG : IsEquitableRecursive q G) :
    minRecursiveEditDist q H ≤ editDist H G :=
  Nat.sInf_le (s := {d : ℕ | ∃ G, IsEquitableRecursive q G ∧ d = editDist H G}) ⟨G, hG, rfl⟩

end EditDistance

section Rounding
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

theorem sum_classSize_weight (f : V → I) (g : I → ℝ) :
    ∑ x, g (f x) = ∑ i, (classSize f i : ℝ) * g i := by
  rw [← sum_fiberwise univ f (fun x => g (f x))]
  refine sum_congr rfl fun i _ => ?_
  unfold classSize
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2

private def excess (d a : ℕ) : ℕ := (a - (d+1)) + (d - a)
private def imbalance (f : V → I) := ∑ i, excess (Fintype.card V / Fintype.card I) (classSize f i)

variable [Nonempty I]

private theorem imbalance_step (f : V → I) (hf : ¬ Equitable f) :
    ∃ (g : V → I) (v : V), (∀ x, x ≠ v → f x = g x) ∧ imbalance g < imbalance f := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (classSize f) univ_nonempty
  obtain ⟨j, _, hj⟩ := exists_min_image univ (classSize f) univ_nonempty
  have hgap : classSize f j + 1 < classSize f i := by
    by_contra! h
    exact hf fun a b => le_trans (hi a (mem_univ a))
      (le_trans h (Nat.add_le_add_right (hj b (mem_univ b)) 1))
  have hne : i ≠ j := by rintro rfl; omega
  let d := Fintype.card V / Fintype.card I
  have hmin : classSize f j ≤ d := by
    refine (Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_
    rw [mul_comm, ← sum_classSize f]
    simpa only [sum_const, card_univ, smul_eq_mul] using sum_le_sum hj
  have hmax : d < classSize f i := by
    have h := sum_lt_sum hi ⟨j, mem_univ _, by omega⟩
    rw [sum_classSize, sum_const, card_univ, smul_eq_mul, mul_comm] at h
    exact (Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr h
  have hpos : 0 < classSize f i := by omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have hv' := (mem_filter.mp hv).2
  let g : V → I := fun x => if x = v then j else f x
  refine ⟨g, v, fun x hx => (ite_eq_right hx).symm, ?_⟩
  have eq (k : I) : classSize g k + (if i = k then 1 else 0) =
      classSize f k + (if j = k then 1 else 0) := by
    have count (a : V → I) : classSize a k = ∑ x, if a x = k then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]; rfl
    rw [count g, count f]
    rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ (fun x => if f x = k then 1 else 0)
      (mem_univ v)]
    have aux : (∑ x ∈ univ.erase v, if g x = k then 1 else 0 : ℕ) =
        ∑ x ∈ univ.erase v, if f x = k then 1 else 0 := by
      refine sum_congr rfl fun x hx => ?_
      simp [g, (mem_erase.mp hx).1]
    rw [aux, hv', show g v = j by simp [g]]
    omega
  have hle (k : I) (_ : k ∈ univ) :
      excess d (classSize g k) ≤ excess d (classSize f k) := by
    have := eq k
    unfold excess
    by_cases h : i = k
    · subst k; simp [hne.symm] at this; omega
    by_cases h' : j = k
    · subst k; simp [hne] at this; omega
    simp [h,h'] at this
    rw [this]
  apply sum_lt_sum hle
  by_cases hh : d+1 < classSize f i
  · refine ⟨i, mem_univ _, ?_⟩
    have := eq i
    simp [hne.symm] at this
    unfold excess
    omega
  · refine ⟨j, mem_univ _, ?_⟩
    have := eq j
    simp [hne] at this
    unfold excess
    omega

private theorem rounding_nat [DecidableEq V] (f : V → I) :
    ∃ g : V → I, Equitable g ∧ (univ.filter fun x => f x ≠ g x).card ≤ imbalance f := by
  by_cases hf : Equitable f
  · exact ⟨f, hf, by simp⟩
  obtain ⟨g, v, he, hlt⟩ := imbalance_step f hf
  obtain ⟨k, hk, hcost⟩ := rounding_nat g
  have hs : (univ.filter fun x => f x ≠ k x) ⊆ insert v (univ.filter fun x => g x ≠ k x) := by
    intro x hx
    by_cases h : x = v
    · exact mem_insert.mpr (.inl h)
    rw [mem_filter, he x h] at hx
    exact mem_insert.mpr (.inr (mem_filter.mpr hx))
  refine ⟨k, hk, (card_le_card hs).trans ((card_insert_le ..).trans ?_)⟩
  omega
termination_by imbalance f

/-- Each transfer changes one vertex. Distance to the two adjacent integer
sizes decreases by at least one, so no separate rounding error is needed. -/
theorem equitable_rounding [DecidableEq V] (f : V → I) :
    ∃ g : V → I, Equitable g ∧
      ((univ.filter fun x => f x ≠ g x).card : ℝ) ≤
        ∑ i, |(classSize f i : ℝ) - (Fintype.card V : ℝ) / Fintype.card I| := by
  obtain ⟨g, hg, hb⟩ := rounding_nat f
  refine ⟨g, hg, (Nat.cast_le.mpr hb).trans ?_⟩
  unfold imbalance
  rw [Nat.cast_sum]
  let d := Fintype.card V / Fintype.card I
  have hs : 0 < (Fintype.card I : ℝ) := by positivity
  have hlo : (d : ℝ) ≤ (Fintype.card V : ℝ) / Fintype.card I :=
    (le_div_iff₀ hs).mpr (by exact_mod_cast Nat.div_mul_le_self (Fintype.card V) (Fintype.card I))
  have hhi : (Fintype.card V : ℝ) / Fintype.card I < (d : ℝ) + 1 := by
    apply (div_lt_iff₀ hs).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul Fintype.card_pos).mp (show d < d + 1 by omega)
  refine sum_le_sum fun i _ => ?_
  change (↑(excess d (classSize f i)) : ℝ) ≤ _
  by_cases h : classSize f i ≤ d
  · rw [show excess d (classSize f i) = d - classSize f i by unfold excess; omega, Nat.cast_sub h]
    exact (by linarith : (d : ℝ) - classSize f i ≤
      -((classSize f i : ℝ) - (Fintype.card V : ℝ) / Fintype.card I)).trans (neg_le_abs _)
  · rw [show excess d (classSize f i) = classSize f i - (d + 1) by unfold excess; omega,
        Nat.cast_sub (by omega : d+1 ≤ classSize f i), Nat.cast_add, Nat.cast_one]
    exact (sub_le_sub_left hhi.le _).trans (le_abs_self _)

end Rounding

section EditAverages
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem editDist_av (H G : RGraph 3 V) :
    (ℰ x, ℰ y, ℰ z, |I3 H x y z - I3 G x y z|) =
      6 * (editDist H G : ℝ) / (Fintype.card V : ℝ)^3 := by
  let D (H G : RGraph 3 V) : RGraph 3 V :=
    ⟨H.edges \ G.edges, fun e he => H.uniform e (Finset.mem_sdiff.mp he).1⟩
  have hd (H G : RGraph 3 V) (x y z : V) :
      I3Prop (D H G) x y z ↔ I3Prop H x y z ∧ ¬I3Prop G x y z := by
    simp only [I3Prop, D, Finset.mem_sdiff]
    tauto
  have h (x y z : V) : |I3 H x y z - I3 G x y z| =
      I3 (D H G) x y z + I3 (D G H) x y z := by
    by_cases he : I3Prop H x y z <;> by_cases hg : I3Prop G x y z <;>
      simp [I3, hd, he, hg]
  have den (H : RGraph 3 V) : (ℰ x, ℰ y, ℰ z, I3 H x y z) =
      6 * (H.edges.card : ℝ) / (Fintype.card V : ℝ)^3 := by
    rw [← dbar_eq_ordered_density, dbar_eq_sum]
    simp only [av, div_eq_mul_inv, ← sum_mul]
    ring
  simp only [h, av_add, den, D, editDist, Nat.cast_add]
  ring

theorem editDist_le_cube (H G : RGraph 3 V) :
    (editDist H G : ℝ) ≤ (Fintype.card V : ℝ)^3 := by
  rcases isEmpty_or_nonempty V with hv|hv
  · have he (H : RGraph 3 V) : H.edges = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have := card_le_univ e
      rw [H.uniform _ he, Fintype.card_eq_zero] at this
      omega
    simp [editDist, he]
  have hp : (0 : ℝ) < (Fintype.card V : ℝ)^3 := by positivity
  have h : (ℰ x, ℰ y, ℰ z, |I3 H x y z - I3 G x y z|) ≤ 1 := by
    refine (av_le fun x => show (ℰ y, ℰ z, |I3 H x y z - I3 G x y z|) ≤ 1 from
      (av_le fun y => show (ℰ z, |I3 H x y z - I3 G x y z|) ≤ 1 from
        (av_le fun z => show |I3 H x y z - I3 G x y z| ≤ 1 by
          unfold I3; split <;> split <;> norm_num).trans_eq (av_const _)).trans_eq
            (av_const _)).trans_eq (av_const _)
  rw [editDist_av, div_le_iff₀ hp] at h
  linarith

end EditAverages

/-! ### Partitioning the ordered triple average -/
section CrossAverages
variable {V I : Type*} [Fintype V] [DecidableEq I]

theorem card_fiber_eq_classSize (f : V → I) (i : I) :
    Fintype.card {x // f x = i} = classSize f i :=
  Fintype.card_subtype _

private theorem av_fiber (f : V → I) (i : I) (g : V → ℝ) :
    (ℰ x, ind (f x = i) * g x) =
      ((classSize f i : ℝ) / Fintype.card V) * (ℰ x : {x // f x = i}, g x) := by
  let W := {x // f x = i}
  have h : (∑ x, ind (f x = i) * g x) = ∑ x : {x // f x = i}, g x := by
    have eq (x : V) : ind (f x = i) * g x = if f x = i then g x else 0 := by
      by_cases hx : f x = i <;> simp [hx]
    simp only [eq, ← sum_filter]
    exact sum_subtype _ (by simp) g
  unfold av
  rw [h, ← card_fiber_eq_classSize]
  rcases isEmpty_or_nonempty W with hw|hw
  · simp [W] at hw
    simp
  · have hn : (Fintype.card {x // f x = i} : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hw).ne'
    field_simp

private theorem av_fiber_cube (f : V → I) (i : I) (g : V → V → V → ℝ) :
    (ℰ x, ℰ y, ℰ z, ind (f x = i) * (ind (f y = i) * (ind (f z = i) * g x y z))) =
      ((classSize f i : ℝ) / Fintype.card V)^3 *
        (ℰ x : {x // f x = i}, ℰ y : {x // f x = i}, ℰ z : {x // f x = i}, g x y z) := by
  have hxy (x y : V) :
      (ℰ z, ind (f x = i) * (ind (f y = i) * (ind (f z = i) * g x y z))) =
      ind (f x = i) * (ind (f y = i) * (((classSize f i : ℝ) / Fintype.card V) *
        (ℰ z : {x // f x = i}, g x y z))) := by rw [av_left, av_left, av_fiber]
  simp_rw [hxy]
  have hx (x : V) :
      (ℰ y, ind (f x = i) * (ind (f y = i) * (((classSize f i : ℝ) / Fintype.card V) *
        (ℰ z : {x // f x = i}, g x y z)))) =
      ind (f x = i) * (((classSize f i : ℝ) / Fintype.card V) *
        (((classSize f i : ℝ) / Fintype.card V) *
          (ℰ y : {x // f x = i}, ℰ z : {x // f x = i}, g x y z))) := by
    rw [av_left, av_fiber, av_left]
  simp_rw [hx]
  rw [av_fiber, av_left, av_left]
  ring

theorem av_cross_decomp [Fintype I] (f : V → I) (g : V → V → V → ℝ) :
    (ℰ x, ℰ y, ℰ z, g x y z) =
      (ℰ x, ℰ y, ℰ z, ind (¬(f x = f z ∧ f y = f z)) * g x y z) +
        ∑ i, ((classSize f i : ℝ) / Fintype.card V)^3 *
          (ℰ x : {x // f x = i}, ℰ y : {x // f x = i}, ℰ z : {x // f x = i}, g x y z) := by
  simp_rw [← av_fiber_cube f _ g]
  simp only [← av_sum, ← av_add]
  refine av_eq fun x => av_eq fun y => av_eq fun z => ?_
  rw [sum_eq_single (f z)]
  · by_cases hx : f x = f z <;> by_cases hy : f y = f z <;> simp [hx,hy]
  · intro i _ hi
    simp [hi.symm]
  · simp

variable [DecidableEq V] {q : ℕ}
local notation "J" => Fin (q^2+q+1)

def crossError (H : RGraph 3 V) (P : ProjectivePlane q) (f : V → J) :=
  ℰ x, ℰ y, ℰ z, ind (¬(f x = f z ∧ f y = f z)) *
    |I3 H x y z - I3 (planeHypergraph (t := q+1) P) (f x) (f y) (f z)|

theorem dbar_av_eq (H : RGraph 3 V) : dbar H = ℰ x, ℰ y, ℰ z, I3 H x y z := by
  rw [dbar_eq_sum]
  simp only [av, div_eq_mul_inv, ← sum_mul]
  ring

theorem density_cross_le (H : RGraph 3 V) (P : ProjectivePlane q) (f : V → J) :
    dbar H ≤ crossError H P f + dbar (pullGraph (planeHypergraph (t := q+1) P) f) +
      ∑ i, ((classSize f i : ℝ) / Fintype.card V)^3 *
        dbar (pullGraph H (Subtype.val : {x // f x = i} → V)) := by
  simp only [dbar_av_eq, I3_pullGraph]
  rw [av_cross_decomp f (I3 H)]
  apply add_le_add_left
  unfold crossError
  simp only [← av_add]
  refine av_le fun x => av_le fun y => av_le fun z => ?_
  erw [I3_pullGraph]
  by_cases h : f x = f z ∧ f y = f z
  · simp [h, I3]; split <;> norm_num
  · rw [ind_yes h, one_mul, one_mul]
    exact sub_le_iff_le_add.mp (le_abs_self _)

end CrossAverages

/-! ### Replacing vertices by their representatives
-/

namespace Sampling
section Replacement
variable {V I : Type*} [Fintype V] [DecidableEq V] {A : ExceptionalLabels V}
  {t : ℕ} {G : RGraph 3 V} {R : ResPartition G A t} {w : I → V}
  (c : clean R w) (diag : ∀ x, A.A x x = true)

include c diag
theorem wedge {i j k : I} (h : A.A (w i) (w j)) (e : A.A (w j) (w k)) :
    A.A (w i) (w k) := by
  by_cases ij : i = j
  · rwa [ij]
  by_cases jk : j = k
  · rwa [← jk]
  by_cases ik : i = k
  · rw [ik]; exact diag _
  exact Classical.byContradiction fun n => c j i k (Ne.symm ij) jk ik
    (.inl ⟨by rwa [A.symm],e,n⟩)

theorem normal_transport {i j u v : I} (e : A.A (w i) (w u)) (f : A.A (w j) (w v))
    (n : N_xy A (w u) (w v)) : N_xy A (w i) (w j) := by
  intro h
  exact n (wedge c diag (wedge c diag (by rwa [A.symm] : A.A (w u) (w i)) h) f)

theorem agree {i j k : I} (n : N_xy A (w i) (w j)) (m : N_xy A (w i) (w k)) :
    M3 G (w i) (w j) (w k) = ind (R.C_x (w i) (w j) (w k)) ∧
    (A.A (w j) (w k) → R.C_x (w i) (w j) (w k)) := by
  by_cases jk : j = k
  · subst k; simp [M3,I3,I3Prop,R.same,n]
  have ij : i ≠ j := by rintro rfl; exact n (diag _)
  have ik : i ≠ k := by rintro rfl; exact m (diag _)
  exact ⟨clean_compare R c ij ik jk n m,fun h => Classical.byContradiction fun ne =>
    c i j k ij ik jk (.inr (.inl ⟨h,n,m,ne⟩))⟩

theorem move_one {i j k l : I} (n : N_xy A (w i) (w j)) (m : N_xy A (w i) (w k))
    (e : A.A (w j) (w l)) : I3 G (w i) (w j) (w k) = I3 G (w i) (w l) (w k) := by
  have p := normal_transport c diag (diag (w i)) (by rwa [A.symm] : A.A (w l) (w j)) n
  have h := (agree c diag n p).2 e
  have b := (agree c diag n m).1
  rw [R.ceq h, ← (agree c diag p m).1, M3, M3] at b
  linarith only [b]

theorem two_equal {i j k : I} (n : N_xy A (w i) (w j)) (e : A.A (w j) (w k)) :
    I3 G (w i) (w j) (w k) = 0 := by
  have m := normal_transport c diag (diag (w i)) (by rwa [A.symm] : A.A (w k) (w j)) n
  obtain ⟨b,h⟩ := agree c diag n m
  rw [ind_yes (h e), M3] at b
  linarith

theorem replacements [DecidableEq I] {i j k u v z : I}
    (ei : A.A (w i) (w u)) (ej : A.A (w j) (w v)) (ek : A.A (w k) (w z))
    (norm : ∀ a b, a ∈ ({u,v,z} : Finset I) → b ∈ ({u,v,z} : Finset I) →
        a ≠ b → N_xy A (w a) (w b))
    (indep : (u = z ∧ v = z) → ∀ x y l, A.A x y → I3 G x y l = 0) :
    I3 G (w i) (w j) (w k) = I3 G (w u) (w v) (w z) := by
  have uv := norm u v (by simp) (by simp)
  have uz := norm u z (by simp) (by simp)
  have vz := norm v z (by simp) (by simp)
  have same {a b l : I} (x : A.A (w a) (w l)) (y : A.A (w b) (w l)) :
      A.A (w a) (w b) := wedge c diag x (by rwa [A.symm])
  by_cases h : u = z
  · subst z
    by_cases e : v = u
    · subst v; rw [indep ⟨rfl,rfl⟩ _ _ _ (same ei ej),indep ⟨rfl,rfl⟩ _ _ _ (diag _)]
    rw [I3_symm, two_equal c diag (normal_transport c diag ej ei (vz e)) (same ei ek)]
    simp [I3,I3Prop]
  by_cases e : v = z
  · subst z
    rw [two_equal c diag (normal_transport c diag ei ej (uv h)) (same ej ek)]
    simp [I3,I3Prop]
  by_cases b : u = v
  · subst v
    have n := normal_transport c diag ei ek (uz h)
    rw [N_symm] at n
    rw [← irot G (w k),two_equal c diag n (same ei ej)]
    simp [I3,I3Prop]
  have ij := normal_transport c diag ei ej (uv b)
  rw [N_symm] at ij
  have jkn := normal_transport c diag ej ek (vz e)
  have uk := normal_transport c diag (diag (w u)) ek (uz h)
  calc
    _ = I3 G (w u) (w j) (w k) := by
      rw [I3_symm, move_one c diag ij jkn ei, I3_symm]
    _ = I3 G (w u) (w v) (w k) :=
      move_one c diag (normal_transport c diag (diag (w u)) ej (uv b)) uk ej
    _ = _ := by rw [I3_swap23, move_one c diag uk (uv b) ek, I3_swap23]
end Replacement
end Sampling

namespace Sampling

section ClassErrors
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq V] [Nonempty V] {A : ExceptionalLabels V}

def wrong (A : ExceptionalLabels V) (a : I → V) (f : V → I) (x : V) :=
  ind (¬ A.A (a (f x)) x = true)

theorem good_classes (a : I → V) {b : ℝ} (hb : 0 ≤ b)
    (sizes : ∀ i, |h_x A (a i) - 1 / (Fintype.card I : ℝ)| ≤ b)
    (pairs : ∀ i j, i ≠ j → uMass (H_x A (a i) ∩ H_x A (a j)) ≤ b) :
    ∃ f : V → I, Equitable f ∧
      av (wrong A a f) ≤ 3 * (Fintype.card I : ℝ) * (Fintype.card I + 1) * b ∧
      (b = 0 → ∀ i, (classSize f i : ℝ) = (Fintype.card V : ℝ) / Fintype.card I) := by
  obtain ⟨f,hf⟩ := assign a hb pairs
  let s : ℝ := Fintype.card I
  let n : ℝ := Fintype.card V
  have hs : 0 < s := by unfold s; positivity
  have hn : 0 < n := by unfold n; positivity
  let hit (x : V) (i : I) := ind (f x = i ∧ A.A (a i) x)
  have hi (i : I) : 1/s - (s+1)*b ≤ ℰ x, hit x i := by
    have eq : h_x A (a i) = (ℰ x, hit x i) + loss A a f i := by
      rw [h_x, loss, ← av_add]
      refine av_eq fun x => ?_
      by_cases h : f x = i <;> simp [hit,h]
    change 1/(Fintype.card I : ℝ) - (Fintype.card I + 1)*b ≤ _
    linarith only [(abs_le.mp (sizes i)).1, hf i, eq]
  have bad : av (wrong A a f) ≤ s*(s+1)*b := by
    have e : (ℰ x, ∑ i, hit x i) = 1 - av (wrong A a f) := by
      rw [← av_const (V := V) 1, ← av_sub]
      refine av_eq fun x => ?_
      rw [sum_eq_single_of_mem _ (mem_univ (f x)) (fun j _ ne => by simp [hit,Ne.symm ne])]
      by_cases h : A.A (a (f x)) x <;> simp [hit,wrong,h]
    have l := sum_le_sum (s := univ) fun i _ => hi i
    rw [← av_sum hit, e, sum_const, card_univ, nsmul_eq_mul] at l
    change s * _ ≤ _ at l
    rw [mul_sub, mul_one_div_cancel hs.ne'] at l
    linarith
  let dev (i : I) := (classSize f i : ℝ) - n/s
  have di (i : I) : -(n * ((s+1)*b)) ≤ dev i := by
    have l := (hi i).trans (av_le (fun x => ind_mono
      (show f x = i ∧ A.A (a i) x = true → f x = i from And.left)))
    rw [ind_av] at l
    change _ ≤ (classSize f i : ℝ) / n at l
    rw [le_div_iff₀ hn, sub_mul, mul_comm (1/s), mul_one_div] at l
    unfold dev
    linarith
  have total : ∑ i, dev i = 0 := by
    unfold dev
    rw [sum_sub_distrib, ← Nat.cast_sum, sum_classSize, sum_const, card_univ, nsmul_eq_mul]
    change n - s * (n/s) = 0
    field_simp
    ring
  have absSum : (∑ i, |dev i|) ≤ 2 * s*(s+1)*b*n := by
    have e := sum_le_sum (s := univ) fun i _ => show |dev i| ≤ dev i + 2*(n*((s+1)*b)) by
      exact abs_le.mpr ⟨by linarith [di i], le_add_of_nonneg_right (by positivity)⟩
    rw [sum_add_distrib, total, zero_add, sum_const, card_univ, nsmul_eq_mul] at e
    exact e.trans_eq (by change s * _ = _; ring)
  obtain ⟨g,he,move⟩ := equitable_rounding f
  let m := univ.filter fun x => f x ≠ g x
  have bound : (m.card : ℝ) ≤ 2*s*(s+1)*b*n := move.trans absSum
  refine ⟨g,he,?_,?_⟩
  · have step (x : V) : wrong A a g x ≤ wrong A a f x + ind (f x ≠ g x) := by
      by_cases e : f x = g x
      · simp [wrong,e]
      rw [ind_yes e]
      exact (ind_one _).trans (le_add_of_nonneg_left (ind_nn _))
    refine (av_le step).trans ?_
    rw [av_add, ind_av]
    have l : (m.card : ℝ) / n ≤ 2*s*(s+1)*b := (div_le_iff₀ hn).mpr bound
    change _ + (m.card : ℝ) / n ≤ 3*s*(s+1)*b
    linarith
  · intro e i
    rw [e, mul_zero, zero_mul] at bound absSum
    have z : m = ∅ := card_eq_zero.mp (by exact_mod_cast le_antisymm bound (Nat.cast_nonneg _))
    have fg : f = g := by
      funext x
      by_contra ne
      have h : x ∈ m := mem_filter.mpr ⟨mem_univ _,ne⟩
      rw [z] at h
      exact notMem_empty _ h
    rw [← fg]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      ((single_le_sum (fun j _ => abs_nonneg (dev j)) (mem_univ i)).trans absSum))

end ClassErrors
end Sampling

namespace Sampling
section RepresentativeEstimate
variable {V : Type*} [Fintype V] [DecidableEq V] {A : ExceptionalLabels V}
  {t : ℕ} {G : RGraph 3 V} {R : ResPartition G A t} {d : ℝ}
local notation "X" => Fin (sParam t)
variable {a : Fin (sParam t) → V}

theorem triple_bound [Nonempty V] (ha : Successful R d a)
    (diag : ∀ x, A.A x x = true) (f : V → X) (F : V → V → V → ℝ)
    (le : ∀ x y z, F x y z ≤ 1)
    (zero : ∀ x y z, ((f x = f z ∧ f y = f z) → ∀ i j k, A.A i j → I3 G i j k = 0) →
      I3 G x y z = I3 G (a (f x)) (a (f y)) (a (f z)) → F x y z ≤ 0)
    (skip : ∀ x y z, f x = f z ∧ f y = f z → F x y z ≤ 0 ∨
      ∀ i j k, A.A i j → I3 G i j k = 0) :
    (ℰ x, ℰ y, ℰ z, F x y z) ≤ miss R a + 3 * av (wrong A a f) := by
  let p (b : Fin 3 → V) := ¬ clean R (Sum.elim a b)
  have pt (b : Fin 3 → V) : F (b 0) (b 1) (b 2) ≤ ind (p b) +
      wrong A a f (b 0) + wrong A a f (b 1) + wrong A a f (b 2) := by
    have nn (i : Fin 3) : 0 ≤ wrong A a f (b i) := ind_nn _
    have l := le (b 0) (b 1) (b 2)
    by_cases h : p b
    · rw [ind_yes h]; linarith [nn 0, nn 1, nn 2]
    rw [ind_no h]
    have hit (i : Fin 3) (fail : ¬ A.A (b i) (a (f (b i))) = true) :
        wrong A a f (b i) = 1 := ind_yes (by rwa [A.symm])
    by_cases h₀ : A.A (b 0) (a (f (b 0)))
    · by_cases h₁ : A.A (b 1) (a (f (b 1)))
      · by_cases h₂ : A.A (b 2) (a (f (b 2)))
        · refine le_trans ?_ (by linarith [nn 0,nn 1,nn 2] :
            (0:ℝ) ≤ 0 + wrong A a f (b 0) + wrong A a f (b 1) + wrong A a f (b 2))
          by_contra! pos
          have indep (e : f (b 0) = f (b 2) ∧ f (b 1) = f (b 2)) :=
            (skip _ _ _ e).resolve_left pos.not_ge
          have c : clean R (Sum.elim a b) := not_not.mp h
          apply pos.not_ge
          apply zero _ _ _ indep
          refine replacements c diag (i := .inr 0) (j := .inr 1) (k := .inr 2)
            (u := .inl (f (b 0))) (v := .inl (f (b 1))) (z := .inl (f (b 2)))
            h₀ h₁ h₂ ?_ (fun e => indep ⟨Sum.inl.inj e.1,Sum.inl.inj e.2⟩)
          intro i j hi hj ij
          have ex (l : X ⊕ Fin 3)
              (hl : l ∈ ({.inl (f (b 0)),.inl (f (b 1)),.inl (f (b 2))} : Finset (X ⊕ Fin 3))) :
              ∃ k, l = Sum.inl k := by
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
          obtain ⟨u,rfl⟩ := ex i hi
          obtain ⟨v,rfl⟩ := ex j hj
          exact ha.norm u v (fun e => ij (congrArg _ e))
        · linarith [hit 2 h₂,nn 0,nn 1]
      · linarith [hit 1 h₁,nn 0,nn 2]
    · linarith [hit 0 h₀,nn 1,nn 2]
  have m := av_le pt
  rw [three 0 1 2 (by decide) (by decide) (by decide) F, av_add, av_add, av_add,
    one 0 (wrong A a f), one 1 (wrong A a f), one 2 (wrong A a f)] at m
  unfold miss
  unfold p at m
  linarith only [m]

theorem sample_classes [Nonempty V] (ha : efficient R a) :
    ∃ f : V → X, Equitable f ∧
      av (wrong A a f) ≤ 3*(sParam t : ℝ)*(sParam t+1)*cost R a ∧
      (cost R a = 0 → ∀ i, (classSize f i : ℝ) = (Fintype.card V : ℝ) / sParam t) := by
  have : Nonempty X := ⟨⟨0,Nat.succ_pos _⟩⟩
  obtain ⟨nn,v,p,_⟩ := cost_bounds R a
  have sz (i : X) : |h_x A (a i) - 1 / (Fintype.card X : ℝ)| ≤ cost R a := by
    rw [Fintype.card_fin]
    exact (le_add_of_nonneg_right (R.px_nn _)).trans (v i)
  have inter (i j : X) (ne : i ≠ j) :
      uMass (H_x A (a i) ∩ H_x A (a j)) ≤ cost R a := by
    have b := p i j
    rw [pairCost,ind_yes (ha.1 i (mem_univ _) j (mem_univ _) ne),one_mul] at b
    exact (le_add_of_nonneg_right (by unfold uMass; positivity)).trans b
  simpa only [Fintype.card_fin] using good_classes a nn sz inter

theorem i_diff {W : Type*} [Fintype W] [DecidableEq W] (H : RGraph 3 V) (J : RGraph 3 W)
    (x y z : V) (i j k : W) : |I3 H x y z - I3 J i j k| ≤ 1 := by
  unfold I3
  split <;> split <;> norm_num

theorem edit_estimate [Nonempty V] (ht : 3 ≤ t) (diag : ∀ x, A.A x x = true)
    (h : extractionError R < threshold (sParam t)) :
    ∃ (P : ProjectivePlane (t-1)) (f : V → X), Equitable f ∧
      (extractionError R = 0 → ∀ i, (classSize f i : ℝ) = (Fintype.card V : ℝ) / sParam t) ∧
      crossError G P f ≤ editCoeff (sParam t) * extractionError R ∧
      ((∀ i j k, A.A i j → I3 G i j k = 0) →
        6 * (editDist G (pullGraph (planeHypergraph (t := t-1+1) P) f) : ℝ) /
          (Fintype.card V : ℝ)^3 ≤ editCoeff (sParam t) * extractionError R) := by
  obtain ⟨a,ha⟩ := obtain_efficient R diag h
  have good := efficient_success R ht h ha
  obtain ⟨_,P,plane⟩ := plane_of_success ht good diag (Real.sqrt_nonneg _)
    (small (Nat.succ_pos _) (extractionError_nn R) h).2.2.2
  obtain ⟨f,eq,bad,bal⟩ := sample_classes ha
  let J : RGraph 3 X := planeHypergraph (t := t-1+1) P
  have pp (i j k : X) : I3 G (a i) (a j) (a k) = I3 J i j k := by
    exact plane i j k
  have bound : miss R a + 3 * av (wrong A a f) ≤ editCoeff (sParam t) * extractionError R := by
    have e := mul_le_mul_of_nonneg_left ha.2
      (show 0 ≤ 1 + 9*(sParam t:ℝ)*(sParam t+1) by positivity)
    unfold editCoeff
    linarith only [e,(cost_bounds R a).2.2.2,bad]
  refine ⟨P,f,eq,fun z => bal (le_antisymm (ha.2.trans_eq (by rw [z,mul_zero]))
    (cost_bounds R a).1),?_,?_⟩
  · let F (x y z : V) := ind (¬(f x = f z ∧ f y = f z)) *
      |I3 G x y z - I3 J (f x) (f y) (f z)|
    refine (triple_bound good diag f F (fun x y z =>
      (mul_le_of_le_one_left (abs_nonneg _) (ind_one _)).trans (i_diff G J x y z _ _ _))
      ?_ ?_).trans bound
    · intro x y z _ e
      rw [pp] at e
      unfold F
      rw [e,sub_self,abs_zero,mul_zero]
    · intro x y z e
      left; unfold F; rw [ind_no (not_not.mpr e),zero_mul]
  · intro indep
    rw [← editDist_av]
    refine (triple_bound good diag f (fun x y z => |I3 G x y z - I3 (pullGraph J f) x y z|)
      (fun x y z => i_diff ..) ?_ (fun _ _ _ _ => .inr indep)).trans bound
    intro x y z _ e
    rw [pp] at e
    rw [I3_pullGraph,e,sub_self,abs_zero]

theorem cross_of_extraction [Nonempty V] (ht : 3 ≤ t) (R : ResPartition G A t)
    (diag : ∀ x, A.A x x = true) (h : extractionError R < threshold (sParam t)) :
    ∃ (P : ProjectivePlane (t-1)) (f : V → X), Equitable f ∧
      crossError G P f ≤ editCoeff (sParam t) * extractionError R := by
  obtain ⟨P,f,he,_,c,_⟩ := edit_estimate ht diag h
  exact ⟨P,f,he,c⟩
end RepresentativeEstimate
end Sampling

/-! ### Corollary 1. Exact equality
-/

section FiniteEquality
open Sampling
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {H : RGraph 3 V}

theorem editDist_eq_zero (H G : RGraph 3 V) : editDist H G = 0 ↔ H = G := by
  constructor
  · intro e
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp e
    have l : H.edges = G.edges := Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp a))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp b))
    cases H; cases G
    congr
  · rintro rfl; simp [editDist]

theorem uncovered_missing (H : RGraph 3 V) (i j k : V) (h : (uncoveredLabels H).A i j) :
    I3 H i j k = 0 := by
  exact ite_eq_right (fun e => covered_of_edge e h)

theorem corollary_1_finite_equality (ht : 3 ≤ t) (hne : H.edges.Nonempty)
    (hH : IsDaisyFree 3 t H) (hc : cStar t ≤ (minPosCodegree H : ℝ) / Fintype.card V) :
    IsBalancedPlaneBlowup (t-1) H ∧ (sParam t ∣ Fintype.card V) ∧
      (minPosCodegree H : ℝ) / Fintype.card V = cStar t := by
  have hv := lt_of_lt_of_le (minPosCodegree_pos (by decide) hne) (minPosCodegree_le_card H)
  have : Nonempty V := Fintype.card_pos_iff.mp hv
  have eq := (luo_positive_codegree_upper ht hH hne).antisymm hc
  let R := residual (by omega : 2 ≤ t) hH (uncoveredLabels H)
  have z : extractionError R = 0 := by
    have m := positive_extraction_bound R ht (by linarith only [hc,cStar_lower ht])
    rw [eq,sub_self,mul_zero] at m
    exact m.antisymm (extractionError_nn R)
  obtain ⟨P,f,_,bal,_,ed⟩ := edit_estimate (R := R) ht (uncovered_diag H)
    (z.trans_lt (threshold_pos (Nat.succ_pos _)))
  have b := bal z
  have dist := ed (uncovered_missing H)
  rw [z,mul_zero,div_le_iff₀ (by positivity),zero_mul] at dist
  have zero : editDist H (pullGraph (planeHypergraph (t := t-1+1) P) f) = 0 := by
    exact Nat.cast_eq_zero (R := ℝ) |>.mp (le_antisymm (by linarith only [dist]) (Nat.cast_nonneg _))
  have same (i j) : classSize f i = classSize f j :=
    Nat.cast_injective (R := ℝ) ((b i).trans (b j).symm)
  refine ⟨⟨P,f,same,(editDist_eq_zero ..).mp zero⟩,?_,eq⟩
  let i : Fin (sParam t) := ⟨0,Nat.succ_pos _⟩
  refine ⟨classSize f i,?_⟩
  calc
    _ = ∑ j, classSize f j := (sum_classSize f).symm
    _ = ∑ _ : Fin (sParam t), classSize f i := sum_congr rfl fun j _ => same j i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end FiniteEquality

/-! ### Restoring vertices after pruning
-/

namespace Pruning

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

private theorem extend_step (T : Finset V) (f : V → I)
    (hf : ∀ i j, (T.filter (fun x => f x = i)).card ≤ (T.filter (fun x => f x = j)).card + 1) :
    ∃ g : V → I, Equitable g ∧ ∀ x ∈ T, g x = f x := by
  by_cases h : T = univ
  · subst T
    exact ⟨f,hf,fun _ _ => rfl⟩
  obtain ⟨x,hx⟩ : ∃ x, x ∉ T := by
    by_contra! hall
    exact h (eq_univ_of_forall hall)
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => (T.filter (fun x => f x = i)).card)
    univ_nonempty
  let f' := Function.update f x j
  have e (y : V) (hy : y ∈ T) : f' y = f y :=
    Function.update_of_ne (show y ≠ x from fun h => hx (h ▸ hy)) _ _
  have size (i : I) : ((insert x T).filter (fun y => f' y = i)).card =
      (T.filter (fun y => f y = i)).card + if j = i then 1 else 0 := by
    have q : T.filter (fun y => f' y = i) = T.filter (fun y => f y = i) :=
      filter_congr fun y hy => by rw [e y hy]
    rw [filter_insert,q,show f' x = j from Function.update_self ..]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji,card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
    · rw [ite_eq_right hji,ite_eq_right hji,add_zero]
  have hf' : ∀ i k, ((insert x T).filter (fun y => f' y = i)).card ≤
      ((insert x T).filter (fun y => f' y = k)).card + 1 := by
    intro i k
    rw [size,size]
    by_cases hji : j = i
    · subst i
      have m : (T.filter (fun y => f y = j)).card ≤ (T.filter (fun y => f y = k)).card :=
        hj k (mem_univ _)
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right hji]
      have a := hf i k
      omega
  obtain ⟨g,hg,hgf⟩ := extend_step (insert x T) f' hf'
  exact ⟨g,hg,fun y hy => (hgf y (mem_insert_of_mem hy)).trans (e y hy)⟩
termination_by Fintype.card V - T.card
decreasing_by
  have hc := card_lt_card (show T ⊂ univ from ssubset_iff_of_subset (subset_univ T) |>.mpr
    ⟨x,mem_univ _,hx⟩)
  rw [card_univ] at hc
  rw [card_insert_of_notMem hx]
  omega

/-- Insert the discarded vertices one by one into smallest classes. -/
theorem extend_equitable {S : Finset V} {f : S → I} (hf : Equitable f) :
    ∃ g : V → I, Equitable g ∧ ∀ x : S, g x.1 = f x := by
  let h : V → I := fun x => if hx : x ∈ S then f ⟨x,hx⟩ else Classical.arbitrary I
  have e (x : S) : h x.1 = f x := by simp [h,x.2]
  have c (i : I) : (S.filter fun x => h x = i).card = classSize f i := by
    symm
    refine card_bij (fun x _ => x.1) ?_ ?_ ?_
    · exact fun x hx => mem_filter.mpr ⟨x.2,(e x).trans (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,(e ⟨x,hx⟩).symm.trans he⟩,rfl⟩
  obtain ⟨g,hg,hgh⟩ := extend_step S h (fun i j => by rw [c,c]; exact hf i j)
  exact ⟨g,hg,fun x => (hgh x x.2).trans (e x)⟩

end Pruning

namespace Pruning
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {S : Finset V} [Nonempty ↥S] {d : ℝ}

private theorem restore_one (hs : (Fintype.card V : ℝ) - S.card ≤ d * Fintype.card V)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    av f ≤ (ℰ x : S, f x) + d := by
  have h : av f ≤ ℰ x, ind (x ∈ S) * f x + (1 - ind (x ∈ S)) := by
    refine av_le fun x => ?_
    by_cases e : x ∈ S
    · simp [e]
    · simpa [e] using hu x
  rw [av_add,av_sub,av_const,av_filter,ind_av,filter_mem_eq_inter,univ_inter] at h
  apply h.trans
  apply add_le_add
  · have a : (ℰ x : S, f x) = (∑ x ∈ S, f x) / S.card := by
      rw [av, Fintype.card_coe,S.sum_coe_sort f]
    rw [a]
    have pos : 0 < S.card := by rw [← Fintype.card_coe]; exact Fintype.card_pos
    exact div_le_div_of_nonneg_left (sum_nonneg fun x _ => hf x) (by positivity)
      (by exact_mod_cast card_le_univ S)
  · rw [uMass,sub_le_comm,le_div_iff₀ (by positivity)]
    linarith only [hs]

private theorem restore_three (hs : (Fintype.card V : ℝ) - S.card ≤ d * Fintype.card V)
    (f : V → V → V → ℝ) (hf : ∀ x y z, 0 ≤ f x y z) (hu : ∀ x y z, f x y z ≤ 1) :
    (ℰ x, ℰ y, ℰ z, f x y z) ≤ (ℰ x : S, ℰ y : S, ℰ z : S, f x y z) + 3*d := by
  have a (x y : V) : (ℰ z, f x y z) ≤ 1 :=
    (av_le (hu x y)).trans_eq (av_const _)
  have b (x : V) : (ℰ y, ℰ z, f x y z) ≤ 1 :=
    (av_le (a x)).trans_eq (av_const _)
  have p := restore_one hs (fun x => ℰ y, ℰ z, f x y z)
    (fun x => av_nn fun y => av_nn (hf x y)) b
  have q := av_le fun x : S => restore_one hs (fun y => ℰ z, f x y z)
    (fun y => av_nn (hf x y)) (a x)
  have r := av_le fun x : S => av_le fun y : S => restore_one hs (f x y) (hf x y) (hu x y)
  simp only [av_add,av_const] at q r
  linarith only [p,q,r]

theorem restore_cross {q : ℕ} (hs : (Fintype.card V : ℝ) - S.card ≤ d * Fintype.card V)
    (H : RGraph 3 V) (P : ProjectivePlane q) (f : S → Fin (q^2+q+1)) (hf : Equitable f) :
    ∃ g : V → Fin (q^2+q+1), Equitable g ∧
      crossError H P g ≤ crossError (pullGraph H (Subtype.val : S → V)) P f + 3*d := by
  obtain ⟨g,hg,e⟩ := extend_equitable hf
  let J := planeHypergraph (t := q+1) P
  let F (x y z : V) := ind (¬(g x = g z ∧ g y = g z)) *
    |I3 H x y z - I3 J (g x) (g y) (g z)|
  have h (x y z : V) : F x y z ≤ 1 := by
    unfold F
    exact (mul_le_of_le_one_left (abs_nonneg _) (ind_one _)).trans
      (Sampling.i_diff H J x y z (g x) (g y) (g z))
  refine ⟨g,hg,?_⟩
  have a := restore_three hs F (fun _ _ _ => mul_nonneg (ind_nn _) (abs_nonneg _)) h
  simpa only [crossError,I3_pullGraph,F,J,e] using a

end Pruning

section OrdinaryCross
universe u
open Sampling

/-- Pruning followed by equitable restoration loses at most three times
the discarded mass in the ordered cross-triple error. -/
theorem ordinary_cross_of_extraction {t : ℕ} (ht : 32 ≤ t)
    (extract : ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      {H : RGraph 3 V} {A : ExceptionalLabels V} (R : ResPartition H A t),
      (∀ x, A.A x x = true) → extractionError R < threshold (sParam t) →
      ∃ (P : ProjectivePlane (t-1)) (f : V → Fin (sParam t)), Equitable f ∧
        crossError H P f ≤ editCoeff (sParam t) * extractionError R) :
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
        N ≤ Fintype.card V → IsDaisyFree 3 t H → rhoStar t - ε ≤ dbar H →
        ∃ (P : ProjectivePlane (t-1)) (f : V → Fin (sParam t)), Equitable f ∧
          crossError H P f ≤ δ := by
  intro δ hd
  have hs : 0 < sParam t := Nat.succ_pos _
  have hp := editCoeff_pos hs
  let d := min (threshold (sParam t)) (δ / (editCoeff (sParam t) + 3))
  have h₀ : 0 < d := lt_min (threshold_pos hs) (by positivity)
  obtain ⟨ε,he,N,hN⟩ := ordinary_prune_general.{u} ht h₀
  refine ⟨ε,he,N,?_⟩
  intro V _ _ H hn hH hb
  obtain ⟨S,⟨x,hx⟩,hm,R,hr⟩ := hN H hn hH hb
  let : Nonempty V := ⟨x⟩
  let : Nonempty ↥S := ⟨⟨x,hx⟩⟩
  obtain ⟨P,f,hf,hb'⟩ := extract R (threshold_valid _).diag (hr.trans_le (min_le_left ..))
  obtain ⟨g,hg,hc⟩ := Pruning.restore_cross hm H P f hf
  have h' : d * (editCoeff (sParam t) + 3) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨P,g,hg,?_⟩
  linarith only [hc,hb',h',mul_lt_mul_of_pos_left hr hp]

end OrdinaryCross

/-! ### Recursive assembly and control of the internal densities
-/

section RecursiveAssembly
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
local notation "J" => Fin (q^2+q+1)

private theorem join_classes (P : ProjectivePlane q) (f : V → J)
    (G : ∀ i, RGraph 3 {x // f x = i}) :
    ∃ K : RGraph 3 V,
      (∀ x y z, ¬ (f x = f z ∧ f y = f z) →
        I3 K x y z = I3 (planeHypergraph (t := q+1) P) (f x) (f y) (f z)) ∧
      (∀ i, pullGraph K (Subtype.val : {x // f x = i} → V) = G i) := by
  let B := pullGraph (planeHypergraph (t := q+1) P) f
  let U (E : Finset V) := ∃ i, ∃ F ∈ (G i).edges, F.image Subtype.val = E
  let K : RGraph 3 V :=
    ⟨univ.filter (fun E => E ∈ B.edges ∨ U E), by
      intro E he
      rcases (mem_filter.mp he).2 with h|⟨i,F,hF,rfl⟩
      · exact B.uniform _ h
      · rw [card_image_of_injective _ Subtype.val_injective, (G i).uniform _ hF]⟩
  have mem (E : Finset V) : E ∈ K.edges ↔ E ∈ B.edges ∨ U E := by simp [K]
  have const (i : J) (F : Finset {x // f x = i}) (x : V) (hx : x ∈ F.image Subtype.val) :
      f x = i := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact v.property
  refine ⟨K, ?_, ?_⟩
  · intro x y z h
    have ho : ¬ U {x,y,z} := by
      rintro ⟨i,F,_,he⟩
      have a := const i F x (by rw [he]; simp)
      have b := const i F y (by rw [he]; simp)
      have c := const i F z (by rw [he]; simp)
      exact h ⟨a.trans c.symm, b.trans c.symm⟩
    refine Eq.trans (b := I3 B x y z) ?_ (I3_pullGraph _ _ _ _ _)
    simp only [I3, I3Prop, mem, ho, or_false]
  · intro i
    let p : {x // f x = i} → V := Subtype.val
    have ext' (A C : RGraph 3 {x // f x = i}) (h : A.edges = C.edges) : A = C := by
      cases A; cases C; cases h; rfl
    apply ext' (pullGraph K p) (G i)
    ext E
    rw [mem_pullGraph, mem]
    constructor
    · rintro ⟨hE, h|⟨j,F,hF,he⟩⟩
      · have sub : (E.image p).image f ⊆ {i} := by
          intro v hv
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
          exact mem_singleton.mpr (const i E x hx)
        have h1 := card_le_card sub
        erw [card_singleton, (planeHypergraph (t := q+1) P).uniform _ (mem_pullGraph.mp h).2] at h1
        omega
      · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by omega)
        have hij : j = i :=
          (const j F v.val (by rw [he]; exact mem_image_of_mem p hv)).symm.trans v.property
        subst j
        have := Finset.image_injective (Subtype.val_injective (p := fun x => f x = i)) he
        exact this ▸ hF
    · intro h
      exact ⟨(G i).uniform _ h, .inr ⟨i, E, h, rfl⟩⟩

theorem assemble_recursive (H : RGraph 3 V) (P : ProjectivePlane q) (f : V → J)
    (hs : q^2+q+1 ≤ Fintype.card V) (he : Equitable f)
    (G : ∀ i, RGraph 3 {x // f x = i}) (hG : ∀ i, IsEquitableRecursive q (G i)) :
    ∃ K : RGraph 3 V, IsEquitableRecursive q K ∧
      6 * (editDist H K : ℝ) / (Fintype.card V : ℝ)^3 ≤ crossError H P f +
        ∑ i, ((classSize f i : ℝ) / Fintype.card V)^3 *
          (6 * (editDist (pullGraph H (Subtype.val : {x // f x = i} → V)) (G i) : ℝ) /
            (classSize f i : ℝ)^3) := by
  obtain ⟨K,hc,hi⟩ := join_classes P f G
  refine ⟨K, .node P f hs he hc (fun i => by rw [hi]; exact hG i), le_of_eq ?_⟩
  rw [← editDist_av, av_cross_decomp f (fun x y z => |I3 H x y z - I3 K x y z|)]
  congr 1
  · refine av_eq fun x => av_eq fun y => av_eq fun z => ?_
    by_cases h : f x = f z ∧ f y = f z
    · simp [h]
    · rw [hc x y z h]
  · refine sum_congr rfl fun i _ => ?_
    rw [← hi, ← card_fiber_eq_classSize f i, ← editDist_av]
    simp only [I3_pullGraph]

omit [DecidableEq V] in
theorem Equitable.fiber_lt {I : Type*} [Fintype I] [DecidableEq I] {f : V → I}
    (h : Equitable f) (hs : 1 < Fintype.card I) (hn : Fintype.card I ≤ Fintype.card V)
    (i : I) : Fintype.card {x // f x = i} < Fintype.card V := by
  rw [card_fiber_eq_classSize]
  obtain ⟨j,_,hji⟩ := exists_mem_ne (show 1 < (univ : Finset I).card by simpa) i
  have hj : classSize f j ≤ ∑ k ∈ univ.erase i, classSize f k :=
    single_le_sum (f := classSize f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji,mem_univ _⟩)
  have hsum := sum_erase_add univ (classSize f) (mem_univ i)
  rw [sum_classSize] at hsum
  have := h i j
  omega

theorem exists_recursive (P : ProjectivePlane q) (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ K : RGraph 3 V, IsEquitableRecursive q K := by
  by_cases hs : q^2+q+1 ≤ Fintype.card V
  · have hq := P.two_le
    have hn : 1 < Fintype.card J := by rw [Fintype.card_fin]; omega
    have hp : Fintype.card J ≤ Fintype.card V := by rwa [Fintype.card_fin]
    have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨f, he, _⟩ := equitable_rounding (fun _ : V => Classical.choice ‹Nonempty J›)
    have smaller (i : J) : ∃ G : RGraph 3 {x // f x = i}, IsEquitableRecursive q G :=
      exists_recursive P _
    choose G hG using smaller
    obtain ⟨K,hK,_⟩ := assemble_recursive (emptyGraph 3 V) P f hs he G hG
    exact ⟨K,hK⟩
  · exact ⟨emptyGraph 3 V, .leaf (by omega) rfl⟩
termination_by Fintype.card V
decreasing_by exact he.fiber_lt hn hp i

/-- Both sets of candidate edit distances have a minimum whenever a plane exists. -/
theorem minBlowupEditDist_attained (P : ProjectivePlane q) (H : RGraph 3 V) :
    ∃ K, IsEquitablePlaneBlowup q K ∧ minBlowupEditDist q H = editDist H K := by
  have : Nonempty J := ⟨⟨0,Nat.succ_pos _⟩⟩
  obtain ⟨f,he,_⟩ := equitable_rounding (fun _ : V => (⟨0,Nat.succ_pos _⟩ : J))
  let K := pullGraph (planeHypergraph (t := q+1) P) f
  exact Nat.sInf_mem (s := {d : ℕ | ∃ G, IsEquitablePlaneBlowup q G ∧ d = editDist H G})
    ⟨_, K, ⟨P,f,he,rfl⟩,rfl⟩

theorem minRecursiveEditDist_attained (P : ProjectivePlane q) (H : RGraph 3 V) :
    ∃ K, IsEquitableRecursive q K ∧ minRecursiveEditDist q H = editDist H K := by
  obtain ⟨K,hK⟩ := exists_recursive P V
  exact Nat.sInf_mem (s := {d : ℕ | ∃ G, IsEquitableRecursive q G ∧ d = editDist H G})
    ⟨_,K,hK,rfl⟩

end RecursiveAssembly

/-! ### Controlling the deficits of all descendants

Fill each class with the same finite Goldwasser construction, with the
actual (possibly unequal) class weights. Taking its depth to infinity
bounds the sum of the cross density and the ideal internal contributions
exactly, without accumulated rounding errors.
-/
namespace RecursiveBounds
variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I] [DecidableEq I]

def frac (f : V → I) (i : I) : ℝ := (classSize f i : ℝ) / Fintype.card V

theorem ratio_bounds {f : V → I} (he : Equitable f) (hs : 4 ≤ Fintype.card I)
    (hn : 2 * Fintype.card I ≤ Fintype.card V) (i : I) :
    Fintype.card V ≤ 2 * Fintype.card I * classSize f i ∧
      1 / (2 * (Fintype.card I : ℝ)) ≤ frac f i ∧ frac f i ≤ 1/2 := by
  have hlo := sum_le_sum (s := univ) fun j _ => he j i
  have hhi := sum_le_sum (s := univ) fun j _ => he i j
  simp only [sum_classSize, sum_const, card_univ, smul_eq_mul, sum_add_distrib, mul_one] at hlo hhi
  have lo : Fintype.card V ≤ 2 * Fintype.card I * classSize f i := by
    rw [Nat.mul_add, Nat.mul_one] at hlo
    rw [mul_assoc]; omega
  have hi : 2 * classSize f i ≤ Fintype.card V := by
    have := Nat.mul_le_mul_right (classSize f i) hs
    omega
  have hv : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨lo, (div_le_div_iff₀ (by positivity) hv).mpr ?_, (div_le_div_iff₀ hv (by norm_num)).mpr ?_⟩
  · rw [one_mul, mul_comm (classSize f i : ℝ)]; exact_mod_cast lo
  · rw [one_mul, mul_comm (classSize f i : ℝ)]; exact_mod_cast hi

theorem contraction [Nonempty V] {f : V → I} (hf : ∀ i, frac f i ≤ 1/2) :
    ∑ i, frac f i ^ 3 ≤ 1/4 := by
  calc
    _ ≤ ∑ i, frac f i * (1/4) := by
      refine sum_le_sum fun i _ => ?_
      have hi : 0 ≤ frac f i := by unfold frac; positivity
      rw [pow_succ', sq]
      exact mul_le_mul_of_nonneg_left ((mul_self_le_mul_self hi (hf i)).trans_eq (by norm_num)) hi
    _ = 1/4 := by
      have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
      unfold frac
      rw [← sum_mul]
      simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_classSize, mul_inv_cancel₀ hn, one_mul]

private theorem same_mass (f : V → I) (hne : ∀ i, Nonempty {x // f x = i}) :
    (ℰ x, ℰ y, ℰ z, ind (f x = f z ∧ f y = f z)) = ∑ i, frac f i ^ 3 := by
  rw [av_cross_decomp f (fun x y z => ind (f x = f z ∧ f y = f z))]
  have h (p : Prop) : ind (¬p) * ind p = 0 := by by_cases hp : p <;> simp [hp]
  simp only [h, av, sum_const_zero, zero_div, zero_add]
  refine sum_congr rfl fun i _ => ?_
  have : Nonempty {x // f x = i} := hne i
  change frac f i ^ 3 * (ℰ x : {x // f x = i}, ℰ y : {x // f x = i},
    ℰ z : {x // f x = i}, ind (f x = f z ∧ f y = f z)) = _
  have hx (x : {x // f x = i}) : f x = i := x.2
  simp only [hx, and_self, ind_yes, av_const, mul_one]

variable [DecidableEq V] [DecidableEq W]

private theorem member (H : RGraph 3 W) (x y z : W) :
    I3Prop H x y z ↔ ({x,y,z} : Finset W) ∈ H.edges := by
  refine ⟨fun h => h.2.2.2, fun h => ?_⟩
  obtain ⟨a,b,c⟩ := card_triple_eq_three_iff.mp (H.uniform _ h)
  exact ⟨a,b,c,h⟩

private theorem step_lower (G : RGraph 3 I) (H : RGraph 3 W)
    (x y z : I) (a b c : W) :
    I3 G x y z + ind (x = z ∧ y = z) * I3 H a b c ≤
      I3 (goldwasserStep G H) (x,a) (y,b) (z,c) := by
  have h : 0 ≤ I3 (goldwasserStep G H) (x,a) (y,b) (z,c) := by rw [i_ind]; exact ind_nn _
  by_cases he : x = z ∧ y = z
  · obtain ⟨rfl, rfl⟩ := he
    rw [ind_yes ⟨rfl,rfl⟩, one_mul, i_ind G, ind_no (fun e => e.1 rfl), zero_add]
    by_cases ha : I3Prop H a b c
    · refine le_of_eq (((i_iff ..).mpr ha).trans ((i_iff ..).mpr ?_).symm)
      rw [member]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_triple_eq_three_iff.mpr
        ⟨ne_of_apply_ne Prod.snd ha.1, ne_of_apply_ne Prod.snd ha.2.1,
          ne_of_apply_ne Prod.snd ha.2.2.1⟩⟩, .inr ?_⟩
      simpa using ha.2.2.2
    · rwa [i_ind H, ind_no ha]
  · rw [ind_no he, zero_mul, add_zero]
    by_cases ha : I3Prop G x y z
    · refine le_of_eq (((i_iff ..).mpr ha).trans ((i_iff ..).mpr ?_).symm)
      rw [member]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_triple_eq_three_iff.mpr
        ⟨ne_of_apply_ne Prod.fst ha.1, ne_of_apply_ne Prod.fst ha.2.1,
          ne_of_apply_ne Prod.fst ha.2.2.1⟩⟩, .inl ?_⟩
      simpa using ha.2.2.2
    · rwa [i_ind G, ind_no ha]

private theorem fill_lower [Nonempty W] (G : RGraph 3 I) (H : RGraph 3 W)
    (f : V → I) (hne : ∀ i, Nonempty {x // f x = i}) :
    dbar (pullGraph G f) + (∑ i, frac f i ^ 3) * dbar H ≤
      dbar (pullGraph (goldwasserStep G H) (fun p : V × W => (f p.1,p.2))) := by
  rw [← same_mass f hne]
  have h := av_le fun x => av_le fun a => av_le fun y => av_le fun b =>
    av_le fun z => av_le fun c => step_lower G H (f x) (f y) (f z) a b c
  simp only [dbar_av_eq, Sampling.av_prod, I3_pullGraph]
  simp only [av_add, av_left, av_right, av_const] at h
  exact h

theorem cap {t : ℕ} [Nonempty V] (ht : 32 ≤ t) (P : ProjectivePlane (t-1))
    (f : V → Fin (sParam t)) (hne : ∀ i, Nonempty {x // f x = i}) :
    dbar (pullGraph (planeHypergraph P) f) + (∑ i, frac f i ^ 3) * rhoStar t ≤ rhoStar t := by
  have hl := ((tendsto_goldwasser P).const_mul (∑ i, frac f i ^ 3)).const_add
    (dbar (pullGraph (planeHypergraph P) f))
  apply le_of_tendsto hl
  refine Eventually.of_forall fun j => ?_
  have : NeZero (sParam t) := ⟨by unfold sParam; omega⟩
  have ht' : 2 ≤ t := by omega
  refine (fill_lower (planeHypergraph P) (goldwasser P j) f hne).trans ?_
  rw [dbar_eq_ordered_density]
  exact (ordered_density_le_pi3 ht' (pullGraph_daisyFree ht'
    (hasPartiteLinks_imp_daisyFree (goldwasserStep_partite (planeHypergraph_hasPartiteLinks P)
      (goldwasser_hasPartiteLinks P j))) _)).trans (theorem_A_upper ht).2

end RecursiveBounds

namespace RecursiveBounds
universe u
variable {t : ℕ}
local notation "J" => Fin (sParam t)

/-- The hypothesis only concerns triples that are not internal to one class. -/
def CrossStability (t : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → IsDaisyFree 3 t H → rhoStar t - ε ≤ dbar H →
      ∃ (P : ProjectivePlane (t-1)) (f : V → Fin (sParam t)), Equitable f ∧ crossError H P f ≤ δ

private theorem child_deficit {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (ht : 32 ≤ t) (H : RGraph 3 V) (hH : IsDaisyFree 3 t H)
    (P : ProjectivePlane (t-1)) (f : V → J) (hne : ∀ i, Nonempty {x // f x = i}) (i : J) :
    frac f i ^ 3 * (rhoStar t - dbar (pullGraph H (Subtype.val : {x // f x = i} → V))) ≤
      crossError H P f + (rhoStar t - dbar H) := by
  let L (j : J) := pullGraph H (Subtype.val : {x // f x = j} → V)
  have hd (j : J) (_ : j ∈ univ) : 0 ≤ frac f j ^ 3 * (rhoStar t - dbar (L j)) := by
    have : Nonempty {x // f x = j} := hne j
    apply mul_nonneg (by unfold frac; positivity)
    rw [sub_nonneg, dbar_eq_ordered_density]
    have ht' : 2 ≤ t := by omega
    exact (ordered_density_le_pi3 ht' (pullGraph_daisyFree ht' hH _)).trans (theorem_A_upper ht).2
  have hd' : dbar H ≤ crossError H P f + dbar (pullGraph (planeHypergraph P) f)
      + ∑ j, frac f j ^ 3 * dbar (L j) := density_cross_le H P f
  refine (single_le_sum hd (mem_univ i)).trans ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith only [hd', cap ht P f hne]

private theorem depth (ht : 32 ≤ t) (hp : Nonempty (ProjectivePlane (t-1)))
    (cross : CrossStability.{u} t) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → IsDaisyFree 3 t H → rhoStar t - ε ≤ dbar H →
      ∃ K, IsEquitableRecursive (t-1) K ∧
        6 * (editDist H K : ℝ) / (Fintype.card V : ℝ)^3 ≤ 6 * (1/2 : ℝ)^k := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, 1, ?_⟩
    intro V _ _ H hn _ _
    obtain ⟨K,hK⟩ := exists_recursive hp.some V
    have hv : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
    refine ⟨K,hK,?_⟩
    rw [pow_zero, mul_one, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (editDist_le_cube H K) (by norm_num)
  | succ k ih =>
    obtain ⟨ε,hε,N,hN⟩ := ih
    have hs : 4 ≤ sParam t := by unfold sParam; omega
    have hs' : (0 : ℝ) < sParam t := Nat.cast_pos.mpr (by omega)
    let a : ℝ := 1 / (2 * (sParam t : ℝ))
    let b : ℝ := 6 * (1/2 : ℝ)^k
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < b := by unfold b; positivity
    let δ := min (a^3 * ε / 2) (b / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨τ,hτ,M,hM⟩ := cross δ hδ
    refine ⟨min τ δ, lt_min hτ hδ, max M (2 * sParam t * (N+1)), ?_⟩
    intro V _ _ H hn hH hd
    obtain ⟨hnM,hnN⟩ := max_le_iff.mp hn
    have hv : 2 * sParam t ≤ Fintype.card V :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos N)).trans hnN
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨P,f,he,hc⟩ := hM H hnM hH ((sub_le_sub_left (min_le_left τ δ) _).trans hd)
    have bounds (i : J) : Fintype.card V ≤ 2 * sParam t * classSize f i ∧
        a ≤ frac f i ∧ frac f i ≤ 1/2 := by
      simpa only [Fintype.card_fin, a] using
        ratio_bounds he (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) i
    have size (i : J) : N+1 ≤ Fintype.card {x // f x = i} := by
      rw [card_fiber_eq_classSize]
      exact Nat.le_of_mul_le_mul_left (hnN.trans (bounds i).1) (by omega)
    have ne (i : J) : Nonempty {x // f x = i} := Fintype.card_pos_iff.mp
      (lt_of_lt_of_le (Nat.succ_pos _) (size i))
    let L (i : J) := pullGraph H (Subtype.val : {x // f x = i} → V)
    have child (i : J) : rhoStar t - ε ≤ dbar (L i) := by
      have h₁ : rhoStar t - dbar H ≤ δ := by linarith [min_le_right τ δ]
      have h₂ := child_deficit ht H hH P f ne i
      have h₃ : a^3 * ε ≤ frac f i ^ 3 * ε :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (bounds i).2.1 3) hε.le
      have h₄ : 0 < frac f i := ha.trans_le (bounds i).2.1
      apply sub_le_comm.mp
      apply le_of_mul_le_mul_left _ (pow_pos h₄ 3)
      change frac f i ^ 3 * (rhoStar t - dbar (L i)) ≤ _ at h₂
      linarith only [h₁,h₂,h₃,hc,show δ ≤ a^3*ε/2 from min_le_left _ _]
    have ih' (i : J) := hN (L i) (Nat.le_of_succ_le (size i))
      (pullGraph_daisyFree (by omega : 2 ≤ t) hH _) (child i)
    choose G hG hcost using ih'
    have assembled : ∃ K, IsEquitableRecursive (t-1) K ∧
        6 * (editDist H K : ℝ) / (Fintype.card V : ℝ)^3 ≤ crossError H P f +
          ∑ i, frac f i ^ 3 * (6 * (editDist (L i) (G i) : ℝ) / (classSize f i : ℝ)^3) :=
      assemble_recursive H P f (by change sParam t ≤ Fintype.card V; omega) he G hG
    obtain ⟨K,hK,hcostK⟩ := assembled
    refine ⟨K,hK,hcostK.trans (le_trans (b := b/4 + 1/4 * b)
      (add_le_add (hc.trans (min_le_right _ _)) ?_) ?_)⟩
    · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (show 6 * (editDist (L i) (G i) : ℝ) / (classSize f i : ℝ)^3 ≤ b by
          rw [← card_fiber_eq_classSize]; exact hcost i)
        (by unfold frac; positivity : 0 ≤ frac f i ^ 3)).trans
          (show (∑ i, frac f i ^ 3 * b) ≤ 1/4 * b by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (contraction fun i => (bounds i).2.2) hb.le)
    · unfold b
      rw [pow_succ]
      exact le_of_eq (by ring)

end RecursiveBounds

section RecursiveConclusion
universe u

theorem corollary_2_ordinary_density_stability_of_cross {t : ℕ} (ht : 32 ≤ t)
    (hp : Nonempty (ProjectivePlane (t-1))) (cross : RecursiveBounds.CrossStability.{u} t)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → IsDaisyFree 3 t H →
      rhoStar t - δ ≤ (H.edges.card : ℝ) / (Fintype.card V).choose 3 →
      (minRecursiveEditDist (t-1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3 := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hη)).exists
  obtain ⟨ε,hε,N,hN⟩ := RecursiveBounds.depth ht hp cross k
  obtain ⟨M,hM⟩ := ordered_density_of_ratio.{u} (t := t) hε
  refine ⟨ε/2, by positivity, max 1 (max N M), ?_⟩
  intro V _ _ H hn hH hd
  obtain ⟨hpos,h₁⟩ := max_le_iff.mp hn
  obtain ⟨hnN,hnM⟩ := max_le_iff.mp h₁
  have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hpos
  obtain ⟨K,hK,hcost⟩ := hN H hnN hH (hM H hnM hd)
  refine (Nat.cast_le.mpr (minRecursiveEditDist_le H hK)).trans ?_
  rw [div_le_iff₀ (by positivity)] at hcost
  have hpow : (1/2 : ℝ)^k < η := hk
  linarith only [hcost,mul_le_mul_of_nonneg_right hpow.le (by positivity : (0 : ℝ) ≤
    (Fintype.card V : ℝ)^3)]

end RecursiveConclusion

/-! ### The sharp example for the linear bound -/
namespace Cyclic
variable {V : Type*} [Fintype V] [DecidableEq V] {b t : ℕ}
local notation "X" => Fin (sParam t)

private theorem sum_row (H : RGraph 3 V) (x y : V) :
    ∑ z, I3 H x y z = (codegree H {x,y} : ℝ) := by
  by_cases he : y = x
  · have h : codegree H {x,y} = 0 := by
      by_contra! hp
      have hc := card_of_codegree_pos (Nat.pos_of_ne_zero hp)
      simp [he] at hc
    rw [h]; simp [I3, I3Prop, he]
  unfold I3 codegree
  rw [sum_boole]
  congr 2
  ext z
  simp only [mem_filter, I3Prop, mem_insert, mem_singleton, not_or, mem_univ, true_and,
    insert_comm z x, pair_comm z y, ne_eq, Ne.symm he, not_false_eq_true]
  grind

private theorem plane_row (P : ProjectivePlane (t-1)) (x y : X) :
    ∑ z, I3 (planeHypergraph P) x y z =
      if x = y then 0 else ((t - 1 : ℕ) : ℝ)^2 := by
  by_cases h : x = y
  · simp [I3, I3Prop, h]
  rw [sum_row, planeHypergraph_codegrees P _ (card_pair h), Nat.cast_pow, ite_eq_right h]

/-- Pair counts determine the number of edges even if class labels are changed. -/
private theorem count [Nonempty V] (f : V → X) (hf : ∀ i, classSize f i = b)
    (H : RGraph 3 V) (d : ℝ)
    (hr : ∀ x y, ∑ z, I3 H x y z = if f x = f y then 0 else d) :
    6 * (H.edges.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - b) * d := by
  have hs (x : V) : (∑ y, ∑ z, I3 H x y z) = ((Fintype.card V : ℝ) - b) * d := by
    have h (y : V) : (∑ z, I3 H x y z) = d - (if f y = f x then 1 else 0) * d := by
      rw [hr]; by_cases he : f x = f y <;> simp [he, Ne.symm]
    simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sum_boole]
    rw [← classSize, hf, sub_mul]
  have hd := (dbar_eq_ordered_density H).symm.trans (dbar_eq_sum H)
  have h := (div_left_inj₀ (by positivity : (Fintype.card V : ℝ)^3 ≠ 0)).mp hd
  simp only [hs, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h, mul_assoc]

private theorem target_count [Nonempty V] (hn : Fintype.card V = sParam t * b)
    {H : RGraph 3 V} (h : IsEquitablePlaneBlowup (t-1) H) :
    6 * (H.edges.card : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - b) * (b * ((t-1 : ℕ) : ℝ)^2) := by
  obtain ⟨P, f₀, he, rfl⟩ := h
  let f : V → X := f₀
  have hf : ∀ i, classSize f i = b := Equitable.balanced (f := f) he (by rw [Fintype.card_fin]; exact hn)
  refine count (t := t) f hf (pullGraph (planeHypergraph (t := t) P) f) _ fun x y => ?_
  simp_rw [I3_pullGraph]
  change (∑ z, I3 (planeHypergraph (t := t) P) (f x) (f y) (f z)) = _
  rw [sum_classSize_weight f (I3 (planeHypergraph (t := t) P) (f x) (f y))]
  simp only [hf, ← mul_sum]
  rw [plane_row (t := t)]
  split <;> simp

variable (P : ProjectivePlane (t-1)) (e : V ≃ Fin (sParam t) × ZMod b)

def deletion : RGraph 3 V where
  edges := (pullGraph (planeHypergraph P) (fun x => (e x).1)).edges.filter fun E =>
    (∑ v ∈ E, (e v).2) ≠ 0
  uniform _ h := (mem_pullGraph.mp (mem_filter.mp h).1).1

theorem deletion_free : IsDaisyFree 3 t (deletion P e) := by
  have ht := P.two_le
  have hf := pullGraph_daisyFree (show 2 ≤ t by omega) (planeHypergraph_isDaisyFree P)
    (fun x => (e x).1)
  rintro S hS ⟨K, hk, hK⟩
  apply hf S hS
  refine ⟨K, hk, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hne, ha, hb, he⟩ := hK x hx y hy hxy
  exact ⟨hne, ha, hb, (mem_filter.mp he).1⟩

private theorem indicator (x y z : V) :
    I3 (deletion P e) x y z =
      I3 (planeHypergraph P) (e x).1 (e y).1 (e z).1 *
        (1 - if (e z).2 = -((e x).2 + (e y).2) then 1 else 0) := by
  rw [← I3_pullGraph (planeHypergraph P) (fun u => (e u).1)]
  let G := pullGraph (planeHypergraph P) (fun u => (e u).1)
  have he : I3Prop (deletion P e) x y z ↔ I3Prop G x y z ∧
      (e z).2 ≠ -((e x).2 + (e y).2) := by
    have hsum (h : I3Prop G x y z) :
        (∑ v ∈ ({x,y,z} : Finset V), (e v).2) ≠ 0 ↔
          (e z).2 ≠ -((e x).2 + (e y).2) := by
      rw [sum_insert (by simp [h.1,h.2.1]), sum_insert (by simp [h.2.2.1]),
        sum_singleton, ← add_assoc, add_comm, Ne, Ne, eq_neg_iff_add_eq_zero]
    constructor
    · rintro ⟨a,b,c,h⟩
      obtain ⟨hd,hz⟩ := mem_filter.mp h
      have hG : I3Prop G x y z := ⟨a,b,c,hd⟩
      exact ⟨hG, (hsum hG).mp hz⟩
    · rintro ⟨hG,hz⟩
      exact ⟨hG.1,hG.2.1,hG.2.2.1,mem_filter.mpr ⟨hG.2.2.2, (hsum hG).mpr hz⟩⟩
  change I3 (deletion P e) x y z = I3 G x y z * _
  by_cases h : I3Prop G x y z <;> by_cases hz : (e z).2 = -((e x).2 + (e y).2) <;>
    simp [I3, he, h, hz, -neg_add_rev]

variable [NeZero b]

private theorem deletion_row (x y : V) :
    ∑ z, I3 (deletion P e) x y z =
      if (e x).1 = (e y).1 then 0 else ((b : ℝ)-1) * ((t-1 : ℕ) : ℝ)^2 := by
  let g := I3 (planeHypergraph P) (e x).1 (e y).1
  let a := -((e x).2 + (e y).2)
  rw [show (∑ z, I3 (deletion P e) x y z) =
      ∑ z : X × ZMod b, g z.1 * (1 - if z.2 = a then 1 else 0) from
      Fintype.sum_equiv e _ _ (indicator P e x y)]
  simp only [Fintype.sum_prod_type, ← mul_sum, sum_sub_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, g, plane_row]
  split <;> ring

omit [DecidableEq V] in
private theorem sizes (i : X) : classSize (fun x => (e x).1) i = b := by
  have h : (∑ x, if (e x).1 = i then 1 else 0 : ℕ) =
      ∑ z : X × ZMod b, if z.1 = i then 1 else 0 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [sum_boole, Nat.cast_id] at h
  unfold classSize
  rw [h, Fintype.sum_prod_type]
  change (∑ x : X, ∑ _ : ZMod b, if x = i then 1 else 0 : ℕ) = b
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, ZMod.card,
    smul_eq_mul, mul_one]

end Cyclic

namespace Cyclic
variable {V : Type*} [Fintype V] [DecidableEq V] {b t : ℕ}
  (P : ProjectivePlane (t-1)) (e : V ≃ Fin (sParam t) × ZMod b) [NeZero b]

theorem codegree_deletion (hb : 2 ≤ b) (x y : V) :
    codegree (deletion P e) {x,y} =
      if (e x).1 = (e y).1 then 0 else (b-1)*(t-1)^2 := by
  have h := (sum_row (deletion P e) x y).symm.trans (deletion_row P e x y)
  apply Nat.cast_injective (R := ℝ)
  simpa only [apply_ite Nat.cast, Nat.cast_zero, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one] using h

theorem no_isolates (hb : 2 ≤ b) (x : V) : ∃ E ∈ (deletion P e).edges, x ∈ E := by
  have ht := P.two_le
  have hs : 1 < (univ : Finset (Fin (sParam t))).card := by
    rw [card_univ, Fintype.card_fin]; unfold sParam; omega
  obtain ⟨j, _, hj⟩ := exists_mem_ne hs (e x).1
  let y := e.symm (j, 0)
  have hy : (e x).1 ≠ (e y).1 := by simp [y, hj.symm]
  have hp : 0 < codegree (deletion P e) {x,y} := by
    rw [codegree_deletion P e hb, ite_eq_right hy]
    exact Nat.mul_pos (by omega) (by positivity)
  obtain ⟨v, _, h⟩ := codegree_pos_iff.mp hp
  exact ⟨_, h, by simp⟩

variable [Nonempty V]

theorem minimum (hb : 2 ≤ b) : minPosCodegree (deletion P e) = (b-1)*(t-1)^2 := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨E, he, _⟩ := no_isolates P e hb x
  have hne : (deletion P e).edges.Nonempty := ⟨E, he⟩
  have hm := Nat.sInf_mem (positiveCodegrees_nonempty (by decide) hne)
  obtain ⟨F, hF, hp, h⟩ := hm
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp hF
  rw [codegree_deletion P e hb] at h hp
  split at h <;> rename_i h'
  · rw [ite_eq_left h'] at hp
    omega
  · exact h

/-- Edge count alone forces the full deletion cost for every equitable target. -/
theorem minimum_edits (hn : Fintype.card V = sParam t * b) :
    6 * (minBlowupEditDist (t-1) (deletion P e) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - b) * ((t-1 : ℕ) : ℝ)^2 := by
  let H := deletion P e
  let f := fun x => (e x).1
  let G := pullGraph (planeHypergraph P) f
  have hef : Equitable f := by
    intro i j
    unfold f
    rw [sizes e, sizes e]
    omega
  have hG : IsEquitablePlaneBlowup (t-1) G := ⟨P, f, hef, rfl⟩
  have sub : H.edges ⊆ G.edges := filter_subset _ _
  have hH := count (t := t) f (sizes e) H _ (deletion_row P e)
  have card (K : RGraph 3 V) (hK : IsEquitablePlaneBlowup (t-1) K) :
      6 * (K.edges.card : ℝ) - 6 * (H.edges.card : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - b) * ((t-1 : ℕ) : ℝ)^2 := by
    rw [target_count hn hK, hH]; ring
  apply le_antisymm
  · refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minBlowupEditDist_le H hG))
      (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
    rw [← card G hG, editDist, sdiff_eq_empty_iff_subset.mpr sub, card_empty, zero_add,
      card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    exact le_of_eq (mul_sub ..)
  · obtain ⟨K, hK, he⟩ := minBlowupEditDist_attained P H
    change _ ≤ 6 * (minBlowupEditDist (t-1) H : ℝ)
    have h : K.edges.card ≤ editDist H K + H.edges.card := by
      have hi := card_le_card (inter_subset_right : K.edges ∩ H.edges ⊆ H.edges)
      have hk := card_sdiff_add_card_inter K.edges H.edges
      unfold editDist; omega
    rw [he, ← card K hK]
    have h' : (K.edges.card : ℝ) ≤ editDist H K + (H.edges.card : ℝ) := by exact_mod_cast h
    linarith

end Cyclic

/-- Sharpness in Corollary 3, realized by deleting all zero-sum triples of
cyclic labels, with no isolated vertices. -/
theorem corollary_3_sharpness {t : ℕ} (ht : 3 ≤ t) (hp : Nonempty (ProjectivePlane (t-1)))
    (b : ℕ) (hb : 2 ≤ b) :
    let n := sParam t * b
    ∃ H : RGraph 3 (Fin n), H.edges.Nonempty ∧ IsDaisyFree 3 t H ∧
      (∀ x, ∃ E ∈ H.edges, x ∈ E) ∧
      let ε := cStar t - (minPosCodegree H : ℝ) / n
      ε = cStar t / b ∧ 0 < ε ∧
        (minBlowupEditDist (t-1) H : ℝ) =
          ((sParam t - 1 : ℕ) : ℝ) / (6 * (sParam t : ℝ)) * ε * (n : ℝ)^3 := by
  intro n
  obtain ⟨P⟩ := hp
  have hs : 0 < sParam t := by unfold sParam; positivity
  have hq : 0 < t-1 := by omega
  have hn : 0 < n := Nat.mul_pos hs (by omega)
  have : NeZero b := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let e : Fin n ≃ Fin (sParam t) × ZMod b :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card])
  have ha := Cyclic.no_isolates P e hb
  obtain ⟨E, he, _⟩ := ha ⟨0,hn⟩
  refine ⟨_, ⟨E, he⟩, Cyclic.deletion_free P e, ha, ?_⟩
  intro ε
  have heq : ε = cStar t / b := by
    unfold ε n cStar
    rw [Cyclic.minimum P e hb, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b),
      Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
    field_simp
    ring
  refine ⟨heq, by rw [heq]; unfold cStar; positivity, ?_⟩
  have hm := Cyclic.minimum_edits P e (show Fintype.card (Fin n) = sParam t * b from
    Fintype.card_fin n)
  rw [Fintype.card_fin] at hm
  rw [heq, Nat.cast_sub hs, Nat.cast_one]
  apply mul_left_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)
  rw [hm]
  unfold cStar n
  rw [Nat.cast_mul]
  field_simp

/-! ### Corollaries 2 and 3
-/

section EditStability
open Sampling
variable {t : ℕ}
universe u

/-- A linear estimate on any finite vertex type, with no rounding term.
The assignment loss absorbs the rounding needed for equitable classes. -/
theorem positive_linear_estimate (ht : 3 ≤ t) (hp : Nonempty (ProjectivePlane (t-1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      H.edges.Nonempty → IsDaisyFree 3 t H →
      (minBlowupEditDist (t-1) H : ℝ) ≤
        C * (cStar t - (minPosCodegree H : ℝ) / Fintype.card V) * (Fintype.card V : ℝ)^3 := by
  let K := 10^9 * (t : ℝ)
  let s := sParam t
  have hs : 0 < s := Nat.succ_pos _
  have hk : 0 < K := by unfold K; positivity
  have h₀ := threshold_pos hs
  have h₁ := editCoeff_pos hs
  let δ := min (1/100) (threshold s / K)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let C := max (editCoeff s * K) (1/δ)
  refine ⟨C,lt_of_lt_of_le (mul_pos h₁ hk) (le_max_left _ _),?_⟩
  intro V _ _ H hne hH
  have hv := lt_of_lt_of_le (minPosCodegree_pos (by decide) hne) (minPosCodegree_le_card H)
  have : Nonempty V := Fintype.card_pos_iff.mp hv
  let ε := cStar t - (minPosCodegree H : ℝ) / Fintype.card V
  have hε : 0 ≤ ε := sub_nonneg.mpr (luo_positive_codegree_upper ht hH hne)
  by_cases near : ε < δ
  · let R := residual (by omega : 2 ≤ t) hH (uncoveredLabels H)
    have hc : 11/20 ≤ (minPosCodegree H : ℝ) / Fintype.card V := by
      have b : ε < 1/100 := near.trans_le (min_le_left ..)
      unfold ε at b
      linarith only [b,cStar_lower ht]
    have e : extractionError R ≤ K * ε := positive_extraction_bound R ht hc
    have ex : extractionError R < threshold s :=
      e.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp (near.trans_le (min_le_right ..)))
    obtain ⟨P,f,he,_,_,ed⟩ := edit_estimate ht (uncovered_diag H) ex
    let G := pullGraph (planeHypergraph (t := t-1+1) P) f
    have hG : IsEquitablePlaneBlowup (t-1) G := ⟨P,f,he,rfl⟩
    have m : editCoeff s * extractionError R ≤ C * ε := by
      refine (mul_le_mul_of_nonneg_left e h₁.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) hε
    have b := (div_le_iff₀ (by positivity)).mp ((ed (uncovered_missing H)).trans m)
    refine (Nat.cast_le.mpr (minBlowupEditDist_le H hG)).trans ?_
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 6)).trans b
  · have : Nonempty (Fin (sParam t)) := ⟨⟨0,hs⟩⟩
    obtain ⟨f,he,_⟩ := equitable_rounding (fun _ : V => (⟨0,hs⟩ : Fin (sParam t)))
    obtain ⟨P⟩ := hp
    let G := pullGraph (planeHypergraph (t := t-1+1) P) f
    have hG : IsEquitablePlaneBlowup (t-1) G := ⟨P,f,he,rfl⟩
    have b : 1 ≤ C * ε := by
      calc
        (1:ℝ) = 1/δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ C * ε := mul_le_mul (le_max_right ..) (le_of_not_gt near) hδ.le
          ((by positivity : (0:ℝ) ≤ 1/δ).trans (le_max_right ..))
    exact (Nat.cast_le.mpr (minBlowupEditDist_le H hG)).trans ((editDist_le_cube H G).trans
      (le_mul_of_one_le_left (by positivity) b))

theorem corollary_2_positive_codegree_stability (ht : 3 ≤ t)
    (hp : Nonempty (ProjectivePlane (t-1))) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → H.edges.Nonempty → IsDaisyFree 3 t H →
      cStar t - δ ≤ (minPosCodegree H : ℝ) / Fintype.card V →
      (minBlowupEditDist (t-1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3 := by
  obtain ⟨C,hC,bound⟩ := positive_linear_estimate.{u} ht hp
  refine ⟨η/C, by positivity, sParam t, ?_⟩
  intro V _ _ H _ he hH hc
  refine (bound H he hH).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (by linarith)

theorem corollary_2_ordinary_density_stability (ht : 32 ≤ t)
    (hp : Nonempty (ProjectivePlane (t-1))) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → IsDaisyFree 3 t H →
      rhoStar t - δ ≤ (H.edges.card : ℝ) / (Fintype.card V).choose 3 →
      (minRecursiveEditDist (t-1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3 :=
  corollary_2_ordinary_density_stability_of_cross ht hp
    (ordinary_cross_of_extraction ht (fun R => cross_of_extraction (by omega) R)) η hη

theorem corollary_2_edit_stability (ht : 3 ≤ t)
    (hp : Nonempty (ProjectivePlane (t-1))) (η : ℝ) (hη : 0 < η) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → H.edges.Nonempty → IsDaisyFree 3 t H →
      cStar t - δ ≤ (minPosCodegree H : ℝ) / Fintype.card V →
      (minBlowupEditDist (t-1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3) ∧
    (32 ≤ t → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (H : RGraph 3 V), N ≤ Fintype.card V → IsDaisyFree 3 t H →
      rhoStar t - δ ≤ (H.edges.card : ℝ) / (Fintype.card V).choose 3 →
      (minRecursiveEditDist (t-1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3) :=
  ⟨corollary_2_positive_codegree_stability ht hp η hη,
    fun h => corollary_2_ordinary_density_stability h hp η hη⟩

theorem corollary_3_linear_stability (ht : 3 ≤ t) (hp : Nonempty (ProjectivePlane (t-1))) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), sParam t ≤ n → ∀ H : RGraph 3 (Fin n),
      H.edges.Nonempty → IsDaisyFree 3 t H →
      (minBlowupEditDist (t-1) H : ℝ) ≤ C * (cStar t - (minPosCodegree H : ℝ) / n) * (n : ℝ)^3) ∧
    (∀ b : ℕ, 2 ≤ b →
      let n := sParam t * b
      ∃ H : RGraph 3 (Fin n), H.edges.Nonempty ∧ IsDaisyFree 3 t H ∧
        (∀ x, ∃ E ∈ H.edges, x ∈ E) ∧
        let ε := cStar t - (minPosCodegree H : ℝ) / n
        ε = cStar t / b ∧ 0 < ε ∧
          (minBlowupEditDist (t-1) H : ℝ) =
            ((sParam t - 1 : ℕ) : ℝ) / (6 * (sParam t : ℝ)) * ε * (n : ℝ)^3) := by
  obtain ⟨C,hC,bound⟩ := positive_linear_estimate.{0} ht hp
  refine ⟨⟨C,hC,?_⟩,corollary_3_sharpness ht hp⟩
  intro n _ H he hH
  simpa only [Fintype.card_fin] using bound H he hH

end EditStability

end Daisies
end
end
