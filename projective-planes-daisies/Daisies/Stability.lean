module

public import Daisies.Defs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Residual links and the Goldwasser bound

All averages are with replacement. In particular, restriction to a part or
a neighborhood never changes the denominator of an average.
-/

@[expose] public section
noncomputable section
namespace Daisies
open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1200000

section Averages
variable {V : Type*} [Fintype V]

def av (f : V → ℝ) : ℝ := (∑ x, f x) / Fintype.card V

theorem av_le {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem av_eq {f g : V → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

theorem av_nn {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem av_add (f g : V → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av, sum_add_distrib, add_div]
theorem av_sub (f g : V → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]
theorem av_left (c : ℝ) (f : V → ℝ) : av (fun i => c * f i) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]
theorem av_right (f : V → ℝ) (c : ℝ) : av (fun i => f i * c) = av f * c := by
  simp [av, sum_mul, div_mul_eq_mul_div]
theorem av_div (f : V → ℝ) (c : ℝ) : av (fun i => f i / c) = av f / c := by
  simp only [div_eq_mul_inv, av_right]

theorem av_comm (f : V → V → ℝ) :
    av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem av_sum {ι : Type*} [Fintype ι] (f : V → ι → ℝ) :
    av (fun i => ∑ j, f i j) = ∑ j, av fun i => f i j := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem av_sq (f : V → ℝ) : av f ^ 2 ≤ av (fun i => f i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))
  simp at h
  unfold av
  rw [div_pow]
  by_cases hn : (Fintype.card V : ℝ) = 0
  · simp [hn]
  rw [sq (Fintype.card V : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _)
    (Ne.symm hn))).mpr h) (by positivity)

theorem av_const [Nonempty V] (c : ℝ) : av (fun _ : V => c) = c := by
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  field_simp

def ind (p : Prop) : ℝ := if p then 1 else 0
@[simp] theorem ind_yes {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
@[simp] theorem ind_no {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_yes hp, ind_yes (h hp)]
  · rw [ind_no hp]; exact ind_nn _
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> simp [h]
theorem ind_sq (p : Prop) : ind p ^ 2 = ind p := by unfold ind; split <;> norm_num
theorem ind_av (p : V → Prop) [DecidablePred p] :
    av (fun i => ind (p i)) = uMass (univ.filter p) := by
  have eq (i : V) : ind (p i) = if p i then 1 else 0 := by by_cases h : p i <;> simp [h]
  simp only [av, eq, sum_boole, uMass]

theorem av2 (f : V → V → ℝ) :
    av (fun i => av (f i)) = (∑ i, ∑ j, f i j) / (Fintype.card V : ℝ)^2 := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  ring
end Averages

local notation3 "ℰ " (...) ", " r:(scoped f => av f) => r

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {G : RGraph 3 V}

/-- Symmetric exceptional-pair labels. The diagonal is a consequence of
the normal-pair threshold, proved in `Threshold.diag`. -/
structure ExceptionalLabels (V : Type*) [Fintype V] [DecidableEq V] where
  A : V → V → Bool
  symm : ∀ x y, A x y = A y x

variable {A : ExceptionalLabels V}

def N_xy (A : ExceptionalLabels V) (x y : V) := ¬ A.A x y = true
def H_x (A : ExceptionalLabels V) (x : V) := univ.filter fun y => A.A x y = true
def U_x (A : ExceptionalLabels V) (x : V) := univ.filter (N_xy A x)
def h_x (A : ExceptionalLabels V) (x : V) := ℰ y, ind (A.A x y)
def u_x (A : ExceptionalLabels V) (x : V) := ℰ y, ind (N_xy A x y)
def L_err (A : ExceptionalLabels V) :=
  ℰ y, ℰ z, ℰ w, ind (A.A y z ∧ A.A y w ∧ N_xy A z w)

theorem N_symm (A : ExceptionalLabels V) (x y : V) : N_xy A x y = N_xy A y x := by
  rw [N_xy, N_xy, A.symm]
@[simp] theorem mem_U (A : ExceptionalLabels V) (x y : V) :
    y ∈ U_x A x ↔ N_xy A x y := by simp [U_x]
theorem h_mass (A : ExceptionalLabels V) (x : V) : h_x A x = uMass (H_x A x) :=
  ind_av _
theorem u_mass (A : ExceptionalLabels V) (x : V) : u_x A x = uMass (U_x A x) :=
  ind_av _
theorem u_eq [Nonempty V] (A : ExceptionalLabels V) (x : V) : u_x A x = 1 - h_x A x := by
  have h (y : V) : ind (N_xy A x y) = 1 - ind (A.A x y) := by
    by_cases ha : A.A x y <;> simp [N_xy, ha]
  simp only [u_x, h_x, h, av_sub, av_const]
theorem h_nn (A : ExceptionalLabels V) (x : V) : 0 ≤ h_x A x := av_nn fun _ => ind_nn _
theorem u_nn (A : ExceptionalLabels V) (x : V) : 0 ≤ u_x A x := av_nn fun _ => ind_nn _
theorem u_le [Nonempty V] (A : ExceptionalLabels V) (x : V) : u_x A x ≤ 1 := by
  rw [u_eq]; exact sub_le_self _ (h_nn A x)

structure Threshold (G : RGraph 3 V) (A : ExceptionalLabels V) : Prop where
  lo : ∀ x y, A.A x y → 0.1394 ≤ qxy G x y
  hi : ∀ x y, N_xy A x y → qxy G x y ≤ 0.13941

theorem Threshold.diag [Nonempty V] (h : Threshold G A) (x : V) : A.A x x = true := by
  by_contra hn
  have he : qxy G x x = 1 := by
    change (ℰ z, M3 G x x z) = 1
    simp [M3, I3, I3Prop, av_const]
  linarith [h.hi x x hn]

theorem irot (G : RGraph 3 V) (x y z : V) : I3 G x y z = I3 G y z x := by
  rw [I3_symm, I3_swap23 G y]
theorem i_ind (G : RGraph 3 V) (x y z : V) : I3 G x y z = ind (I3Prop G x y z) := by
  by_cases h : I3Prop G x y z <;> simp [I3, h]
theorem i_iff (G : RGraph 3 V) (x y z : V) : I3 G x y z = 1 ↔ I3Prop G x y z := by
  simp [I3]
theorem m_iff (G : RGraph 3 V) (x y z : V) : M3 G x y z = 1 ↔ ¬I3Prop G x y z := by
  by_cases h : I3Prop G x y z <;> simp [M3, I3, h]
theorem i_swap (G : RGraph 3 V) (x y z : V) : I3Prop G x y z = I3Prop G x z y := by
  rw [← i_iff, ← i_iff G x z, I3_swap23]
theorem i_link (G : RGraph 3 V) (x y z : V) : I3Prop G x y z ↔ linkGraph G {x} y z := by
  rw [← i_iff, irot, i_iff]
  simp only [I3Prop, linkGraph, mem_singleton, ne_eq]
theorem i_free (h : IsDaisyFree 3 t G) (x : V) : IsCliqueFree (t+1) (I3Prop G x) := by
  rintro ⟨K,hk,hK⟩
  exact h {x} (by simp) ⟨K,hk,fun y hy z hz hn => (i_link ..).mp (hK y hy z hz hn)⟩

/-- An arbitrary choice of supported greedy partitions in the residual links.
The ordering is recorded so that the pointwise charging inequality can be reused. -/
structure ResPartition (G : RGraph 3 V) (A : ExceptionalLabels V) (t : ℕ) where
  ht : 2 ≤ t
  free : IsDaisyFree 3 t G
  part_x : V → V → Option (Fin t)
  supp : ∀ x, PartSupported (U_x A x) (part_x x)
  charge : ∀ x, GreedyCharges (I3Prop G x) (U_x A x) (part_x x)

def residual (ht : 2 ≤ t) (h : IsDaisyFree 3 t G) (A : ExceptionalLabels V) :
    ResPartition G A t := by
  have ex (x : V) := greedy_partition (G := I3Prop G x) (U := U_x A x)
    (show 1 ≤ t by omega) (fun y z e => by rw [i_swap]; exact e)
    (fun _ e => e.2.2.1 rfl) (by
      rintro ⟨K,hk,hK⟩
      exact i_free h x ⟨K,hk,fun y hy z hz hn => (hK y hy z hz hn).2.2⟩)
  exact ⟨ht,h,fun x => (ex x).choose,fun x => (ex x).choose_spec.1,
    fun x => (ex x).choose_spec.2.1⟩

variable (R : ResPartition G A t)

namespace ResPartition

def C_x (x y z : V) := samePart (R.part_x x) y z
def s_xy (x y : V) := ℰ z, ind (R.C_x x y z)
def B (x y z : V) := R.C_x x y z ∧ I3Prop G x y z
def M (x y z : V) := N_xy A x y ∧ N_xy A x z ∧ ¬R.C_x x y z ∧ ¬I3Prop G x y z
def cross (x y z : V) := N_xy A x y ∧ N_xy A x z ∧ ¬R.C_x x y z
def b_x (x : V) := ℰ y, ℰ z, ind (R.B x y z)
def m_x (x : V) := ℰ y, ℰ z, ind (R.M x y z)
def v_x (x : V) := vMass (U_x A x) (R.part_x x)
def p_x (_R : ResPartition G A t) (x : V) := pMass t (I3Prop G x) (U_x A x)
def b := av R.b_x
def m := av R.m_x
def v := av R.v_x
def alpha_x (_R : ResPartition G A t) (x : V) :=
  ℰ y, ℰ z, ind (A.A y z ∧ N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z)
def alpha := av R.alpha_x
def BN (x y z : V) := R.B x y z ∧ N_xy A y z
def BA (x y z : V) := R.B x y z ∧ A.A y z
def bN_x (x : V) := ℰ y, ℰ z, ind (R.BN x y z)
def bA_x (x : V) := ℰ y, ℰ z, ind (R.BA x y z)
def bN := av R.bN_x
def bA := av R.bA_x

theorem supp_iff (x y : V) : (∃ i, R.part_x x y = some i) ↔ N_xy A x y :=
  (R.supp x y).trans (mem_U ..)
theorem same (x y z : V) : R.C_x x y z ↔ N_xy A x y ∧ R.part_x x z = R.part_x x y := by
  rw [← R.supp_iff]
  constructor
  · rintro ⟨i,h,k⟩
    exact ⟨⟨i,h⟩, k.trans h.symm⟩
  · rintro ⟨⟨i,h⟩,k⟩
    exact ⟨i,h,k.trans h⟩
theorem csymm (x y z : V) : R.C_x x y z = R.C_x x z y := by
  simp only [C_x, samePart, and_comm]
theorem cn {x y z : V} (h : R.C_x x y z) : N_xy A x y := ((R.same ..).mp h).1
theorem ct {x y z w : V} (h : R.C_x x y z) (k : R.C_x x y w) : R.C_x x z w :=
  (R.same ..).mpr ⟨R.cn (R.csymm .. ▸ h), ((R.same ..).mp k).2.trans ((R.same ..).mp h).2.symm⟩
theorem ceq {x y z : V} (h : R.C_x x y z) (w : V) : R.C_x x y w = R.C_x x z w := by
  apply propext
  exact ⟨R.ct h, R.ct (by rwa [R.csymm])⟩

end ResPartition

def D_err := ℰ x, ℰ y, ℰ z, ind (A.A y z ∧ R.cross x y z)
def p_err := av R.p_x

abbrev ResPartition.p := p_err R

section Masses

theorem av_filter (s : Finset V) (f : V → ℝ) :
    (ℰ x, ind (x ∈ s) * f x) = (∑ x ∈ s, f x) / Fintype.card V := by
  have eq (x : V) : ind (x ∈ s) * f x = if x ∈ s then f x else 0 := by
    by_cases h : x ∈ s <;> simp [h]
  simp only [av, eq, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem pairMass (s : Finset V) (P : V → V → Prop) :
    (ℰ x, ℰ y, ind (x ∈ s ∧ y ∈ s ∧ P x y)) =
      ((∑ x ∈ s, (s.filter (P x)).card : ℕ) : ℝ) / (Fintype.card V : ℝ)^2 := by
  have h (x : V) : (ℰ y, ind (y ∈ s ∧ P x y)) = uMass (s.filter (P x)) := by
    rw [ind_av]
    congr 1
    ext
    simp
  simp only [show ∀ x y, ind (x ∈ s ∧ y ∈ s ∧ P x y) = ind (x ∈ s) * ind (y ∈ s ∧ P x y) from fun _ _ => ind_and .., av_left, h]
  rw [av_filter]
  simp only [uMass, Nat.cast_sum, div_eq_mul_inv, ← sum_mul]
  ring

namespace ResPartition
theorem b_eq (x : V) : R.b_x x = bMass (I3Prop G x) (U_x A x) (R.part_x x) := by
  unfold b_x bMass
  convert (pairMass (U_x A x) (fun y z => R.part_x x z = R.part_x x y ∧ I3Prop G x y z)) using 1
  case e'_3 => congr 4; funext y; congr 2
  refine av_eq fun y => av_eq fun z => congrArg ind (propext ?_)
  rw [B, mem_U, mem_U]
  exact ⟨fun h => ⟨R.cn h.1,R.cn (by rw [R.csymm]; exact h.1), ((R.same ..).mp h.1).2,h.2⟩,
    fun h => ⟨(R.same ..).mpr ⟨h.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem m_pair (x y z : V) : R.M x y z ↔ y ∈ U_x A x ∧ z ∈ U_x A x ∧
    R.part_x x z ≠ R.part_x x y ∧ ¬I3Prop G x y z := by
  by_cases h : N_xy A x y <;> simp [M, R.same, h]
theorem m_eq (x : V) : R.m_x x = mMass (I3Prop G x) (U_x A x) (R.part_x x) := by
  unfold m_x mMass
  convert (pairMass (U_x A x) (fun y z => R.part_x x z ≠ R.part_x x y ∧ ¬I3Prop G x y z)) using 1
  · simp only [R.m_pair]
  · congr 4; funext y; congr 2

theorem p_eq (x : V) : R.p_x x = (1 - aParam t) * u_x A x ^ 2 -
    (ℰ y, ℰ z, ind (N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z)) := by
  unfold p_x pMass edgeMass
  rw [← pairMass _ (I3Prop G x), u_mass]
  simp only [mem_U]

theorem ident (x : V) : R.m_x x + R.v_x x = R.p_x x + R.b_x x := by
  rw [R.b_eq, R.m_eq]
  exact greedy_mass_identity (le_trans (by decide) R.ht) (R.supp x) _
theorem charge_le (x : V) : 2 * R.b_x x ≤ R.m_x x := by
  rw [R.b_eq, R.m_eq]
  exact greedy_missing_bound (fun y z h => by rw [i_swap]; exact h) (R.charge x)
theorem bx_nn (x : V) : 0 ≤ R.b_x x := av_nn fun _ => av_nn fun _ => ind_nn _
theorem mx_nn (x : V) : 0 ≤ R.m_x x := av_nn fun _ => av_nn fun _ => ind_nn _
theorem vx_nn (x : V) : 0 ≤ R.v_x x := by
  unfold v_x vMass
  exact sum_nonneg fun _ _ => sq_nonneg _
theorem bv (x : V) : R.b_x x + R.v_x x ≤ R.p_x x := by
  linarith only [R.ident x, R.charge_le x]
theorem mp (x : V) : R.m_x x ≤ 2 * (R.p_x x - R.v_x x) := by
  linarith only [R.ident x,R.bv x]
theorem px_nn (x : V) : 0 ≤ R.p_x x := (add_nonneg (R.bx_nn x) (R.vx_nn x)).trans (R.bv x)
theorem bp : R.b ≤ p_err R := av_le fun x => by linarith only [R.bv x,R.vx_nn x]
theorem p_nn : 0 ≤ p_err R := av_nn R.px_nn
theorem D_nn : 0 ≤ D_err R := av_nn fun _ => av_nn fun _ => av_nn fun _ => ind_nn _
theorem L_nn (A : ExceptionalLabels V) : 0 ≤ L_err A :=
  av_nn fun _ => av_nn fun _ => av_nn fun _ => ind_nn _
theorem split_b (x : V) : R.b_x x = R.bN_x x + R.bA_x x := by
  unfold b_x bN_x bA_x
  rw [← av_add]
  refine av_eq fun y => ?_
  rw [← av_add]
  refine av_eq fun z => ?_
  by_cases h : A.A y z <;> simp [BN,BA,N_xy,h]

theorem part_eq {x y : V} {i : Fin t} (hi : R.part_x x y = some i) :
    R.s_xy x y = partMass (R.part_x x) i := by
  have hu := (R.supp_iff x y).mp ⟨i,hi⟩
  simp only [s_xy, R.same, hu, true_and, hi, ind_av, partMass]

def e (x y : V) := R.s_xy x y - aParam t * u_x A x
theorem part_sum (x : V) (f : ℝ → ℝ) :
    (ℰ y, ind (N_xy A x y) * f (R.s_xy x y)) =
    ∑ i, partMass (R.part_x x) i * f (partMass (R.part_x x) i) := by
  have h (y : V) : ind (N_xy A x y) * f (R.s_xy x y) =
      ∑ i, ind (R.part_x x y = some i) * f (partMass (R.part_x x) i) := by
    by_cases hn : N_xy A x y
    · obtain ⟨i,hi⟩ := (R.supp_iff x y).mpr hn
      rw [sum_eq_single i]
      · rw [ind_yes hn, ind_yes hi, R.part_eq hi]
      · intro j _ hne
        rw [ind_no (by rw [hi]; exact fun e => hne (Option.some.inj e).symm), zero_mul]
      · simp
    · rw [ind_no hn, zero_mul]
      exact (sum_eq_zero fun j _ => by
        rw [ind_no (fun e => hn ((R.supp_iff x y).mp ⟨j,e⟩)), zero_mul]).symm
  simp only [h,av_sum,av_right,ind_av,partMass]

theorem e_mean (x : V) : (ℰ y, ind (N_xy A x y) * R.e x y) = R.v_x x := by
  have ht : 0 < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) R.ht)
  unfold e
  rw [R.part_sum x (fun s => s - aParam t * u_x A x), u_mass]
  simp only [v_x,vMass,sub_sq,mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,
    ← mul_sum,sum_partMass (R.supp x),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sq,aParam]
  field_simp
  ring

theorem cross_mass (x y : V) :
    (ℰ z, ind (R.cross x y z)) = ind (N_xy A x y) * (u_x A x - R.s_xy x y) := by
  unfold u_x s_xy
  rw [← av_sub, ← av_left]
  refine av_eq fun z => ?_
  by_cases h : R.C_x x y z
  · have hn := R.cn (R.csymm x y z ▸ h : R.C_x x z y)
    simp [cross,h,hn]
  · simp [cross,h,ind_and]

end ResPartition
end Masses

/-! ### Cutoff and part sizes -/

def Dense (G : RGraph 3 V) (t : ℕ) :=
  ∀ x, 1 - aParam t - dx G x ≤ 2 * aParam t ^ 2 + 1 / 10^7

theorem a_range (ht : 32 ≤ t) : 0 < aParam t ∧ aParam t ≤ 1/32 := by
  have h : (32 : ℝ) ≤ t := by exact_mod_cast ht
  unfold aParam
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h⟩

theorem k_min (ht : 32 ≤ t) : 993/1024 ≤ kParam t := by
  obtain ⟨a,b⟩ := a_range ht
  unfold kParam
  nlinarith
theorem star_range (ht : 32 ≤ t) : 0 ≤ hStar t ∧ hStar t ≤ 1/993 := by
  rw [hStar_eq_a2_div_k (by omega)]
  have hk := k_min ht
  have hp : 0 < kParam t := by linarith
  obtain ⟨a,b⟩ := a_range ht
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by nlinarith)⟩

theorem m_ind (G : RGraph 3 V) (x y z : V) : M3 G x y z = ind (¬I3Prop G x y z) := by
  by_cases h : I3Prop G x y z <;> simp [M3,I3,h]
theorem q_mean (G : RGraph 3 V) (x y : V) : (ℰ z, M3 G x y z) = qxy G x y := rfl
theorem q_rot (G : RGraph 3 V) (y z : V) : (ℰ x, M3 G x y z) = qxy G y z := by
  simp only [M3, irot G _ y z]
  rfl

include R in
theorem av_turan (x : V) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    aParam t * av f ^ 2 ≤ (ℰ y, ℰ z, f y * f z * M3 G x y z) := by
  have ht : 1 ≤ t := le_trans (by decide) R.ht
  have h := weighted_turan_missing (I3Prop G x) (fun y z e => by rw [i_swap]; exact e)
    (fun _ e => e.2.2.1 rfl) ht (i_free R.free x) f hf
  have eq (y z : V) : f y * f z * M3 G x y z =
      if ¬I3Prop G x y z then f y * f z else 0 := by
    by_cases e : I3Prop G x y z <;> simp [M3,I3,e]
  rw [av2]
  simp only [eq]
  refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right h (sq_nonneg (Fintype.card V : ℝ))) ?_)
  · unfold aParam av
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases h : I3Prop G x y z <;> simp [h]

variable [Nonempty V]

theorem complement_bound (ha : Threshold G A) (x : V) (w : V → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : ∀ y, w y ≤ ind (A.A x y)) :
    (ℰ y, ℰ z, (1-w y) * (1-w z) * M3 G x y z) ≤
      1 - dx G x - 2 * 0.1394 * av w + av w ^ 2 := by
  have l : 0.1394 * av w ≤ (ℰ y, ℰ z, w y * M3 G x y z) := by
    simp only [av_left,q_mean]
    rw [← av_left]
    refine av_le fun y => ?_
    by_cases h : A.A x y
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ha.lo x y h) (hw y)
    · have e := le_antisymm ((hs y).trans_eq (ind_no h)) (hw y)
      rw [e,mul_zero,zero_mul]
  have r : (ℰ y, ℰ z, w z * M3 G x y z) = (ℰ y, ℰ z, w y * M3 G x y z) := by
    rw [av_comm]
    simp only [M3,I3_swap23 G x]
  have b := av_le (fun y => av_le (fun z =>
    show (1-w y) * (1-w z) * M3 G x y z ≤ M3 G x y z -
        w y * M3 G x y z - w z * M3 G x y z + w y * w z by
      have i : 0 ≤ I3 G x y z := by rw [i_ind]; exact ind_nn _
      unfold M3
      linarith only [mul_nonneg (mul_nonneg (hw y) (hw z)) i]))
  simp only [av_add,av_sub,av_left,av_right] at b
  have d : (ℰ y, ℰ z, M3 G x y z) = 1 - dx G x := by
    simp only [M3,av_sub,av_const,av2,dx]
  simp only [av_left] at l r
  linarith only [d,b,l,r]

include R in
theorem hx_lt_H (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) (x : V) :
    h_x A x < 0.00945 := by
  by_contra! hn
  have hp : 0 < h_x A x := by linarith
  let w := fun y => (0.00945 / h_x A x) * ind (A.A x y)
  have hw (y) : 0 ≤ w y := mul_nonneg (by positivity) (ind_nn _)
  have hs (y) : w y ≤ ind (A.A x y) :=
    mul_le_of_le_one_left (ind_nn _) ((div_le_one hp).mpr hn)
  have hmean : av w = 0.00945 := by unfold w; rw [av_left]; exact div_mul_cancel₀ _ hp.ne'
  have h := (av_turan R x (fun y => 1-w y)
    (fun y => sub_nonneg.mpr ((hs y).trans (ind_one _)))).trans (complement_bound ha x w hw hs)
  rw [av_sub,av_const,hmean] at h
  obtain ⟨a,b⟩ := a_range ht
  nlinarith [hd x]

namespace ResPartition
theorem px_cut (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) (x : V) :
    R.p_x x ≤ 0.001953225 := by
  have h := complement_bound ha x (fun y => ind (A.A x y)) (fun _ => ind_nn _) (fun _ => le_rfl)
  have pt (y z : V) :
      (1-ind (A.A x y)) * (1-ind (A.A x z)) * M3 G x y z =
      ind (N_xy A x y) * ind (N_xy A x z) -
        ind (N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z) := by
    by_cases h1 : A.A x y <;> by_cases h2 : A.A x z <;>
      simp [N_xy,h1,h2,M3,i_ind]
  simp only [pt,av_sub,av_left,av_right] at h
  change u_x A x * u_x A x - _ ≤ 1 - dx G x - 2 * 0.1394 * h_x A x + h_x A x ^ 2 at h
  rw [R.p_eq]
  rw [u_eq] at h ⊢
  obtain ⟨a,b⟩ := a_range ht
  have c := hx_lt_H R ht hd ha x
  have d := h_nn A x
  nlinarith only [h,a,b,c,d,hd x,mul_nonneg a.le (sq_nonneg (h_x A x)),
    mul_le_mul_of_nonneg_right b d,mul_le_mul_of_nonneg_right c.le d,
    mul_le_mul b b a.le (by norm_num)]

omit [Nonempty V] in
theorem size_dev (x y : V) (hy : N_xy A x y) :
    R.s_xy x y ≤ aParam t * u_x A x + Real.sqrt (R.v_x x) := by
  obtain ⟨i,hi⟩ := (R.supp_iff x y).mpr hy
  rw [R.part_eq hi,u_mass,add_comm,← sub_le_iff_le_add]
  exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun j =>
    (partMass (R.part_x x) j - aParam t * uMass (U_x A x))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))

end ResPartition

theorem sxy_le_S (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A)
    (x y : V) (hy : N_xy A x y) : R.s_xy x y ≤ 0.0755 := by
  obtain ⟨a,b⟩ := a_range ht
  have e := R.px_cut ht hd ha x
  nlinarith only [e,R.bv x,R.bx_nn x,R.size_dev x y hy,
    Real.sq_sqrt (R.vx_nn x),mul_le_of_le_one_right a.le (u_le A x), b,
    sq_nonneg (Real.sqrt (R.v_x x) - 0.04425)]

/-! ### The common count -/

omit [Nonempty V] [DecidableEq V] in
theorem av_cs (f g : V → ℝ) : (ℰ x, f x * g x)^2 ≤ (ℰ x, f x^2) * (ℰ x, g x^2) := by
  simp only [av,div_pow,← mul_div_mul_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

omit [Nonempty V] [DecidableEq V] in
theorem av_cs2 (f g : V → V → ℝ) :
    (ℰ x, ℰ y, f x y * g x y)^2 ≤ (ℰ x, ℰ y, f x y^2) * (ℰ x, ℰ y, g x y^2) := by
  have e (k : V → V → ℝ) : (ℰ x, ℰ y, k x y) = av (fun p : V × V => k p.1 p.2) := by
    rw [av2,av,Fintype.sum_prod_type,Fintype.card_prod]
    simp [sq]
  rw [e,e,e]
  exact av_cs _ _

namespace ResPartition
def eligible (x w y : V) := R.cross x y w ∧ N_xy A y w ∧ I3Prop G x y w
def E_event (x y z w : V) :=
  R.eligible x w y ∧ R.eligible x w z ∧ R.C_x x y z ∧ ¬I3Prop G w y z
def R_xw (f : V → ℝ) (x w : V) := ℰ y, ind (R.eligible x w y) * f y
def P_w (f : V → ℝ) (x w : V) := ℰ y, ℰ z, ind (R.E_event x y z w) * (f y * f z)
def P_x (f : V → ℝ) (x : V) := ℰ w, R.P_w f x w
def P (f : V → ℝ) := av (R.P_x f)
def En (x y z w : V) := R.E_event x y z w ∧ N_xy A y z
def Ea (x y z w : V) := R.E_event x y z w ∧ A.A y z
def P_normal (f : V → ℝ) := ℰ x, ℰ y, ℰ z, ℰ w, ind (R.En x y z w) * (f y * f z)
def P_exceptional (f : V → ℝ) := ℰ x, ℰ y, ℰ z, ℰ w, ind (R.Ea x y z w) * (f y * f z)
def P0_normal := ℰ x, ℰ y, ℰ z, ℰ w, ind (R.En x y z w)

omit [Nonempty V] in
theorem event_iff (x y z w : V) : R.E_event x y z w ↔
    EStar G R.part_x x y z w ∧ N_xy A x y ∧ N_xy A x z ∧
      N_xy A x w ∧ N_xy A y w ∧ N_xy A z w := by
  simp only [E_event,eligible,cross,EStar,C_x,i_iff,m_iff]
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,d,e⟩,⟨⟨f,_,_⟩,g,h⟩,k,l⟩
    exact ⟨⟨k,c,e,h,l⟩,a,f,b,d,g⟩
  · rintro ⟨⟨k,c,e,h,l⟩,a,f,b,d,g⟩
    exact ⟨⟨⟨a,b,c⟩,d,e⟩,⟨⟨f,b,by change ¬R.C_x x z w; rw [← R.ceq k w]; exact c⟩,g,h⟩,k,l⟩

omit [Nonempty V] in
theorem P_split (f : V → ℝ) : R.P f = R.P_normal f + R.P_exceptional f := by
  have eq (x y z w : V) : ind (R.E_event x y z w) = ind (R.En x y z w) + ind (R.Ea x y z w) := by
    by_cases h : A.A y z <;> simp [En,Ea,N_xy,h]
  unfold P P_x P_w P_normal P_exceptional
  rw [← av_add]
  refine av_eq fun x => ?_
  rw [av_comm]
  simp_rw [av_comm (fun w z => ind (R.E_event x _ z w) * (_ * f z))]
  simp only [eq,add_mul,av_add]

omit [Nonempty V] in
theorem part_slice (x : V) (F : V → V → ℝ) :
    (ℰ y, ℰ z, ind (R.C_x x y z) * F y z) =
    ∑ i, ℰ y, ℰ z, ind (R.part_x x y = some i) * ind (R.part_x x z = some i) * F y z := by
  simp only [← av_sum]
  refine av_eq fun y => av_eq fun z => ?_
  by_cases h : R.C_x x y z
  · obtain ⟨i,hi,hj⟩ := h
    rw [sum_eq_single i]
    · simp [hi,hj,show R.C_x x y z from ⟨i,hi,hj⟩]
    · intro j _ ne
      rw [ind_no (by rw [hi]; exact fun e => ne (Option.some.inj e).symm),zero_mul,zero_mul]
    · simp
  · rw [ind_no h,zero_mul]
    symm
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : R.part_x x y = some i
    · rw [ind_no (show ¬R.part_x x z = some i from fun e => h ⟨i,hi,e⟩),mul_zero,zero_mul]
    · rw [ind_no hi,zero_mul,zero_mul]

omit [Nonempty V] in
theorem Pw_lower (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (x w : V) :
    R.R_xw f x w ^ 2 / ((t-1 : ℕ) : ℝ)^2 ≤ R.P_w f x w := by
  by_cases hw : N_xy A x w
  case neg =>
    simp [R_xw,P_w,E_event,eligible,cross,hw,av]
  obtain ⟨j,hj⟩ := (R.supp_iff x w).mpr hw
  let S (i : Fin t) := univ.filter fun y => R.part_x x y = some i ∧ R.eligible x w y
  have hs (i) (y) : y ∈ S i ↔ R.part_x x y = some i ∧ R.eligible x w y := by simp [S]
  have h := neighborhood_count R.ht R.free x w (R.part_x x) hj f hf S (by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨hi,e⟩ := (hs _ _).mp hy
    exact e.1.2.2 ⟨j,hi,hj⟩) (by
      intro i y hy
      obtain ⟨hi,e⟩ := (hs _ _).mp hy
      exact ⟨hi,(i_iff ..).mpr e.2.2⟩)
  have he (y : V) : ind (R.eligible x w y) * f y = ∑ i, ind (y ∈ S i) * f y := by
    by_cases hy : R.eligible x w y
    · obtain ⟨i,hi⟩ := (R.supp_iff x y).mpr hy.1.1
      rw [sum_eq_single i]
      · simp [hs,hi,hy]
      · intro k _ hk
        simp [hs,hi,Ne.symm hk]
      · simp
    · simp [hs,hy]
  have eq : R.P_w f x w = ∑ i, ℰ y, ℰ z, ind (y ∈ S i) * (ind (z ∈ S i) *
      (f y * f z * M3 G w y z)) := by
    have e (y z : V) : ind (R.E_event x y z w) * (f y * f z) =
        ind (R.C_x x y z) * (ind (R.eligible x w y) * ind (R.eligible x w z) *
          (f y * f z * M3 G w y z)) := by
      simp only [E_event,m_ind,ind_and]
      ring
    simp only [P_w,e,R.part_slice,hs,ind_and (R.part_x x _ = _) (R.eligible ..)]
    refine sum_congr rfl fun i _ => av_eq fun y => av_eq fun z => ?_
    ring
  rw [eq]
  simp only [R_xw,he,av_sum,av_filter,av_left]
  simp only [div_eq_mul_inv,← sum_mul]
  have b := div_le_div_of_nonneg_right (h.2.trans h.1) (sq_nonneg (Fintype.card V : ℝ))
  simp only [div_eq_mul_inv] at b
  convert b using 1 <;> ring

end ResPartition

omit [Nonempty V] in
theorem eq_P_lower (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (x : V) (hu : 0 < u_x A x) :
    (ℰ w, R.R_xw f x w)^2 / (u_x A x * ((t-1 : ℕ) : ℝ)^2) ≤
      (ℰ w, R.R_xw f x w ^ 2) / ((t-1 : ℕ) : ℝ)^2 ∧
    (ℰ w, R.R_xw f x w ^ 2) / ((t-1 : ℕ) : ℝ)^2 ≤ R.P_x f x := by
  have he (w : V) : ind (N_xy A x w) * R.R_xw f x w = R.R_xw f x w := by
    by_cases h : N_xy A x w
    · simp [h]
    · simp [ResPartition.R_xw,ResPartition.eligible,ResPartition.cross,h,av]
  have h := av_cs (fun w => ind (N_xy A x w)) (R.R_xw f x)
  simp only [he,ind_sq] at h
  rw [← div_div,← av_div]
  constructor
  · rw [av_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_iff₀ hu,mul_comm]
    exact h
  · exact av_le (R.Pw_lower f hf x)

/-! ### Table 1. The last two rows use opposite orientations in the same part. -/
namespace ResPartition
def row1 (x y z w : V) := R.En x y z w ∧ ¬R.C_x y x z
def row2 (x y z w : V) := R.En x y z w ∧ R.C_x y x z ∧ ¬R.C_x y w z
def row3 (x y z w : V) := R.En x y z w ∧ R.C_x y x z ∧ R.C_x y w z
def r1 := ℰ x, ℰ y, ℰ z, ℰ w, ind (R.row1 x y z w)
def r2 := ℰ y, ℰ w, ℰ z, ℰ x, ind (R.row2 x y z w)
def r3 := ℰ y, ℰ w, ℰ x, ℰ z, ind (R.row3 x y z w)

omit [Nonempty V] in
theorem rows : R.P0_normal = R.r1 + R.r2 + R.r3 := by
  have e (x y z w : V) : ind (R.En x y z w) =
      ind (R.row1 x y z w) + ind (R.row2 x y z w) + ind (R.row3 x y z w) := by
    by_cases a : R.C_x y x z <;> by_cases b : R.C_x y w z <;> simp [row1,row2,row3,a,b]
  simp only [P0_normal,e,av_add,r1,r2,r3]
  congr 1
  · congr 1
    rw [av_comm]
    refine av_eq fun y => ?_
    conv_lhs => arg 1; ext x; rw [av_comm]
    rw [av_comm]
    exact av_eq fun w => av_comm _
  · rw [av_comm]
    refine av_eq fun y => ?_
    conv_lhs => arg 1; ext x; rw [av_comm]
    rw [av_comm]

def Qm (y : V) := ℰ x, ℰ z, ind (R.M y x z) * qxy G y z

theorem row1_cost {θ : ℝ} (ht : 0 ≤ θ) (hq : ∀ y z, N_xy A y z → qxy G y z ≤ θ) :
    R.r1 ≤ θ * R.bN + av R.Qm := by
  unfold r1 bN bN_x Qm
  conv_rhs => rhs; rw [av_comm]
  simp only [← av_left,← av_add]
  refine av_le fun x => av_le fun y => av_le fun z => ?_
  have h : (ℰ w, ind (R.row1 x y z w)) ≤ qxy G y z := by
    rw [← q_rot]
    exact av_le fun w => by rw [m_ind]; exact ind_mono fun e => e.1.1.2.2.2
  have hn : 0 ≤ qxy G y z := av_nn fun w => by rw [m_ind]; exact ind_nn _
  by_cases e : ∃ w, R.row1 x y z w
  · obtain ⟨w,⟨⟨a,_,c,_⟩,n⟩,k⟩ := e
    by_cases i : I3Prop G x y z
    · rw [ind_yes (show R.BN x y z from ⟨⟨c,i⟩,n⟩),mul_one]
      exact (h.trans (hq y z n)).trans (le_add_of_nonneg_right (mul_nonneg (ind_nn _) hn))
    · have m : R.M y x z := ⟨by rw [N_symm]; exact a.1.1,n,k,by rwa [← i_iff,I3_symm,i_iff]⟩
      rw [ind_yes m,one_mul]
      exact h.trans (le_add_of_nonneg_left (mul_nonneg ht (ind_nn _)))
  · push Not at e
    simp only [ind_no (e _),av_const]
    exact add_nonneg (mul_nonneg ht (ind_nn _)) (mul_nonneg (ind_nn _) hn)

omit [Nonempty V] in
theorem rows23_mem {x y z w : V} (e : R.En x y z w) (c : R.C_x y x z) :
    N_xy A y w ∧ I3Prop G y w x ∧ ¬I3Prop G y w z ∧ N_xy A w x ∧
    (R.C_x y w z ↔ R.C_x y w x) := by
  obtain ⟨⟨a,_,_,b⟩,_⟩ := e
  refine ⟨a.2.1,?_,?_,by rw [N_symm]; exact a.1.2.1,?_⟩
  · rw [← i_iff,← irot,i_iff]; exact a.2.2
  · rwa [← i_iff,I3_symm,i_iff]
  · rw [R.csymm y w z,← R.ceq c,R.csymm]

omit [Nonempty V] in
theorem row2_mem {x y z w : V} (h : R.row2 x y z w) :
    R.M y w z ∧ R.C_x y z x ∧ ¬R.M y w x := by
  obtain ⟨e,c,k⟩ := h
  obtain ⟨n,i,j,_,_⟩ := R.rows23_mem e c
  exact ⟨⟨n,e.2,k,j⟩,by rwa [R.csymm],fun a => a.2.2.2 i⟩
omit [Nonempty V] in
theorem row3_mem {x y z w : V} (h : R.row3 x y z w) :
    R.BN y w x ∧ R.C_x y x z ∧ ¬R.BN y w z := by
  obtain ⟨e,c,k⟩ := h
  obtain ⟨_,i,j,n,a⟩ := R.rows23_mem e c
  exact ⟨⟨⟨a.mp k,i⟩,n⟩,c,fun b => j b.1.2⟩

theorem table1 {θ S : ℝ} (ht : 0 ≤ θ) (hs : 0 ≤ S)
    (hq : ∀ y z, N_xy A y z → qxy G y z ≤ θ)
    (hp : ∀ y z, N_xy A y z → R.s_xy y z ≤ S) :
    R.r1 ≤ θ * (R.b + R.m) ∧ R.r2 ≤ S * R.m ∧ R.r3 ≤ S * R.b := by
  have bn : R.bN ≤ R.b := av_le fun _ => av_le fun _ => av_le fun _ => ind_mono And.left
  refine ⟨(R.row1_cost ht hq).trans ?_,?_,?_⟩
  · rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left bn ht) ?_
    unfold m m_x
    simp only [← av_left]
    refine av_le fun y => av_le fun x => av_le fun z => ?_
    by_cases e : R.M y x z
    · simpa [e] using hq y z e.2.1
    · simp [e]
  · unfold r2 m m_x
    simp only [← av_left]
    refine av_le fun y => av_le fun w => av_le fun z => ?_
    by_cases e : R.M y w z
    · rw [ind_yes e,mul_one]
      exact (av_le fun x => ind_mono fun h => (R.row2_mem (x := x) h).2.1).trans (hp y z e.2.1)
    · have no (x) : ¬R.row2 x y z w := fun h => e (R.row2_mem h).1
      simp [no,av_const,e]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left bn hs)
    unfold r3 bN bN_x
    simp only [← av_left]
    refine av_le fun y => av_le fun w => av_le fun x => ?_
    by_cases e : R.BN y w x
    · rw [ind_yes e,mul_one]
      exact (av_le fun z => ind_mono fun h => (R.row3_mem (z := z) h).2.1).trans
        (hp y x (R.cn (by rw [R.csymm]; exact e.1.1)))
    · have no (z) : ¬R.row3 x y z w := fun h => e (R.row3_mem h).1
      simp [no,av_const,e]

omit [Nonempty V] in
theorem weight_normal (f : V → ℝ) {K : ℝ} (hf : ∀ y, f y ^ 2 ≤ K) :
    R.P_normal f ≤ K * R.P0_normal := by
  unfold P_normal P0_normal
  simp only [← av_left]
  refine av_le fun x => av_le fun y => av_le fun z => av_le fun w => ?_
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hf y,hf z,sq_nonneg (f y - f z)]) (ind_nn _)
end ResPartition

theorem eq_Q_upper_of_bound {θ S F : ℝ} (ht : 0 ≤ θ) (hs : 0 ≤ S)
    (hq : ∀ y z, N_xy A y z → qxy G y z ≤ θ)
    (hp : ∀ y z, N_xy A y z → R.s_xy y z ≤ S)
    (f : V → ℝ) (hf : ∀ y, |f y| ≤ F) :
    R.P_normal f ≤ F^2 * (θ+S) * (R.b + R.m) ∧
    F^2 * (θ+S) * (R.b + R.m) ≤ 3 * F^2 * (θ+S) * p_err R := by
  obtain ⟨a,b,c⟩ := R.table1 ht hs hq hp
  constructor
  · refine (R.weight_normal f (fun y => sq_le_sq.mpr ((hf y).trans (le_abs_self F)))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [R.rows,a,b,c]) (sq_nonneg _)
  · have h : R.m ≤ 2 * p_err R := by
      unfold p_err
      rw [← av_left]
      exact av_le fun x => by linarith only [R.mp x,R.vx_nn x]
    linarith only [mul_le_mul_of_nonneg_left (show R.b + R.m ≤ 3 * p_err R by
      linarith only [R.bp,h]) (show 0 ≤ F^2 * (θ+S) by positivity)]

/-- Equation (Q), writing the uniform norm as a finite supremum. -/
theorem eq_Q_upper {θ S : ℝ} (ht : 0 ≤ θ) (hs : 0 ≤ S)
    (hq : ∀ y z, N_xy A y z → qxy G y z ≤ θ)
    (hp : ∀ y z, N_xy A y z → R.s_xy y z ≤ S) (f : V → ℝ) :
    R.P_normal f ≤ (⨆ y, |f y|)^2 * (θ+S) * (R.b + R.m) ∧
    (⨆ y, |f y|)^2 * (θ+S) * (R.b + R.m) ≤ 3 * (⨆ y, |f y|)^2 * (θ+S) * p_err R :=
  eq_Q_upper_of_bound R ht hs hq hp f
    (fun y => le_ciSup (Set.finite_range (fun z => |f z|)).bddAbove y)

/-! ### Disagreements and wedges -/
namespace ResPartition
def d (y z : V) := ℰ x, ind (R.cross x y z)
def beta (y z : V) := ℰ x, ind (R.B x y z)
def eta (_R : ResPartition G A t) (y z : V) :=
  ℰ x, ind (N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z)
def j (A : ExceptionalLabels V) (y z : V) := ℰ x, ind (N_xy A x y ∧ A.A x z)
def c (y z : V) := ℰ x, ind (R.C_x x y z)

omit [Nonempty V] [DecidableEq V] in
theorem rotate (f : V → V → V → ℝ) : (ℰ x, ℰ y, ℰ z, f x y z) = ℰ y, ℰ z, ℰ x, f x y z := by
  rw [av_comm]
  exact av_eq fun _ => av_comm _

omit [Nonempty V] in
theorem pair_means :
    (ℰ y, ℰ z, ind (A.A y z) * R.eta y z) = R.alpha ∧
    (ℰ y, ℰ z, ind (A.A y z) * R.d y z) = D_err R ∧
    (ℰ y, ℰ z, ind (A.A y z) * j A y z) = L_err A ∧
    (ℰ y, ℰ z, ind (A.A y z) * R.beta y z) = R.bA := by
  unfold alpha alpha_x D_err L_err bA bA_x
  rw [rotate (fun x y z => ind (A.A y z ∧ _ ∧ _ ∧ I3Prop G x y z)),
      rotate (fun x y z => ind (A.A y z ∧ R.cross x y z)),
      rotate (fun x y z => ind (R.BA x y z))]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [eta,← av_left,ind_and]
  · simp only [d,← av_left,ind_and]
  · rw [av_comm]
    refine av_eq fun y => av_eq fun z => ?_
    unfold j
    rw [← av_left]
    refine av_eq fun x => ?_
    rw [A.symm z y,A.symm x y,N_symm A x z,← ind_and]
    simp [and_comm]
  · simp only [beta,← av_left,BA,ind_and,mul_comm]

omit [Nonempty V] in
theorem eta_le (y z : V) : R.eta y z ≤ R.d y z + R.beta y z := by
  unfold eta d beta
  rw [← av_add]
  refine av_le fun x => ?_
  by_cases e : R.C_x x y z
  · exact (ind_mono (fun h => ⟨e,h.2.2⟩ : _ → R.B x y z)).trans
      (le_add_of_nonneg_left (ind_nn _))
  · exact (ind_mono (fun h => ⟨h.1,h.2.1,e⟩ : _ → R.cross x y z)).trans
      (le_add_of_nonneg_right (ind_nn _))

omit [Nonempty V] in
theorem alpha_bound : R.alpha ≤ D_err R + R.b ∧ D_err R + R.b ≤ D_err R + p_err R := by
  refine ⟨?_,add_le_add_right R.bp _⟩
  obtain ⟨a,d,_,b⟩ := R.pair_means
  have h : R.bA ≤ R.b := av_le fun _ => av_le fun _ => av_le fun _ => ind_mono And.left
  refine le_trans ?_ (add_le_add_right h _)
  rw [← a,← d,← b]
  simp only [← av_add,← mul_add]
  exact av_le fun y => av_le fun z => mul_le_mul_of_nonneg_left (R.eta_le y z) (ind_nn _)

omit [Nonempty V] in
theorem c_le (y z : V) : R.c y z ≤ qxy G y z + R.beta y z := by
  rw [← q_rot]
  unfold beta c
  rw [← av_add]
  refine av_le fun x => ?_
  rw [m_ind]
  by_cases h : I3Prop G x y z
  · simp [B,h]
  · simpa [B,h] using ind_one (R.C_x x y z)

theorem wedge_local (ha : Threshold G A) (cut : ∀ x, h_x A x < 0.00945)
    (y z w : V) (hn : N_xy A z w) :
    0.83224 ≤ R.d y z + R.d y w + R.beta z w := by
  have h : 1 ≤ h_x A y + h_x A z + h_x A w + R.d y z + R.d y w + R.c z w := by
    unfold h_x d c
    simp only [← av_add]
    rw [← av_const (V := V) 1]
    refine av_le fun x => ?_
    rw [A.symm y x,A.symm z x,A.symm w x]
    have hy := ind_nn (A.A x y)
    have hz := ind_nn (A.A x z)
    have hw := ind_nn (A.A x w)
    have hd := ind_nn (R.cross x y z)
    have he := ind_nn (R.cross x y w)
    have hc := ind_nn (R.C_x x z w)
    by_cases a : A.A x y
    · linarith [ind_yes a]
    by_cases b : A.A x z
    · linarith [ind_yes b]
    by_cases k : A.A x w
    · linarith [ind_yes k]
    by_cases i : R.C_x x y z
    · by_cases l : R.C_x x y w
      · linarith [ind_yes (R.ct i l)]
      · linarith [ind_yes (show R.cross x y w from ⟨a,k,l⟩)]
    · linarith [ind_yes (show R.cross x y z from ⟨a,b,i⟩)]
  linarith only [h,cut y,cut z,cut w,R.c_le z w,ha.hi z w hn]

end ResPartition

open ResPartition

theorem wedge_bound (ha : Threshold G A) (cut : ∀ x, h_x A x < 0.00945) :
    0.83224 * L_err A ≤ 2 * 0.00945 * D_err R + 0.00945 * p_err R := by
  have h := av_le fun y => av_le fun z => av_le fun w =>
    show 0.83224 * ind (A.A y z ∧ A.A y w ∧ N_xy A z w) ≤
        ind (A.A y z) * R.d y z * ind (A.A y w) +
        ind (A.A y w) * R.d y w * ind (A.A y z) + ind (A.A z y) * R.beta z w by
      by_cases e : A.A y z ∧ A.A y w ∧ N_xy A z w
      · simpa [e.1,e.2.1,e.2.2,A.symm z y] using R.wedge_local ha cut y z w e.2.2
      · rw [ind_no e,mul_zero]
        exact add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _)) (ind_nn _))
          (mul_nonneg (mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _)) (ind_nn _)))
            (mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _))
  have a (y : V) : (ℰ z, ℰ w, ind (A.A y z) * R.d y z * ind (A.A y w)) ≤
      0.00945 * (ℰ z, ind (A.A y z) * R.d y z) := by
    simp only [av_left,av_right]
    rw [mul_comm 0.00945]
    exact mul_le_mul_of_nonneg_left (cut y).le
      (av_nn fun _ => mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _))
  have b : (ℰ y, ℰ z, ℰ w, ind (A.A z y) * R.beta z w) ≤ 0.00945 * R.b := by
    rw [av_comm]
    have be : R.b = ℰ z, ℰ w, R.beta z w := rotate _
    rw [be,← av_left]
    refine av_le fun z => ?_
    rw [av_comm]
    simp only [av_right,← av_left]
    exact av_le fun w => mul_le_mul_of_nonneg_right (cut z).le (av_nn fun _ => ind_nn _)
  have a' := av_le a
  have a'' := av_le fun y => (av_comm (fun z w => ind (A.A y w) * R.d y w * ind (A.A y z))).le.trans (a y)
  rw [av_left,R.pair_means.2.1] at a' a''
  simp only [av_add,av_left 0.83224] at h
  unfold L_err
  linarith only [h,a',a'',b,R.bp]

/-! ### Exceptional triangles and the signed mean inequality -/

def J (A : ExceptionalLabels V) := ℰ x, h_x A x ^ 2
def tri (G : RGraph 3 V) (A : ExceptionalLabels V) (x y : V) :=
  ℰ z, ℰ w, ind (A.A x z) * ind (A.A x w) * I3 G y z w

theorem h_pos (ha : Threshold G A) (x : V) : 0 < h_x A x := by
  unfold h_x av
  refine div_pos (sum_pos' (fun _ _ => ind_nn _) ⟨x,mem_univ _,?_⟩) (by positivity)
  rw [ind_yes (ha.diag x)]; norm_num

include R in
theorem tri_weight (ha : Threshold G A) (x : V) :
    (ℰ y, ind (A.A x y) * (tri G A x y / h_x A x)) ≤ piDaisy 3 t * h_x A x ^ 2 := by
  have hx := h_pos ha x
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  let f := fun y => ind (A.A x y) / Fintype.card V / h_x A x
  have hf : ∑ y, f y = 1 := by
    have h : (ℰ y, ind (A.A x y)) = h_x A x := rfl
    unfold av at h
    simp only [f,div_eq_mul_inv,← sum_mul]
    simp only [← div_eq_mul_inv]
    rw [h,div_self hx.ne']
  have b := weighted_density_le_pi3 R.ht R.free f
    (fun _ => div_nonneg (div_nonneg (ind_nn _) hn.le) hx.le) hf
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b (sq_nonneg _))
  simp only [tri,av,f,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  field_simp

omit [Nonempty V] in
theorem tri_compare (x y : V) :
    tri G A y y ≤ tri G A x y + 2 * h_x A y * j A x y := by
  have e := av_le fun z => av_le fun w =>
    show ind (A.A y z) * ind (A.A y w) * I3 G y z w ≤
        ind (A.A x z) * ind (A.A x w) * I3 G y z w +
        ind (N_xy A z x ∧ A.A z y) * ind (A.A y w) +
        ind (N_xy A w x ∧ A.A w y) * ind (A.A y z) by
      rw [N_symm A z x,N_symm A w x,A.symm z y,A.symm w y]
      have i : 0 ≤ I3 G y z w := by rw [i_ind]; exact ind_nn _
      have k : I3 G y z w ≤ 1 := by rw [i_ind]; exact ind_one _
      by_cases a : A.A y z <;> by_cases b : A.A y w <;>
        by_cases c : A.A x z <;> by_cases d : A.A x w <;>
        simp [N_xy,a,b,c,d] <;> linarith
  simp only [av_add,av_left,av_right] at e
  unfold tri h_x j
  linarith only [e]

omit [Nonempty V] in
theorem tri_le (x y : V) : 0 ≤ tri G A x y ∧ tri G A x y ≤ h_x A x ^ 2 := by
  constructor
  · exact av_nn fun _ => av_nn fun _ => mul_nonneg (mul_nonneg (ind_nn _) (ind_nn _))
      (by rw [i_ind]; exact ind_nn _)
  · have h := av_le fun z => av_le fun w =>
      mul_le_of_le_one_right (mul_nonneg (ind_nn (A.A x z)) (ind_nn (A.A x w)))
        (show I3 G y z w ≤ 1 by rw [i_ind]; exact ind_one _)
    simp only [av_left,av_right] at h
    rw [sq]; exact h

theorem tri_ratio (ha : Threshold G A) (x y : V) :
    tri G A y y / h_x A y ≤ tri G A x y / h_x A x + 2 * j A x y + j A y x := by
  have hx := h_pos ha x
  have hy := h_pos ha y
  have hj : 0 ≤ j A y x := av_nn fun _ => ind_nn _
  have hk : 0 ≤ j A x y := av_nn fun _ => ind_nn _
  have hd : h_x A x ≤ h_x A y + j A y x := by
    unfold h_x j
    rw [← av_add]
    refine av_le fun z => ?_
    rw [N_symm A z y,A.symm z x]
    by_cases h : A.A y z
    · simp [N_xy,h,ind_one]
    · simp [N_xy,h]
  have h := tri_compare (G := G) (A := A) x y
  have tu := (tri_le (G := G) (A := A) y y).2
  have tl := (tri_le (G := G) (A := A) x y).1
  field_simp
  rcases le_total (h_x A x) (h_x A y) with e|e
  · linarith only [mul_le_mul_of_nonneg_right h hx.le, mul_le_mul_of_nonneg_left e tl,
      mul_nonneg (mul_nonneg hx.le hy.le) hj]
  · linarith only [mul_le_mul_of_nonneg_right h hy.le,
      mul_le_mul_of_nonneg_right tu (sub_nonneg.mpr e),
      mul_le_mul_of_nonneg_right hd (sq_nonneg (h_x A y)),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr e) hy.le) (add_nonneg hk hk),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr e) hy.le) hj]

include R in
theorem exceptional_triangles (ha : Threshold G A) :
    (ℰ y, tri G A y y) ≤ piDaisy 3 t * J A + 3 * L_err A := by
  have h := av_le fun x => av_le fun y =>
    mul_le_mul_of_nonneg_left (tri_ratio ha x y) (ind_nn (A.A x y))
  have e : (ℰ x, ℰ y, ind (A.A x y) * (tri G A y y / h_x A y)) = ℰ y, tri G A y y := by
    rw [av_comm]
    refine av_eq fun y => ?_
    simp only [A.symm _ y,av_right]
    exact mul_div_cancel₀ _ (h_pos ha y).ne'
  have l : (ℰ x, ℰ y, ind (A.A x y) * (2 * j A x y)) = 2 * L_err A := by
    rw [← R.pair_means.2.2.1]
    simp only [mul_left_comm _ (2 : ℝ),av_left]
  have k : (ℰ x, ℰ y, ind (A.A x y) * j A y x) = L_err A := by
    rw [av_comm]
    simp only [A.symm _ _]
    exact R.pair_means.2.2.1
  simp only [mul_add,av_add] at h
  have hw := av_le (tri_weight R ha)
  rw [av_left] at hw
  unfold J
  linarith only [e,l,k,h,hw]

include R in
/-- Equation (5). The comparison above actually bounds all edges with both
pairs through the chosen center exceptional, even if the opposite pair is normal. -/
theorem e3_bound (ha : Threshold G A) :
    (ℰ x, ℰ y, ℰ z, ind (I3Prop G x y z ∧ A.A x y ∧ A.A x z ∧ A.A y z)) ≤
      piDaisy 3 t * J A + 3 * L_err A := by
  refine le_trans ?_ (exceptional_triangles R ha)
  refine av_le fun x => av_le fun y => av_le fun z => ?_
  rw [i_ind,← ind_and,← ind_and]
  exact ind_mono fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.1⟩

def residualCost (G : RGraph 3 V) (A : ExceptionalLabels V) (x y z : V) :=
  ind (N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z) +
  2 * ind (A.A y z ∧ N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z) +
  ind (A.A x y) * ind (A.A x z) * I3 G x y z +
  2 * ind (A.A x y ∧ A.A x z ∧ N_xy A y z)

omit [Nonempty V] in
theorem residual_local (G : RGraph 3 V) (A : ExceptionalLabels V) (x y z : V) :
    3 * I3 G x y z ≤ residualCost G A x y z + residualCost G A y z x +
      residualCost G A z x y := by
  unfold residualCost N_xy
  simp only [← i_iff,← irot G x y z,← irot G y z x,A.symm y x,A.symm z x,A.symm z y]
  by_cases a : A.A x y <;> by_cases b : A.A x z <;> by_cases c : A.A y z <;>
    by_cases i : I3Prop G x y z <;> norm_num [I3,i,a,b,c]

theorem residual_density (ha : Threshold G A) :
    dbar G - piDaisy 3 t * J A ≤ (1-aParam t) * (ℰ x, u_x A x ^ 2) -
      p_err R + 2 * R.alpha + 6 * L_err A := by
  have h := av_le fun x => av_le fun y => av_le fun z => residual_local G A x y z
  simp only [av_add,av_left] at h
  have e := rotate (residualCost G A)
  have e' := rotate (fun x y z => residualCost G A z x y)
  have d : (ℰ x, ℰ y, ℰ z, I3 G x y z) = dbar G := av_eq fun x => av2 (I3 G x)
  have l := exceptional_triangles R ha
  have p : p_err R = (1-aParam t) * (ℰ x, u_x A x ^ 2) -
      (ℰ x, ℰ y, ℰ z, ind (N_xy A x y ∧ N_xy A x z ∧ I3Prop G x y z)) := by
    unfold p_err
    rw [← av_left,← av_sub]
    exact av_eq R.p_eq
  have c : dbar G ≤ ℰ x, ℰ y, ℰ z, residualCost G A x y z := by
    have e'' := rotate (fun x y z => residualCost G A y z x)
    linarith only [h,d,e,e',e'']
  simp only [residualCost,av_add,av_left] at c
  unfold alpha alpha_x L_err
  unfold tri L_err at l
  have hn := L_nn A
  unfold L_err at hn
  linarith only [p,c,l,hn]

def signedMean (A : ExceptionalLabels V) (t : ℕ) :=
  (1-aParam t) * (ℰ x, u_x A x * (h_x A x - hStar t))
def stabError (G : RGraph 3 V) (A : ExceptionalLabels V) (t : ℕ) :=
  (1+hStar t)/2 * ((piDaisy 3 t - dbar G) - (piDaisy 3 t - rhoStar t) * (1-J A))

theorem mean_bound (ht : 32 ≤ t) (ha : Threshold G A) :
    signedMean A t ≤ (1+hStar t) * (R.alpha - p_err R / 2 + 3 * L_err A) +
      stabError G A t := by
  have k := k_min ht
  obtain ⟨a,b⟩ := a_range ht
  have h : (1+hStar t)*rhoStar t = (1-aParam t)*(1-hStar t) := by
    rw [rhoStar_eq (by omega),hStar_eq_a2_div_k (by omega)]
    have hk : 0 < kParam t := by linarith
    have hm : 0 < 1-aParam t + 2*aParam t^2 := by nlinarith
    rw [← mul_div_assoc,div_eq_iff hm.ne']
    field_simp [hk.ne']
    unfold kParam
    ring
  have e := av_eq fun x =>
    show (1+hStar t)*((1-aParam t)*u_x A x^2 - rhoStar t*(1-h_x A x^2)) =
      -2*((1-aParam t)*(u_x A x*(h_x A x-hStar t))) by
        rw [u_eq]
        linarith only [congrArg (fun z => z * (1-h_x A x^2)) h]
  simp only [av_left,av_sub,av_const] at e
  have l := mul_le_mul_of_nonneg_left (residual_density R ha)
    (show 0 ≤ 1+hStar t by linarith [(star_range ht).1])
  unfold J at l
  unfold signedMean stabError J
  linarith only [e,l]

/-! ### Weighted four-vertex lower bound -/
def hbar (A : ExceptionalLabels V) := av (h_x A)
def g (A : ExceptionalLabels V) (x : V) := h_x A x - hbar A
def weight (A : ExceptionalLabels V) (x : V) := 1 - 0.53 * g A x
def sigma2 (A : ExceptionalLabels V) := ℰ x, g A x ^ 2
def lam (t : ℕ) := 2 * aParam t ^ 2 / (1-aParam t)
def F₀ : ℝ := 1 + 0.53 * 0.00945

theorem lam_bounds (ht : 32 ≤ t) : 0 ≤ lam t ∧ lam t ≤ 1/496 := by
  obtain ⟨a,b⟩ := a_range ht
  have h : 0 < 1-aParam t := by linarith
  unfold lam
  exact ⟨by positivity,(div_le_iff₀ h).mpr (by nlinarith)⟩

theorem mean_range (cut : ∀ x, h_x A x < 0.00945) : 0 ≤ hbar A ∧ hbar A ≤ 0.00945 :=
  ⟨av_nn (h_nn A), (av_le fun x => (cut x).le).trans_eq (av_const _)⟩

theorem g_abs (cut : ∀ x, h_x A x < 0.00945) (x : V) : |g A x| ≤ 0.00945 := by
  obtain ⟨a,b⟩ := mean_range cut
  unfold g
  exact abs_le.mpr ⟨by linarith [h_nn A x],by linarith [cut x]⟩

theorem weights (cut : ∀ x, h_x A x < 0.00945) (x : V) :
    0 ≤ weight A x ∧ weight A x ≤ F₀ ∧
    0.99 + 0.00000808507225 ≤ weight A x ^ 2 ∧ weight A x ^ 2 ≤ 1.0101 := by
  obtain ⟨a,b⟩ := abs_le.mp (g_abs cut x)
  have lo : 1 - 0.53 * 0.00945 ≤ weight A x := by unfold weight; linarith
  have hi : weight A x ≤ F₀ := by unfold weight F₀; linarith
  unfold F₀ at hi
  exact ⟨by linarith,hi,by nlinarith,by nlinarith⟩

namespace ResPartition

def biasTerm (x : V) := ℰ y, ind (N_xy A x y) * g A y * (u_x A x - R.s_xy x y)
def T (x : V) := ℰ w, R.R_xw (weight A) x w

omit [Nonempty V] in
theorem alpha_nn (x : V) : 0 ≤ R.alpha_x x := av_nn fun _ => av_nn fun _ => ind_nn _

omit [Nonempty V] in
theorem cross_total (x : V) :
    (ℰ y, ℰ w, ind (R.cross x y w) * weight A y) =
      (1-aParam t)*u_x A x^2 - R.v_x x - 0.53*R.biasTerm x := by
  have e (y : V) : (ℰ w, ind (R.cross x y w) * weight A y) =
      (1-aParam t)*u_x A x*ind (N_xy A x y) - ind (N_xy A x y)*R.e x y -
      0.53*(ind (N_xy A x y)*g A y*(u_x A x-R.s_xy x y)) := by
    rw [av_right,R.cross_mass,weight,ResPartition.e]; ring
  simp only [e,av_sub,av_left,R.e_mean,biasTerm]
  change _ * u_x A x - _ - _ = _
  ring

theorem T_lower (cut : ∀ x, h_x A x < 0.00945) (x : V) :
    (1-aParam t)*u_x A x^2 - 0.53*R.biasTerm x -
      F₀*(2*R.p_x x+R.alpha_x x) ≤ R.T x := by
  have b := av_le fun y => av_le fun w =>
    show ind (R.cross x y w) * weight A y ≤ ind (R.eligible x w y) * weight A y +
      F₀ * (ind (R.M x y w) + ind (A.A y w ∧ N_xy A x y ∧ N_xy A x w ∧ I3Prop G x y w)) by
        have fw := weights cut y
        have fp : 0 ≤ F₀ := by unfold F₀; norm_num
        have i := ind_nn (R.M x y w)
        have j := ind_nn (A.A y w ∧ N_xy A x y ∧ N_xy A x w ∧ I3Prop G x y w)
        have n := mul_nonneg (ind_nn (R.eligible x w y)) fw.1
        by_cases h : R.cross x y w
        · rw [ind_yes h,one_mul]
          by_cases k : I3Prop G x y w
          · by_cases l : A.A y w
            · rw [ind_yes (And.intro l (And.intro h.1 (And.intro h.2.1 k)))]
              linarith only [n,fw.2.1,mul_nonneg fp i]
            · rw [ind_yes (show R.eligible x w y from ⟨h,l,k⟩),one_mul]
              exact le_add_of_nonneg_right (mul_nonneg fp (add_nonneg i j))
          · rw [ind_yes (show R.M x y w from ⟨h.1,h.2.1,h.2.2,k⟩)]
            linarith only [n,fw.2.1,mul_nonneg fp j]
        · rw [ind_no h,zero_mul]
          exact add_nonneg n (mul_nonneg fp (add_nonneg i j))
  rw [R.cross_total] at b
  simp only [av_add,av_left F₀] at b
  unfold T R_xw alpha_x
  rw [av_comm (fun w y => ind (R.eligible x w y) * weight A y)]
  have m := R.mp x
  unfold m_x at m
  unfold F₀ at *
  linarith only [b,m,R.vx_nn x]

theorem lower_local (ht : 32 ≤ t) (cut : ∀ x, h_x A x < 0.00945) (x : V) :
    aParam t^2 * u_x A x ^ 3 - lam t * F₀ * (2*R.p_x x+R.alpha_x x) -
      0.53*lam t*(u_x A x * R.biasTerm x) ≤ R.P_x (weight A) x := by
  have hu : 0 < u_x A x := by rw [u_eq]; linarith [cut x]
  obtain ⟨l,k⟩ := eq_P_lower R (weight A) (fun y => (weights cut y).1) x hu
  let B := (1-aParam t)*u_x A x^2
  have a := (a_range ht).2
  have ap : 0 < 1-aParam t := by linarith
  have hq : 0 < ((t-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h : ((t-1 : ℕ) : ℝ)*aParam t = 1-aParam t := by
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,aParam]
    have ht' : (0 : ℝ) < t := by positivity
    field_simp
  have e : (B^2 + 2*B*(R.T x-B)) / (u_x A x*((t-1 : ℕ) : ℝ)^2) =
      aParam t^2 * u_x A x^3 + lam t*u_x A x*(R.T x-B) := by
    unfold B lam
    have he := congrArg (fun v => v^2) h
    change (((t-1 : ℕ) : ℝ)*aParam t)^2 = (1-aParam t)^2 at he
    rw [mul_pow] at he
    rw [div_eq_iff (by positivity)]
    field_simp [ap.ne']
    rw [← he]
    ring
  have nn := (lam_bounds ht).1
  have p := mul_nonneg (show 0 ≤ F₀ by unfold F₀; norm_num)
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (R.px_nn x)) (R.alpha_nn x))
  refine le_trans ?_ (l.trans k)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (show B^2 + 2*B*(R.T x-B) ≤ R.T x ^ 2 by nlinarith [sq_nonneg (R.T x-B)]) (by positivity))
  rw [e]
  have ht' := mul_le_mul_of_nonneg_left (R.T_lower cut x) (mul_nonneg nn hu.le)
  unfold B
  linarith only [ht',mul_nonneg nn (mul_nonneg (sub_nonneg.mpr (u_le A x)) p)]

theorem weighted_lower (ht : 32 ≤ t) (cut : ∀ x, h_x A x < 0.00945) :
    aParam t^2 * (ℰ x, u_x A x^3) - lam t*F₀*(2*p_err R + R.alpha) -
      0.53*lam t*(ℰ x, u_x A x*R.biasTerm x) ≤ R.P (weight A) := by
  have h := av_le (R.lower_local ht cut)
  simp only [av_add,av_sub,av_left] at h
  exact h
end ResPartition

/-! ### Sharpening the normal-pair estimate -/
namespace ResPartition

def slack (y w : V) := (ℰ z, ind (R.M y w z)) - (ℰ z, ind (R.B y w z))

omit [Nonempty V] in
theorem slack_nn (y w : V) : 0 ≤ R.slack y w := by
  unfold slack
  rw [sub_nonneg,ind_av,ind_av]
  by_cases h : N_xy A y w
  · convert greedy_pivot_mass_bound (R.charge y) w ((mem_U ..).mpr h) using 1
    · unfold internalNeighborMass
      congr 1
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_U,B]
      exact ⟨fun e => ⟨R.cn (by rw [R.csymm]; exact e.1), ((R.same ..).mp e.1).2,e.2⟩,
        fun e => ⟨(R.same ..).mpr ⟨h,e.2.1⟩,e.2.2⟩⟩
    · unfold missingCrossMass
      congr 1
      ext z
      simp [R.m_pair,h]
  · have e : (univ.filter (R.B y w)) = ∅ := by ext z; simp [B,R.same,h]
    rw [e]; simp [uMass]; positivity

omit [Nonempty V] in
theorem slack_mean (y : V) : (ℰ w, R.slack y w) = R.p_x y - R.v_x y := by
  simp only [slack,av_sub]
  change R.m_x y - R.b_x y = _
  linarith only [R.ident y]

theorem q_slack (cut : ∀ x, h_x A x < 0.00945) (y w : V) (hw : N_xy A y w) :
    qxy G y w ≤ 0.00945 + aParam t + Real.sqrt (R.v_x y) + R.slack y w := by
  have e : qxy G y w ≤ h_x A y + R.s_xy y w + R.slack y w := by
    unfold h_x s_xy slack
    rw [← q_mean,← av_add,← av_sub,← av_add]
    refine av_le fun z => ?_
    have h := R.cn (x := y) (y := z) (z := w)
    rw [← R.csymm] at h
    rw [m_ind]
    by_cases a : A.A y z
    · have b : ¬R.C_x y w z := fun e => h e a
      simp [B,M,N_xy,a,b,ind_one]
    by_cases b : R.C_x y w z <;> by_cases i : I3Prop G y w z <;>
      norm_num [M,B,b,i,hw,show N_xy A y z from a,a]
  have a : 0 ≤ aParam t := by unfold aParam; positivity
  linarith only [e,cut y,R.size_dev y w hw,mul_le_of_le_one_right a (u_le A y)]

def cost (y : V) :=
  (0.13941 + 0.00945 + aParam t + Real.sqrt (R.v_x y)) * R.m_x y / 2 +
    Real.sqrt (R.m_x y) * (R.p_x y - R.v_x y) / 2

theorem qm_cost (ha : Threshold G A) (cut : ∀ x, h_x A x < 0.00945) (y : V) :
    R.Qm y ≤ R.cost y := by
  let l := R.slack y
  let r := fun x z => Real.sqrt (l x * l z)
  have ln (x) : 0 ≤ l x := R.slack_nn y x
  have cs := av_cs2 (fun x z => ind (R.M y x z)) r
  have er (x z) : r x z ^ 2 = l x * l z := Real.sq_sqrt (mul_nonneg (ln x) (ln z))
  simp only [ind_sq,er,av_left,av_right] at cs
  have b : (ℰ x, ℰ z, ind (R.M y x z) * r x z) ≤ Real.sqrt (R.m_x y) * av l := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (av_nn ln))
    rw [mul_pow,Real.sq_sqrt (R.mx_nn y),sq (av l)]
    exact cs
  have s : (ℰ x, ℰ z, ind (R.M y x z) * qxy G y x) = R.Qm y := by
    rw [av_comm]
    refine av_eq fun z => av_eq fun x => ?_
    rw [M,R.csymm,i_swap]
    simp only [M,and_left_comm]
  let C := 0.13941 + 0.00945 + aParam t + Real.sqrt (R.v_x y)
  have k := av_le fun x => av_le fun z =>
    show ind (R.M y x z) * qxy G y x + ind (R.M y x z) * qxy G y z ≤
        C * ind (R.M y x z) + ind (R.M y x z) * r x z by
      by_cases e : R.M y x z
      · rw [ind_yes e,one_mul,one_mul,mul_one,one_mul]
        unfold C
        rcases le_total (l x) (l z) with a|a
        · have d : l x ≤ r x z := Real.le_sqrt_of_sq_le (by
            rw [sq]; exact mul_le_mul_of_nonneg_left a (ln x))
          unfold l at d
          linarith only [R.q_slack cut y x e.1,ha.hi y z e.2.1,d]
        · have d : l z ≤ r x z := Real.le_sqrt_of_sq_le (by
            rw [sq]; exact mul_le_mul_of_nonneg_right a (ln z))
          unfold l at d
          linarith only [R.q_slack cut y z e.2.1,ha.hi y x e.1,d]
      · simp [e]
  simp only [av_add,av_left C] at k
  have m : av l = R.p_x y - R.v_x y := R.slack_mean y
  rw [m] at b
  unfold cost
  unfold C at k
  unfold Qm at s ⊢
  unfold m_x at b ⊢
  linarith only [s,b,k]

/-- The indicator selects missing neighbors in other parts and normal
internal neighbors in the part of w. -/
def Z (y w z : V) := R.M y w z ∨ R.BN y w z

omit [Nonempty V] in
theorem Z_rows (y w z x : V) :
    ind (R.row2 x y z w) + ind (R.row3 z y x w) ≤
      ind (R.C_x y z x) * (ind (R.Z y w z) * (1 - ind (R.Z y w x))) := by
  by_cases a : R.row2 x y z w
  · obtain ⟨m,c,k⟩ := R.row2_mem a
    have n : ¬R.C_x y w x := by
      rw [R.csymm,← R.ceq c,R.csymm]; exact m.2.2.1
    have b : ¬R.row3 z y x w := fun h => n h.2.2
    have l : ¬R.Z y w x := fun h => h.elim k (fun u => n u.1.1)
    simp [a,b,l,c,show R.Z y w z from Or.inl m]
  by_cases b : R.row3 z y x w
  · obtain ⟨m,c,k⟩ := R.row3_mem b
    have l : ¬R.Z y w x := fun h => h.elim (fun u => u.2.2.1 b.2.2) k
    simp [a,b,l,c,show R.Z y w z from Or.inr m]
  rw [ind_no a,ind_no b,add_zero]
  exact mul_nonneg (ind_nn _) (mul_nonneg (ind_nn _) (sub_nonneg.mpr (ind_one _)))

omit [Nonempty V] in
theorem rows_cost (y w : V) :
    (ℰ z, ℰ x, ind (R.row2 x y z w) + ind (R.row3 z y x w)) ≤
      aParam t * u_x A y * ((ℰ z, ind (R.M y w z)) + (ℰ z, ind (R.BN y w z))) +
        R.v_x y / 4 := by
  let p := R.part_x y
  let f := fun z => ind (R.Z y w z)
  let r := fun i => ℰ z, ind (p z = some i) * f z
  have e : ∑ i, r i = (ℰ z, ind (R.M y w z)) + (ℰ z, ind (R.BN y w z)) := by
    unfold r
    rw [← av_sum,← av_add]
    refine av_eq fun z => ?_
    by_cases h : R.Z y w z
    · have hz : N_xy A y z := h.elim (fun a => a.2.1)
        (fun a => R.cn (by rw [R.csymm]; exact a.1.1))
      obtain ⟨i,hi⟩ := (R.supp_iff y z).mpr hz
      change p z = some i at hi
      rw [sum_eq_single i]
      · rcases h with m|b
        · have n : ¬R.BN y w z := fun b => m.2.2.1 b.1.1
          simp [hi,f,Z,m,n]
        · have n : ¬R.M y w z := fun m => m.2.2.1 b.1.1
          simp [hi,f,Z,b,n]
      · intro j _ hn; simp [hi,Ne.symm hn]
      · simp
    · simp [f,h,show ¬R.M y w z from fun a => h (.inl a),show ¬R.BN y w z from fun a => h (.inr a)]
  refine (av_le fun z => av_le fun x => R.Z_rows y w z x).trans ?_
  rw [R.part_slice,← e]
  unfold v_x vMass
  simp only [mul_sum,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have k : (ℰ z, ℰ x, ind (p z = some i)*ind (p x = some i)*(f z*(1-f x))) =
      r i * (partMass p i - r i) := by
    have q (z x) : ind (p z = some i)*ind (p x = some i)*(f z*(1-f x)) =
        ind (p z = some i)*f z*(ind (p x = some i)-ind (p x = some i)*f x) := by ring
    simp only [q,av_left,av_sub,av_right,ind_av,r,partMass]
  change (ℰ z, ℰ x, ind (p z = some i)*ind (p x = some i)*(f z*(1-f x))) ≤ _
  rw [k,u_mass]
  linarith only [sq_nonneg (r i - (partMass p i - aParam t * uMass (U_x A y))/2)]

end ResPartition

theorem normal_raw (ha : Threshold G A) (cut : ∀ x, h_x A x < 0.00945) :
    R.P0_normal ≤ (0.13941 + aParam t) * R.bN + aParam t * R.m + R.v/4 + av R.cost := by
  have r := R.row1_cost (by norm_num : (0:ℝ) ≤ 0.13941) ha.hi
  have b := av_le (R.qm_cost ha cut)
  have p := av_le fun y => av_le fun w => R.rows_cost y w
  simp only [av_add,av_left,av_const] at p
  have k : (ℰ y, aParam t * u_x A y * (R.m_x y + R.bN_x y)) ≤ aParam t * (R.m + R.bN) := by
    unfold m bN
    rw [← av_add,← av_left]
    exact av_le fun y => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by unfold aParam; positivity) (u_le A y))
      (add_nonneg (R.mx_nn y) (av_nn fun _ => av_nn fun _ => ind_nn _))
  have v : (ℰ y, R.v_x y / 4) = R.v / 4 := av_div _ _
  rw [R.rows]
  unfold r2 r3
  unfold m_x bN_x at k
  linarith only [r,b,p,k,v]

theorem normal_point (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) (x : V) :
    (0.13941+aParam t)*R.bN_x x + aParam t*R.m_x x + R.v_x x/4 + R.cost x ≤
      0.44893*R.p_x x - 0.0835*R.v_x x - 0.17066*R.bA_x x := by
  have a := (a_range ht).2
  have p := R.px_nn x
  have m := R.mx_nn x
  have v := R.vx_nn x
  have d := R.px_cut ht hd ha x
  have bv := R.bv x
  have bn : 0 ≤ R.bN_x x := av_nn fun _ => av_nn fun _ => ind_nn _
  have b := R.split_b x
  have u := R.mp x
  have z : Real.sqrt (R.m_x x) ≤ 0.06252 := by
    nlinarith only [Real.sq_sqrt m,u,d,v,sq_nonneg (Real.sqrt (R.m_x x)-0.06252)]
  have s := Real.sqrt_nonneg (R.v_x x)
  have y : R.p_x x * Real.sqrt (R.v_x x) ≤ 0.0044*R.p_x x + 0.111*R.v_x x := by
    linarith only [sq_nonneg (0.222 * Real.sqrt (R.v_x x) - R.p_x x),
      Real.sq_sqrt v,mul_le_mul_of_nonneg_right d p,p]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right a bn,mul_le_mul_of_nonneg_right a m,
    mul_le_mul_of_nonneg_right z (show 0 ≤ R.p_x x - R.v_x x by linarith),
    mul_le_mul_of_nonneg_left u s,mul_nonneg v s,b,bv,u,v,y]

theorem eq_Q_sharp (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    R.P_normal (weight A) ≤ 1.0101 * (0.44893*p_err R - 0.0835*R.v - 0.17066*R.bA) := by
  have c := hx_lt_H R ht hd ha
  refine (R.weight_normal _ fun y => (weights c y).2.2.2).trans
    (mul_le_mul_of_nonneg_left ((normal_raw R ha c).trans ?_) (by norm_num))
  have z := av_le (normal_point R ht hd ha)
  simp only [av_left,av_add,av_div,av_sub] at z
  exact z

/-! ### Exceptional opposite pairs -/

namespace ResPartition
def lost (y z x w : V) := R.cross x y w ∧ ¬R.E_event x y z w
def loss (y z : V) := ℰ x, ℰ w, ind (R.lost y z x w)
def totalLoss := ℰ y, ℰ z, ind (A.A y z) * R.loss y z
def mainWeight := ℰ x, ℰ y, ind (N_xy A x y) * (h_x A y * weight A y^2) * (u_x A x-R.s_xy x y)

omit [Nonempty V] in
theorem ea_symm (x y z w : V) : R.Ea x y z w = R.Ea x z y w := by
  rw [Ea,Ea,E_event,E_event,R.csymm,i_swap,A.symm]
  simp only [and_left_comm]

theorem exceptional_upper (cut : ∀ x, h_x A x < 0.00945) :
    R.P_exceptional (weight A) ≤ R.mainWeight - 0.99 * R.totalLoss := by
  have b := av_le fun x => av_le fun y => av_le fun z => av_le fun w =>
    mul_le_mul_of_nonneg_left (show weight A y * weight A z ≤ (weight A y^2 + weight A z^2)/2 by
      nlinarith [sq_nonneg (weight A y-weight A z)]) (ind_nn (R.Ea x y z w))
  have sym : (ℰ x, ℰ y, ℰ z, ℰ w, ind (R.Ea x y z w)*weight A z^2) =
      ℰ x, ℰ y, ℰ z, ℰ w, ind (R.Ea x y z w)*weight A y^2 := by
    refine av_eq fun x => ?_
    rw [av_comm]
    exact av_eq fun y => av_eq fun z => av_eq fun w => by rw [R.ea_symm]
  simp only [← mul_div_assoc,mul_add,av_div,av_add] at b
  have k := av_le fun x => av_le fun y => av_le fun z => av_le fun w =>
    show ind (R.Ea x y z w)*weight A y^2 ≤
      ind (A.A y z) * (ind (R.cross x y w) * weight A y^2) -
        0.99 * (ind (A.A y z) * ind (R.lost y z x w)) by
      by_cases a : A.A y z
      · by_cases e : R.E_event x y z w
        · simp [Ea,a,e,e.1.1,lost]
        · by_cases u : R.cross x y w
          · simp [Ea,a,e,lost,u]; linarith [(weights cut y).2.2.1]
          · simp [Ea,a,e,lost,u]
      · simp [Ea,a]
  have l : (ℰ x, ℰ y, ℰ z, ℰ w, ind (A.A y z)*ind (R.lost y z x w)) = R.totalLoss := by
    rw [rotate]
    simp only [totalLoss,loss,av_left]
  have m : (ℰ x, ℰ y, ℰ z, ℰ w, ind (A.A y z)*(ind (R.cross x y w)*weight A y^2)) =
      R.mainWeight := by
    refine av_eq fun x => av_eq fun y => ?_
    rw [av_comm]
    simp only [av_right,av_left,R.cross_mass,h_x]
    ring
  simp only [av_sub,av_left 0.99] at k
  unfold P_exceptional
  linarith only [b,sym,k,l,m]

def etaEvent (G : RGraph 3 V) (A : ExceptionalLabels V) (y z w : V) :=
  N_xy A w y ∧ N_xy A w z ∧ I3Prop G w y z
def epsPair (y : V) := ℰ w, ind (N_xy A y w) * R.beta y w
def varPair (y : V) := ℰ x, ind (N_xy A x y) * R.e x y ^ 2
def target (y z : V) :=
  1.0133 * R.eta y z + 0.0658 * R.d y z + 0.1394 * j A y z - 0.172 * R.beta y z

theorem cdj (y z : V) : R.c y z + R.d y z + j A y z = 1-h_x A y := by
  rw [← u_eq]
  unfold c d j u_x
  rw [← av_add,← av_add]
  refine av_eq fun x => ?_
  rw [N_symm A y x]
  by_cases c : R.C_x x y z
  · have h := R.cn c
    have k := R.cn (show R.C_x x z y by rwa [R.csymm])
    simp [h,c,cross,show ¬ A.A x z = true from k]
  · by_cases a : A.A x z <;> simp [cross,c,N_xy,a]

theorem eta_bounds (ha : Threshold G A) {y z : V} (a : A.A y z) :
    0 ≤ R.eta y z ∧ R.eta y z ≤ 0.8606 := by
  refine ⟨av_nn fun _ => ind_nn _,?_⟩
  have k := av_le fun w => show ind (N_xy A w y ∧ N_xy A w z ∧ I3Prop G w y z) ≤
      1 - M3 G w y z by rw [M3,sub_sub_cancel,i_ind]; exact ind_mono fun h => h.2.2
  rw [av_sub,q_rot] at k
  rw [av_const] at k
  unfold eta
  linarith only [ha.lo y z a,k]

omit [Nonempty V] in
theorem no_c {x y z : V} (hn : N_xy A x y) (hc : ¬R.C_x x y z) :
    (ℰ w, ind (R.lost y z x w)) = u_x A x - R.s_xy x y := by
  have e (w : V) : R.lost y z x w = R.cross x y w :=
    propext ⟨And.left,fun k => ⟨k,fun a => hc a.2.2.1⟩⟩
  simp only [e,R.cross_mass,ind_yes hn,one_mul]

theorem small_loss (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A)
    {y z : V} (a : A.A y z) (small : R.eta y z ≤ 0.65) :
    R.target y z ≤ R.loss y z + R.epsPair y := by
  have cut := hx_lt_H R ht hd ha
  let bad := fun x w => ind (etaEvent G A y z w) * (ind (A.A x w) + ind (R.C_x x y w))
  have b : (ℰ x, ℰ w, bad x w) ≤ (0.00945+0.13941) * R.eta y z + R.epsPair y := by
    rw [av_comm]
    unfold eta epsPair
    rw [← av_left,← av_add]
    refine av_le fun w => ?_
    have h : (ℰ x, ind (A.A x w)) = h_x A w := av_eq fun x => by rw [A.symm]
    unfold bad
    rw [av_left,av_add,h]
    change ind (etaEvent G A y z w) * (h_x A w + R.c y w) ≤
      _ * ind (etaEvent G A y z w) + _
    by_cases k : etaEvent G A y z w
    · have n : N_xy A y w := by rw [N_symm]; exact k.1
      rw [ind_yes k,ind_yes n,one_mul,mul_one,one_mul]
      linarith only [R.c_le y w,ha.hi y w n,cut w]
    · rw [ind_no k,zero_mul,mul_zero,zero_add]
      exact mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _)
  have step (x : V) : 0.91505 * (ind (R.cross x y z) + ind (N_xy A x y ∧ A.A x z)) +
      ind (R.C_x x y z) * R.eta y z ≤ (ℰ w, ind (R.lost y z x w)) + (ℰ w, bad x w) := by
    have nn : 0 ≤ (ℰ w, bad x w) :=
      av_nn fun w => mul_nonneg (ind_nn _) (add_nonneg (ind_nn _) (ind_nn _))
    by_cases c : R.C_x x y z
    · have k : ¬(N_xy A x y ∧ A.A x z) := fun h => R.cn
        (show R.C_x x z y by rwa [R.csymm]) h.2
      have n : ¬R.cross x y z := fun h => h.2.2 c
      rw [ind_no k,ind_no n,ind_yes c,add_zero,mul_zero,zero_add,one_mul,← av_add]
      refine av_le fun w => ?_
      change ind (etaEvent G A y z w) ≤ _
      by_cases e : etaEvent G A y z w
      · have bn := ind_nn (R.lost y z x w)
        unfold bad
        rw [ind_yes e,one_mul]
        by_cases i : A.A x w
        · linarith [ind_yes i,ind_nn (R.C_x x y w)]
        by_cases j : R.C_x x y w
        · linarith [ind_yes j,ind_nn (A.A x w)]
        have l : R.lost y z x w := ⟨⟨R.cn c,i,j⟩,fun h => h.2.2.2 e.2.2⟩
        simp [l,i,j]
      · simp [bad,e,ind_nn]
    rw [ind_no c,zero_mul,add_zero]
    by_cases n : N_xy A x y
    · rw [R.no_c n c]
      have h : ind (R.cross x y z) + ind (N_xy A x y ∧ A.A x z) = 1 := by
        by_cases l : A.A x z <;> simp [cross,n,c]; all_goals simp [N_xy,l]
      rw [h,u_eq]
      linarith only [cut x,sxy_le_S R ht hd ha x y n,nn]
    · simp only [cross,n,false_and,ind_no (not_false : ¬False),add_zero,mul_zero]
      exact add_nonneg (av_nn fun _ => ind_nn _) nn
  have h := av_le step
  simp only [av_add,av_left,av_right] at h
  change 0.91505 * (R.d y z + j A y z) + R.c y z * R.eta y z ≤ R.loss y z + _ at h
  have en := (R.eta_bounds ha a).1
  have dn : 0 ≤ R.d y z := av_nn fun _ => ind_nn _
  have jn : 0 ≤ j A y z := av_nn fun _ => ind_nn _
  have bn : 0 ≤ R.beta y z := av_nn fun _ => ind_nn _
  unfold target
  linarith only [h,b,R.eta_le y z,dn,jn,bn,
    congrArg (fun u => u * R.eta y z) (R.cdj y z),
    mul_le_mul_of_nonneg_right small (add_nonneg dn jn),
    mul_le_mul_of_nonneg_right (cut y).le en]

/-- Equation (10) before bounding the part-size error. The entire crossing
opportunity is lost when x is normal to y but y and z do not share a part. -/
theorem eq_10 (y z : V) :
    (1-h_x A y)*R.eta y z + (1-R.eta y z)*(R.d y z+j A y z) -
      (ℰ x, ind (N_xy A x y)*(h_x A x+R.s_xy x y)) ≤ R.loss y z := by
  have step (x : V) :
      ind (R.C_x x y z) * R.eta y z + ind (R.cross x y z) + ind (N_xy A x y ∧ A.A x z) ≤
      (ℰ w, ind (R.lost y z x w)) + ind (N_xy A x y)*(h_x A x+R.s_xy x y) := by
    by_cases n : N_xy A x y
    case neg =>
      have k : ¬R.C_x x y z := fun e => n (R.cn e)
      simpa [cross,k,n] using (show 0 ≤ (ℰ w, ind (R.lost y z x w)) from av_nn fun _ => ind_nn _)
    rw [ind_yes n,one_mul]
    by_cases c : R.C_x x y z
    · have k : ¬(N_xy A x y ∧ A.A x z) := fun h =>
        R.cn (show R.C_x x z y by rwa [R.csymm]) h.2
      rw [ind_no k,ind_no (show ¬R.cross x y z from fun h => h.2.2 c),
        ind_yes c,one_mul,add_zero,add_zero]
      have v : R.eta y z ≤ (ℰ w, ind (R.lost y z x w)) + h_x A x + R.s_xy x y := by
        unfold h_x s_xy
        rw [← av_add,← av_add]
        refine av_le fun w => ?_
        by_cases i : A.A x w
        · linarith [ind_yes i,ind_nn (R.lost y z x w),ind_one (N_xy A w y ∧ N_xy A w z ∧ I3Prop G w y z),
            ind_nn (R.C_x x y w)]
        by_cases j : R.C_x x y w
        · linarith [ind_yes j,ind_nn (R.lost y z x w),ind_one (N_xy A w y ∧ N_xy A w z ∧ I3Prop G w y z),
            ind_nn (A.A x w)]
        rw [ind_no i,ind_no j,add_zero,add_zero]
        exact ind_mono fun h => ⟨⟨n,i,j⟩,fun k => k.2.2.2 h.2.2⟩
      linarith only [v]
    · have v : ind (R.cross x y z) + ind (N_xy A x y ∧ A.A x z) = 1 := by
        by_cases l : A.A x z <;> simp [cross,n,c]; all_goals simp [N_xy,l]
      rw [ind_no c,zero_mul,zero_add,v,R.no_c n c,u_eq]
      exact le_of_eq (by ring)
  have k := av_le step
  simp only [av_add,av_right] at k
  change R.c y z * R.eta y z + R.d y z + j A y z ≤ R.loss y z + _ at k
  linarith only [k,congrArg (fun u => u * R.eta y z) (R.cdj y z)]

theorem large_loss (ht : 32 ≤ t) (cut : ∀ x, h_x A x < 0.00945)
    {y z : V} (ha : Threshold G A) (a : A.A y z) :
    (1-0.00945)*R.eta y z - (0.00945+1/32) + (1-R.eta y z)*(R.d y z+j A y z) ≤
      R.loss y z + 0.003 + R.varPair y/0.012 := by
  have b := av_le fun x =>
    show ind (N_xy A x y)*(h_x A x+R.s_xy x y) ≤
        (0.00945+1/32+0.003) + ind (N_xy A x y)*R.e x y ^ 2/0.012 by
      by_cases n : N_xy A x y
      · rw [ind_yes n,one_mul,one_mul]
        have p := (mul_le_of_le_one_right (a_range ht).1.le (u_le A x)).trans (a_range ht).2
        have k := sq_nonneg (R.e x y - 0.006)
        unfold e at k ⊢
        rw [show (0.012 : ℝ) = 3/250 by norm_num, div_div_eq_mul_div]
        linarith only [p,k,cut x]
      · norm_num [n]
  rw [av_add,av_const,av_div] at b
  unfold varPair
  linarith only [b,R.eq_10 y z,mul_le_mul_of_nonneg_right (cut y).le (R.eta_bounds ha a).1]

theorem pair_loss (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A)
    (y z : V) (a : A.A y z) :
    R.target y z ≤ R.loss y z + R.epsPair y + R.varPair y / 0.012 := by
  have en : 0 ≤ R.epsPair y := av_nn fun _ => mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _)
  have vn : 0 ≤ R.varPair y := av_nn fun _ => mul_nonneg (ind_nn _) (sq_nonneg _)
  rcases le_or_gt (R.eta y z) 0.65 with h|h
  · exact (R.small_loss ht hd ha a h).trans (le_add_of_nonneg_right (by positivity))
  have upper := (R.eta_bounds ha a).2
  have dn : 0 ≤ R.d y z := av_nn fun _ => ind_nn _
  have jn : 0 ≤ j A y z := av_nn fun _ => ind_nn _
  have bn : 0 ≤ R.beta y z := av_nn fun _ => ind_nn _
  have k := R.large_loss ht (hx_lt_H R ht hd ha) ha a
  have q : 0.0437 ≤ (1-R.eta y z-0.0658)*R.d y z + 0.172*R.beta y z - 0.02275*R.eta y z := by
    rcases le_total (1-R.eta y z-0.0658) 0.172 with i|i
    · linarith only [mul_le_mul_of_nonneg_right i bn,upper,
        mul_le_mul_of_nonneg_left (R.eta_le y z)
          (show 0 ≤ 1-R.eta y z-0.0658 by linarith),
        mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr upper)]
    · linarith only [mul_le_mul_of_nonneg_right i dn,h,R.eta_le y z]
  unfold target
  linarith only [q,k,en,mul_le_mul_of_nonneg_right upper jn]

omit [Nonempty V] in
theorem e_sq (sz : ∀ x y, N_xy A x y → R.s_xy x y ≤ 0.0755) (x : V) :
    (ℰ y, ind (N_xy A x y)*R.e x y^2) ≤ 0.0755 * R.v_x x := by
  unfold e
  rw [R.part_sum x (fun s => (s - aParam t * u_x A x)^2),u_mass,v_x,vMass,mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hi : ∃ y, R.part_x x y = some i
  · obtain ⟨y,hy⟩ := hi
    rw [← R.part_eq hy]
    exact sz x y ((R.supp_iff x y).mp ⟨i,hy⟩)
  · have h : (univ.filter fun y => R.part_x x y = some i) = ∅ := by
      ext y
      simp [show ¬R.part_x x y = some i from fun e => hi ⟨y,e⟩]
    norm_num [partMass,uMass,h]

theorem loss_bound (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    1.0133*R.alpha + 0.0658*D_err R + 0.1394*L_err A - 0.172*R.bA -
      0.00945*p_err R - 0.060*R.v ≤ R.totalLoss := by
  have cut := hx_lt_H R ht hd ha
  have k := av_le fun y => av_le fun z =>
    show ind (A.A y z) * R.target y z ≤ ind (A.A y z) * R.loss y z +
        ind (A.A y z) * (R.epsPair y + R.varPair y / 0.012) by
      by_cases a : A.A y z
      · rw [ind_yes a,one_mul,one_mul,one_mul,← add_assoc]; exact R.pair_loss ht hd ha y z a
      · simp [a]
  have b : (ℰ y, ℰ z, ind (A.A y z) * (R.epsPair y + R.varPair y/0.012)) ≤
      0.00945 * (av R.epsPair + av R.varPair/0.012) := by
    rw [← av_div,← av_add,← av_left]
    refine av_le fun y => ?_
    rw [av_right]
    exact mul_le_mul_of_nonneg_right (cut y).le (add_nonneg
      (av_nn fun _ => mul_nonneg (ind_nn _) (av_nn fun _ => ind_nn _))
      (div_nonneg (av_nn fun _ => mul_nonneg (ind_nn _) (sq_nonneg _)) (by norm_num)))
  have l : av R.epsPair ≤ p_err R := by
    refine le_trans ?_ R.bp
    have e : R.b = ℰ y, ℰ w, R.beta y w := rotate _
    rw [e]
    exact av_le fun y => av_le fun w => mul_le_of_le_one_left (av_nn fun _ => ind_nn _) (ind_one _)
  have v : av R.varPair ≤ 0.0755*R.v := by
    unfold varPair v
    rw [av_comm,← av_left]
    exact av_le (R.e_sq (sxy_le_S R ht hd ha))
  have vn := av_nn R.vx_nn
  have t0 : (ℰ y, ℰ z, ind (A.A y z)*R.target y z) =
      1.0133*R.alpha + 0.0658*D_err R + 0.1394*L_err A - 0.172*R.bA := by
    obtain ⟨e,d,j,b⟩ := R.pair_means
    rw [← e,← d,← j,← b]
    simp only [← av_add,← av_left,← av_sub]
    exact av_eq fun y => av_eq fun z => by unfold target; ring
  simp only [av_add] at k
  change 0 ≤ R.v at vn
  unfold totalLoss
  rw [show (0.012 : ℝ) = 3/250 by norm_num, div_div_eq_mul_div] at b
  rw [show (0.012 : ℝ) = 3/250 by norm_num] at k
  linarith only [k,t0,b,l,v,vn]
end ResPartition

/-! ### Variance cancellation

Expand T in the two correction terms before estimating. This lets us
use 2ab ≤ a²+b² on A directly, including when the variance vanishes.
-/
def ubar (A : ExceptionalLabels V) := 1-hbar A
def corr (A : ExceptionalLabels V) (y : V) := h_x A y * (weight A y^2-1)
def kernel (A : ExceptionalLabels V) (t : ℕ) (x y : V) :=
  h_x A y * weight A y^2 + 0.53*lam t*u_x A x*g A y

theorem ug (A : ExceptionalLabels V) (x : V) : u_x A x = ubar A - g A x := by
  rw [u_eq,g,ubar]; ring
theorem g_mean (A : ExceptionalLabels V) : av (g A) = 0 := by
  unfold g
  rw [av_sub,av_const,hbar,sub_self]
theorem hg_mean (A : ExceptionalLabels V) : (ℰ x, h_x A x*g A x) = sigma2 A := by
  have h (x) : h_x A x*g A x = g A x^2+hbar A*g A x := by unfold g; ring
  simp only [h,av_add,av_left,g_mean,mul_zero,add_zero,sigma2]

omit [Nonempty V] in
theorem sig_nn (A : ExceptionalLabels V) : 0 ≤ sigma2 A := av_nn fun _ => sq_nonneg _

theorem bias (A : ExceptionalLabels V) :
    (ℰ x, ℰ y, ind (N_xy A x y)*h_x A y*u_x A x) - (ℰ x, h_x A x*u_x A x^2) ≤ sigma2 A := by
  have e : (ℰ x, ℰ y, ind (N_xy A x y)*h_x A x*u_x A x) = ℰ x, h_x A x*u_x A x^2 := by
    refine av_eq fun x => ?_
    rw [av_right,av_right]
    change u_x A x * _ * _ = _
    ring
  have s := av_comm (fun x y => ind (N_xy A x y)*h_x A y*u_x A x)
  have s' := av_comm (fun x y => ind (N_xy A x y)*h_x A x*u_x A x)
  have k := av_le fun x => av_le fun y =>
    show ind (N_xy A x y)*h_x A y*u_x A x + ind (N_xy A y x)*h_x A x*u_x A y -
      ind (N_xy A x y)*h_x A x*u_x A x - ind (N_xy A y x)*h_x A y*u_x A y ≤
      g A y^2 + g A x^2 - 2*g A x*g A y by
        have l := mul_le_of_le_one_left (sq_nonneg (h_x A y-h_x A x)) (ind_one (N_xy A x y))
        rw [N_symm A y x,u_eq,u_eq]
        unfold g
        linarith only [l]
  simp only [av_add,av_sub,av_left (2*g A _),av_const,g_mean,mul_zero] at k
  unfold sigma2
  linarith only [e,s,s',k]

omit [Nonempty V] in
theorem wedge_sq (cut : ∀ x, h_x A x < 0.00945) :
    (ℰ x, ℰ y, ind (A.A x y)*(g A x^2+g A y^2)) ≤ 2*0.00945*sigma2 A := by
  have h : (ℰ x, ℰ y, ind (A.A x y)*g A x^2) ≤ 0.00945*sigma2 A := by
    unfold sigma2
    rw [← av_left]
    refine av_le fun x => ?_
    rw [av_right]
    exact mul_le_mul_of_nonneg_right (cut x).le (sq_nonneg _)
  have e : (ℰ x, ℰ y, ind (A.A x y)*g A y^2) = ℰ x, ℰ y, ind (A.A x y)*g A x^2 := by
    rw [av_comm]
    exact av_eq fun x => av_eq fun y => by rw [A.symm]
  simp only [mul_add,av_add]
  linarith only [h,e]

def corrMax : ℝ := 0.00945*(1.06+0.2809*0.00945)

theorem corr_abs (cut : ∀ x, h_x A x < 0.00945) (y : V) :
    |corr A y| ≤ corrMax*|g A y| := by
  have e : corr A y = h_x A y*(-1.06+0.2809*g A y)*g A y := by unfold corr weight; ring
  rw [e,abs_mul,abs_mul,abs_of_nonneg (h_nn ..)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine mul_le_mul (cut y).le (abs_le.mpr ?_) (abs_nonneg _) (by norm_num)
  obtain ⟨a,b⟩ := abs_le.mp (g_abs cut y)
  constructor <;> linarith

theorem corr_mean (cut : ∀ x, h_x A x < 0.00945) :
    av (corr A) ≤ -(1.06-0.2809*0.00945)*sigma2 A := by
  have h := av_le fun y =>
    show corr A y ≤ -1.06*(h_x A y*g A y) + (0.2809*0.00945)*g A y^2 by
      unfold corr weight
      linarith only [mul_le_mul_of_nonneg_right (cut y).le (sq_nonneg (g A y))]
  rw [av_add,av_left,av_left,hg_mean] at h
  unfold sigma2 at *
  linarith only [h]

theorem corr_bias (cut : ∀ x, h_x A x < 0.00945) :
    (ℰ x, ℰ y, ind (N_xy A x y)*corr A y*u_x A x) ≤ -1.027319105964384475*sigma2 A := by
  have u : 1-0.00945 ≤ ubar A ∧ ubar A ≤ 1 := by
    unfold ubar
    obtain ⟨a,b⟩ := mean_range cut
    constructor <;> linarith
  have h (x y : V) :
      ind (N_xy A x y)*corr A y*u_x A x =
      ind (N_xy A x y)*(ubar A*corr A y) - g A x*corr A y +
        ind (A.A x y)*(g A x*corr A y) := by
    rw [ug]
    by_cases a : A.A x y <;> simp [N_xy,a]
    ring
  have c : 0 ≤ corrMax := by unfold corrMax; norm_num
  have first : (ℰ x, ℰ y, ind (N_xy A x y)*(ubar A*corr A y)) ≤
      ubar A^2 * av (corr A) + corrMax*sigma2 A := by
    rw [av_comm]
    unfold sigma2
    rw [← av_left,← av_left,← av_add]
    refine av_le fun y => ?_
    rw [av_right]
    have e : (ℰ x, ind (N_xy A x y)) = u_x A y := av_eq fun x => by rw [N_symm]
    rw [e,ug]
    have b : |ubar A*g A y*corr A y| ≤ corrMax*g A y^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ ubar A by linarith)]
      refine (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) u.2)
        (corr_abs cut y) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
      rw [mul_left_comm,← sq,sq_abs]
    linarith only [(abs_le.mp b).1]
  have second := av_le fun x => av_le fun y =>
    show ind (A.A x y)*(g A x*corr A y) ≤
        (corrMax/2) * (ind (A.A x y)*(g A x^2+g A y^2)) by
      rw [mul_left_comm (corrMax/2)]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (ind_nn _)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (corr_abs cut y) (abs_nonneg _)).trans ?_
      have b : 2 * |g A x| * |g A y| ≤ g A x^2+g A y^2 := by
        nlinarith [sq_abs (g A x),sq_abs (g A y),sq_nonneg (|g A x| - |g A y|)]
      linarith only [mul_le_mul_of_nonneg_left b c]
  simp only [av_left (corrMax/2)] at second
  have third := mul_le_mul_of_nonneg_left (wedge_sq cut) (div_nonneg c (by norm_num : (0:ℝ) ≤ 2))
  have e : (ℰ x, ℰ y, g A x*corr A y) = 0 := by rw [av_comm]; simp only [av_right,g_mean,zero_mul,av_const]
  simp only [h,av_add,av_sub,e]
  have z := mul_le_mul_of_nonneg_left (corr_mean cut) (sq_nonneg (ubar A))
  have k := mul_le_mul_of_nonneg_right (show (1-0.00945)^2 ≤ ubar A^2 by nlinarith [u.1]) (sig_nn A)
  unfold corrMax at first second third
  linarith only [first,second,third,z,k]

theorem signed_correction (cut : ∀ x, h_x A x < 0.00945) :
    (ℰ x, ℰ y, ind (N_xy A x y)*g A y*u_x A x^2) ≤ 0 := by
  have u : 1-0.00945 ≤ ubar A ∧ ubar A ≤ 1 := by
    unfold ubar
    obtain ⟨a,b⟩ := mean_range cut
    constructor <;> linarith
  have b := av_le fun x => av_le fun y =>
    show ind (N_xy A x y)*g A y*u_x A x^2 ≤ g A y*u_x A x^2 -
        ind (A.A x y)*g A y*ubar A^2 + ind (A.A x y)*(g A x^2+g A y^2) by
      by_cases a : A.A x y
      · simp only [ind_yes a,ind_no (show ¬N_xy A x y from fun n => n a),zero_mul,one_mul]
        have s : 0 ≤ ubar A + u_x A x := by linarith [u.1,u_nn A x]
        have k : ubar A + u_x A x ≤ 2 := by linarith [u.2,u_le A x]
        have l := mul_le_mul_of_nonneg_left (show 2*g A x*g A y ≤ g A x^2+g A y^2 by
          nlinarith [sq_nonneg (g A x-g A y)]) s
        have d := mul_le_mul_of_nonneg_right k (add_nonneg (sq_nonneg (g A x)) (sq_nonneg (g A y)))
        rw [ug] at l d ⊢
        linarith only [l,d]
      · simp [N_xy,a]
  have e : (ℰ x, ℰ y, ind (A.A x y)*g A y) = sigma2 A := by
    rw [av_comm,← hg_mean]
    exact av_eq fun y => by simp only [av_right,A.symm _ y,h_x]
  have h : (ℰ x, ℰ y, g A y*u_x A x^2) = 0 := by simp only [av_right,g_mean,zero_mul,av_const]
  simp only [av_add,av_sub,av_right _ (ubar A^2)] at b
  linarith only [b,h,wedge_sq cut,sig_nn A,
    mul_le_mul_of_nonneg_right (show (1-0.00945)^2 ≤ ubar A^2 by nlinarith [u.1]) (sig_nn A),
    congrArg (fun s => s * ubar A^2) e]

theorem kernel_main (ht : 32 ≤ t) (cut : ∀ x, h_x A x < 0.00945) :
    (ℰ x, ℰ y, ind (N_xy A x y)*kernel A t x y*u_x A x) ≤ ℰ x, h_x A x*u_x A x^2 := by
  have e (x y : V) : ind (N_xy A x y)*kernel A t x y*u_x A x =
      ind (N_xy A x y)*h_x A y*u_x A x + ind (N_xy A x y)*corr A y*u_x A x +
        (0.53*lam t)*(ind (N_xy A x y)*g A y*u_x A x^2) := by
    unfold kernel corr
    ring
  simp only [e,av_add,av_left (0.53*lam t)]
  linarith only [bias A,corr_bias cut,sig_nn A,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.53) (lam_bounds ht).1)
      (signed_correction cut)]

theorem kernel_dev (ht : 32 ≤ t) (cut : ∀ x, h_x A x < 0.00945) (x y : V) :
    (hbar A - kernel A t x y)^2 ≤ 1.0011^2 * g A y ^ 2 := by
  let r := 1-1.06*h_x A y+0.2809*h_x A y*g A y+0.53*lam t*u_x A x
  have e : hbar A - kernel A t x y = -(r*g A y) := by
    unfold kernel weight r g; ring
  obtain ⟨a,b⟩ := abs_le.mp (g_abs cut y)
  obtain ⟨l,k⟩ := lam_bounds ht
  have hn := h_nn A y
  have p : 0 ≤ r := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left a hn,cut y,mul_nonneg l (u_nn A x)]
  have q : r ≤ 1.0011 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left b hn,hn,mul_le_of_le_one_right l (u_le A x),k]
  rw [e,neg_sq,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [p,q]) (sq_nonneg _)

namespace ResPartition

def F := ℰ x, ℰ y, ind (N_xy A x y)*kernel A t x y*(u_x A x-R.s_xy x y)

omit [Nonempty V] in
theorem F_eq : R.F = R.mainWeight + 0.53*lam t*(ℰ x, u_x A x*R.biasTerm x) := by
  unfold F mainWeight biasTerm
  simp only [← av_left,← av_add]
  exact av_eq fun x => av_eq fun y => by unfold kernel; ring

theorem kernel_bound (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    R.F ≤ (1-aParam t)*(ℰ x, h_x A x*u_x A x^2) +
      1.0011 * Real.sqrt (0.0755*R.v*sigma2 A) := by
  have cut := hx_lt_H R ht hd ha
  let f := fun x y => ind (N_xy A x y)*R.e x y
  let k := fun x y => hbar A - kernel A t x y
  have b : (ℰ x, ℰ y, f x y^2) ≤ 0.0755*R.v := by
    unfold f v
    simp only [mul_pow,ind_sq]
    rw [← av_left]
    exact av_le (R.e_sq (sxy_le_S R ht hd ha))
  have c := av_le fun x => av_le fun y => kernel_dev ht cut x y
  simp only [av_left,av_const] at c
  have vn : 0 ≤ R.v := av_nn R.vx_nn
  have sn := sig_nn A
  have d : (ℰ x, ℰ y, f x y*k x y) ≤ 1.0011 * Real.sqrt (0.0755*R.v*sigma2 A) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine (av_cs2 f k).trans ((mul_le_mul b c
      (av_nn fun _ => av_nn fun _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    unfold sigma2
    ring
  have e (x y : V) : ind (N_xy A x y)*kernel A t x y*(u_x A x-R.s_xy x y) =
      (1-aParam t)*(ind (N_xy A x y)*kernel A t x y*u_x A x) +
      f x y*k x y - hbar A*(ind (N_xy A x y)*R.e x y) := by
    unfold f k ResPartition.e; ring
  have a := (a_range ht).2
  unfold F
  simp only [e,av_add,av_sub,av_left (1-aParam t),av_left (hbar A),R.e_mean]
  have hn := mul_nonneg (mean_range cut).1 vn
  unfold v at hn
  linarith only [d,hn,mul_le_mul_of_nonneg_left (kernel_main ht cut)
    (show 0 ≤ 1-aParam t by linarith)]
end ResPartition

/-! ### Closure with the signed term retained -/

def moment (A : ExceptionalLabels V) (t : ℕ) :=
  ℰ x, u_x A x*(h_x A x-hStar t)^2

omit [Nonempty V] in
theorem moment_nn (A : ExceptionalLabels V) (t : ℕ) : 0 ≤ moment A t :=
  av_nn fun x => mul_nonneg (u_nn A x) (sq_nonneg _)

theorem star_id (ht : 32 ≤ t) : kParam t*hStar t = aParam t^2 ∧
    kParam t*(1-hStar t) = 1-aParam t := by
  have hp : 0 < kParam t := by linarith [k_min ht]
  rw [hStar_eq_a2_div_k (by omega),mul_div_cancel₀ _ hp.ne',mul_sub,
    mul_div_cancel₀ _ hp.ne',kParam]
  constructor <;> ring

theorem moment_eq (A : ExceptionalLabels V) (ht : 32 ≤ t) :
    (1-aParam t)*(ℰ x, h_x A x*u_x A x^2) - aParam t^2*(ℰ x, u_x A x^3) =
      signedMean A t - kParam t * moment A t := by
  unfold signedMean moment
  simp only [← av_left,← av_sub]
  refine av_eq fun x => ?_
  have e : (1-aParam t)*h_x A x-aParam t^2*u_x A x = kParam t*(h_x A x-hStar t) := by
    rw [u_eq,mul_sub (kParam t), (star_id ht).1,kParam]
    ring
  have f : u_x A x = (1-hStar t)-(h_x A x-hStar t) := by rw [u_eq]; ring
  calc
    _ = ((1-aParam t)*h_x A x-aParam t^2*u_x A x)*u_x A x^2 := by ring
    _ = kParam t*(1-hStar t)*(u_x A x*(h_x A x-hStar t)) -
          kParam t*(u_x A x*(h_x A x-hStar t)^2) := by rw [e,f]; ring
    _ = _ := by rw [(star_id ht).2]

theorem young_bound (ht : 32 ≤ t) (cut : ∀ x, h_x A x < 0.00945) :
    1.0011*Real.sqrt (0.0755*R.v*sigma2 A) ≤
      0.98*kParam t*moment A t + 0.021*R.v := by
  have b : sigma2 A ≤ ℰ x, (h_x A x-hStar t)^2 := by
    have h (x : V) : (h_x A x-hStar t)^2 =
        g A x^2 + (2*(hbar A-hStar t))*g A x + (hbar A-hStar t)^2 := by unfold g; ring
    simp only [h,av_add,av_left,g_mean,mul_zero,add_zero,av_const,sigma2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have c : (1-0.00945)*sigma2 A ≤ moment A t := by
    refine (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 1-0.00945)).trans ?_
    rw [← av_left]
    exact av_le fun x => mul_le_mul_of_nonneg_right (by rw [u_eq]; linarith [cut x]) (sq_nonneg _)
  have v : 0 ≤ R.v := av_nn R.vx_nn
  have s := sig_nn A
  have m := moment_nn A t
  have k := k_min ht
  have p : 0 < kParam t := by linarith
  have h := mul_le_mul k c (by positivity) p.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (0.98*kParam t*moment A t - 0.021*R.v),
    mul_le_mul_of_nonneg_right h v,mul_nonneg v s]

/-- (C1), with the two negative remainder coefficients evaluated exactly. -/
theorem balance_C1 (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    0 ≤ signedMean A t - 0.02*kParam t*moment A t +
      (lam t*F₀-1.003167)*R.alpha - 0.065142*D_err R - 0.138006*L_err A +
      (1.0101*0.44893+0.99*0.00945+2*lam t*F₀)*p_err R -
      0.00394335*R.v - 0.002103666*R.bA := by
  have c := hx_lt_H R ht hd ha
  linarith only [R.weighted_lower ht c,R.P_split (weight A),eq_Q_sharp R ht hd ha,
    R.exceptional_upper c,R.loss_bound ht hd ha,R.F_eq,R.kernel_bound ht hd ha,
    young_bound R ht c,moment_eq A ht]

theorem balance_rounded (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    0.02*kParam t*moment A t + (1+hStar t)*R.alpha + 0.065142*D_err R +
      0.138006*L_err A ≤ signedMean A t + 0.466974193*p_err R := by
  have h := (star_range ht).2
  have l := (lam_bounds ht).2
  have a : 0 ≤ R.alpha := av_nn R.alpha_nn
  have v : 0 ≤ R.v := av_nn R.vx_nn
  have b : 0 ≤ R.bA := av_nn fun _ => av_nn fun _ => av_nn fun _ => ind_nn _
  have c := balance_C1 R ht hd ha
  unfold F₀ at c
  linarith only [c,v,b,a,R.p_nn,mul_le_mul_of_nonneg_right l a,
    mul_le_mul_of_nonneg_right h a,mul_le_mul_of_nonneg_right l R.p_nn]

/-- Use C1 before the substitution of the upper bound on the signed mean. -/
theorem signed_mean (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    hStar t - p_err R ≤ av (h_x A) := by
  obtain ⟨h,k⟩ := star_range ht
  have a := (a_range ht).2
  have p : 0 < 1-aParam t := by linarith
  have q : 0.466974193 ≤ (1-aParam t)*(1-hStar t) := by
    linarith only [mul_le_mul (show 1-1/32 ≤ 1-aParam t by linarith)
      (show 1-1/993 ≤ 1-hStar t by linarith) (by norm_num) p.le]
  have an : 0 ≤ R.alpha := av_nn R.alpha_nn
  have mn := mul_nonneg (show 0 ≤ kParam t by linarith [k_min ht]) (moment_nn A t)
  have z : 0 ≤ signedMean A t + 0.466974193*p_err R := by
    linarith only [balance_rounded R ht hd ha,mn,R.D_nn,L_nn A,an,mul_nonneg h an]
  have m : signedMean A t ≤ (1-aParam t)*(1-hStar t)*(av (h_x A)-hStar t) := by
    unfold signedMean
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    have b := av_le fun x => show u_x A x*(h_x A x-hStar t) ≤
        (1-hStar t)*(h_x A x-hStar t) by
      rw [u_eq]
      linarith only [sq_nonneg (h_x A x-hStar t)]
    rwa [av_left,av_sub,av_const] at b
  apply le_of_mul_le_mul_left _ (show 0 < (1-aParam t)*(1-hStar t) by linarith)
  linarith only [m,z,mul_le_mul_of_nonneg_right q R.p_nn]

theorem stability_bound (ht : 32 ≤ t) (hd : Dense G t) (ha : Threshold G A) :
    0.00006 * D_err R + 0.00045 * p_err R + 0.02 * kParam t * moment A t ≤
      stabError G A t := by
  obtain ⟨h,k⟩ := star_range ht
  have step : 0.02*kParam t*moment A t + 0.065142*D_err R +
      (0.5-0.466974193)*p_err R ≤ stabError G A t + 2.865024*L_err A := by
    linarith only [balance_rounded R ht hd ha,mean_bound R ht ha,
      mul_nonneg h R.p_nn,mul_le_mul_of_nonneg_right k (L_nn A),L_nn A]
  linarith only [step,wedge_bound R ha (hx_lt_H R ht hd ha),R.p_nn,R.D_nn]

/-- Lemma 2, for any choice of the residual greedy partitions.
The threshold assumptions are intentionally non-strict and overlap. -/
theorem lemma_2_quantitative_stability (ht : 32 ≤ t)
    (hd : ∀ x, 1 - aParam t - dx G x ≤ 2 * aParam t ^ 2 + 1 / 10^7)
    (lo : ∀ x y, A.A x y → 1394 / 10000 ≤ qxy G x y)
    (hi : ∀ x y, ¬A.A x y → qxy G x y ≤ 13941 / 100000) :
    (∀ x, h_x A x < 945 / 100000) ∧
    hStar t - p_err R ≤ av (h_x A) ∧
    0.00006 * D_err R + 0.00045 * p_err R +
        0.02 * kParam t * (ℰ x, u_x A x * (h_x A x - hStar t)^2) ≤
      (1 + hStar t) / 2 * ((piDaisy 3 t - dbar G) -
        (piDaisy 3 t - rhoStar t) * (1 - (ℰ x, h_x A x^2))) := by
  have ha : Threshold G A := ⟨fun x y e => by linarith only [lo x y e],
    fun x y e => by linarith only [hi x y e]⟩
  exact ⟨fun x => by linarith only [hx_lt_H R ht hd ha x],
    signed_mean R ht hd ha, stability_bound R ht hd ha⟩

/-- One-call form for a graph or a pruned link with frozen labels. The
returned partition supports all error terms and the wedge estimate. -/
theorem stability_and_wedge (ht : 32 ≤ t) (hG : IsDaisyFree 3 t G)
    (hd : Dense G t) (ha : Threshold G A) :
    ∃ r : ResPartition G A t, (∀ x, h_x A x < 0.00945) ∧
      hStar t - p_err r ≤ av (h_x A) ∧
      0.00006*D_err r + 0.00045*p_err r + 0.02*kParam t*moment A t ≤ stabError G A t ∧
      0.83224*L_err A ≤ 2*0.00945*D_err r + 0.00945*p_err r := by
  let r := residual (show 2 ≤ t by omega) hG A
  have cut := hx_lt_H r ht hd ha
  exact ⟨r,cut,signed_mean r ht hd ha,stability_bound r ht hd ha,wedge_bound r ha cut⟩

/-! ### Extremal graphs and the limit -/

def thresholdLabels (G : RGraph 3 V) : ExceptionalLabels V where
  A x y := decide (0.139405 ≤ qxy G x y)
  symm x y := by rw [qxy_symm]

omit [Nonempty V] in
theorem threshold_valid (G : RGraph 3 V) : Threshold G (thresholdLabels G) := by
  constructor
  · intro x y h
    simp [thresholdLabels] at h
    linarith
  · intro x y h
    simp [N_xy,thresholdLabels] at h
    linarith

theorem finite_gap (ht : 32 ≤ t) (hG : IsDaisyFree 3 t G) (hd : Dense G t)
    (hp : rhoStar t < piDaisy 3 t) :
    (piDaisy 3 t-rhoStar t)/2 ≤ piDaisy 3 t-dbar G := by
  let A := thresholdLabels G
  let r := residual (show 2 ≤ t by omega) hG A
  have h : Threshold G A := threshold_valid G
  obtain ⟨c,_,b⟩ := lemma_2_quantitative_stability r ht hd
    (fun x y e => by linarith only [h.lo x y e]) (fun x y e => by linarith only [h.hi x y e])
  have m := mul_nonneg (show 0 ≤ kParam t by linarith [k_min ht]) (moment_nn A t)
  have e : 0 ≤ stabError G A t := by
    change _ + _ + _ * moment A t ≤ stabError G A t at b
    linarith only [b,r.D_nn,r.p_nn,m]
  have j : J A ≤ 1/2 := by
    refine (av_le fun x => show h_x A x ^ 2 ≤ 1/2 by
      nlinarith [c x,h_nn A x]).trans_eq (av_const _)
  unfold stabError at e
  have k := nonneg_of_mul_nonneg_right e (show 0 < (1+hStar t)/2 by linarith [(star_range ht).1])
  linarith only [k,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr hp.le)]

/-- Theorem A, upper bounds. Cloning makes the finite estimate applicable
at every vertex of all sufficiently large maximizers. -/
theorem theorem_A_upper (ht : 32 ≤ t) :
    piLink t ≤ piDaisy 3 t ∧ piDaisy 3 t ≤ rhoStar t := by
  have ht' : 2 ≤ t := by omega
  refine ⟨piLink_le_piDaisy3 ht',?_⟩
  by_contra! hp
  have pos : 0 < (piDaisy 3 t-rhoStar t)/2 := by linarith
  have lim := tendsto_ordered_extremal 3 ht'
  have close := lim.eventually (lt_mem_nhds
    (show piDaisy 3 t - (piDaisy 3 t-rhoStar t)/2 < piDaisy 3 t by linarith))
  have small := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/10^7 by norm_num))
  obtain ⟨n,hn,hc,hs⟩ := ((eventually_ge_atTop 2).and (close.and small)).exists
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨G,hG,hmax⟩ := exists_exDaisy 3 n ht'
  have b : piDaisy 3 t - (piDaisy 3 t-rhoStar t)/2 < dbar G := by
    rw [dbar_eq_ordered_density,hmax,Fintype.card_fin]
    rw [show Nat.factorial 3 = 6 by decide] at hc
    norm_num only [Nat.cast_ofNat] at hc
    exact hc
  have hd : Dense G t := by
    intro x
    have hx := (abs_le.mp (cloning_dx_sub_dbar_le ht' hn hG hmax x)).1
    change 2 / (n : ℝ) < 1/10^7 at hs
    linarith only [hs,hx,b,hp,one_sub_a_sub_rhoStar_lt_two_a2 (show 3 ≤ t by omega)]
  linarith only [finite_gap ht hG hd hp,b]

end Daisies
end
end
