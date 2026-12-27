module

public import Daisies.Defs
public import Daisies.Constructions
public import Daisies.Stability

/-!
# Quantitative separation in higher uniformities

Section 5. The restricted links are indexed by injections into the original vertex
set. Only the parts and survival tests depend on that choice of coordinates.
All six-vertex averages are taken on the original space, with replacement.
-/

@[expose] public section
noncomputable section
namespace Daisies
open Finset Filter Topology
open scoped Classical

namespace Separation

set_option maxHeartbeats 1200000

local notation3 "ℰ " (...) ", " r:(scoped f => av f) => r

variable {t m n : ℕ}

def ξ (t : ℕ) : ℝ := 1 / 10^10 * aParam t ^ 3
def β₀ (t : ℕ) : ℝ := 0.002 * aParam t ^ 3
def ε : ℝ := 1 / 10^7

theorem small (ht : 32 ≤ t) :
    0 < ξ t ∧ β₀ t ≤ 1 / 16384000 ∧ 2 * ξ t / ε = β₀ t := by
  obtain ⟨a,b⟩ := a_range ht
  unfold ξ β₀ ε
  exact ⟨by positivity, by linarith only [pow_le_pow_left₀ a.le b 3], by ring⟩

/-- (14). The cloning estimate here incorporates the degree spread and averaging. -/
theorem extremal_links (ht : 32 ≤ t) (hp : rhoStar t - ξ t < piDaisy 4 t) :
    ∃ n ≥ 60000000, ∃ H : RGraph 4 (Fin n), IsDaisyFree 4 t H ∧
      H.edges.card = exDaisy 4 t n ∧
      ∀ i, 0 ≤ rhoStar t - dbar (vertexLink4 H i) ∧
        rhoStar t - dbar (vertexLink4 H i) ≤ ξ t := by
  have ht' : 2 ≤ t := by omega
  have lim := (tendsto_ordered_extremal 4 ht').sub
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  rw [sub_zero] at lim
  obtain ⟨n,hn,hc⟩ := ((eventually_ge_atTop 60000000).and
    (lim.eventually (lt_mem_nhds hp))).exists
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨H,hH,hm⟩ := exists_exDaisy 4 n ht'
  refine ⟨n,hn,H,hH,hm,fun i => ⟨sub_nonneg.mpr ?_,?_⟩⟩
  · rw [dbar_eq_ordered_density]
    exact (ordered_density_le_pi3 ht' (vertexLink4_daisyFree ht' hH i)).trans
      (theorem_A_upper ht).2
  · have low := (abs_le.mp (cloning_vertexLink4_le ht' (by omega) hH hm i)).1
    rw [orderedDensity4,Fintype.card_fin,hm] at low
    rw [show Nat.factorial 4 = 24 by decide] at hc
    norm_num only [Nat.cast_ofNat] at hc
    linarith only [low,hc]

/-! ### (15)–(16). Deletion with a potential budget -/

def Φ (t : ℕ) (G : RGraph 3 (Fin m)) : ℝ :=
  rhoStar t * (m : ℝ)^3 - 6 * G.edges.card

theorem potential_eq (G : RGraph 3 (Fin m)) (hm : 0 < m) :
    Φ t G = (rhoStar t - dbar G) * (m : ℝ)^3 := by
  rw [dbar_eq_ordered_density,Fintype.card_fin,sub_mul,div_mul_cancel₀ _ (by positivity)]
  rfl

theorem potential_drop (ht : 32 ≤ t) (G : RGraph 3 (Fin (m+1)))
    (hm : 30000000 ≤ m+1) (i : Fin (m+1)) (hi : dx G i < rhoStar t - ε) :
    2 * ε * ((m : ℝ)+1)^2 < Φ t G - Φ t (pullGraph G i.succAbove) := by
  have hcard : deg3 G i + (pullGraph G i.succAbove).edges.card = G.edges.card := by
    rw [← delete_card]
    exact card_filter_add_card_filter_not (fun e => i ∈ e)
  have cnt : (deg3 G i : ℝ) + (pullGraph G i.succAbove).edges.card = G.edges.card :=
    by exact_mod_cast hcard
  have h : (30000000 : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast hm
  have r : rhoStar t ≤ 1 := by
    have h' : (32 : ℝ) ≤ t := by exact_mod_cast ht
    rw [rhoStar_eq_frac (by omega),div_le_iff₀ (by nlinarith only [h'])]
    linarith only [h']
  rw [dx_eq_degree,Fintype.card_fin,Nat.cast_add,Nat.cast_one,div_lt_iff₀ (by positivity)] at hi
  have budget := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ (m : ℝ)+1)
  have loss := mul_nonneg (show 0 ≤ 3*((m : ℝ)+1)-1 by linarith only [h]) (sub_nonneg.mpr r)
  unfold Φ
  push_cast
  unfold ε at hi ⊢
  linarith only [hi,budget,loss,cnt]

/-- Each deletion so far has cost at least ε n²/2. Nonnegativity of Φ
keeps the number of deletions below β₀ n, including at the next step. -/
theorem prune_aux (ht : 32 ≤ t) (hn : 60000000 ≤ n)
    (G : RGraph 3 (Fin m)) (hg : IsDaisyFree 3 t G) (hm : 0 < m) (hmn_nat : m ≤ n)
    (budget : Φ t G + ((n : ℝ) - m) * (ε * (n : ℝ)^2 / 2) ≤ ξ t * (n : ℝ)^3) :
    ∃ k, 0 < k ∧ ∃ f : Fin k ↪ Fin m, ∃ K : RGraph 3 (Fin k),
      IsDaisyFree 3 t K ∧ (∀ x y z, I3 K x y z = I3 G (f x) (f y) (f z)) ∧
      ((n : ℝ) - k) ≤ β₀ t * n ∧ rhoStar t - dbar K < 2 * ξ t ∧ Dense K t := by
  induction m with
  | zero => omega
  | succ m ih =>
    have ht' : 2 ≤ t := by omega
    have np : (60000000 : ℝ) ≤ n := by exact_mod_cast hn
    have pos : (0 : ℝ) < n := by linarith only [np]
    have main : 0 ≤ Φ t G := by
      rw [potential_eq G hm]
      refine mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
      rw [dbar_eq_ordered_density]
      exact (ordered_density_le_pi3 ht' hg).trans (theorem_A_upper ht).2
    push_cast at budget
    obtain ⟨xp,b0,_⟩ := small ht
    have frac : (n : ℝ) - (m+1 : ℝ) ≤ β₀ t * n := by
      apply le_of_mul_le_mul_right _ (show 0 < ε * (n : ℝ)^2 / 2 by unfold ε; positivity)
      unfold ε ξ at budget
      unfold ε β₀
      linarith only [budget,main]
    have surv : 0.9 * (n : ℝ) ≤ (m : ℝ)+1 := by
      linarith only [frac,mul_le_mul_of_nonneg_right b0 pos.le,pos]
    by_cases stop : ∀ i, rhoStar t - ε ≤ dx G i
    · refine ⟨m+1,hm,Function.Embedding.refl _,G,hg,fun _ _ _ => rfl,?_,?_,?_⟩
      · push_cast
        exact frac
      · have hmn : 0 ≤ (n : ℝ) - (m+1 : ℝ) := by
          -- The current set never exceeds the original one.
          exact sub_nonneg.mpr (by exact_mod_cast hmn_nat)
        have b := mul_nonneg hmn (show 0 ≤ ε * (n : ℝ)^2 / 2 by unfold ε; positivity)
        have c := pow_le_pow_left₀ (by positivity) surv 3
        apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((m : ℝ)+1)^3)
        rw [potential_eq G hm] at budget
        push_cast at budget
        linarith only [budget,b,mul_le_mul_of_nonneg_left c xp.le,
          mul_pos xp (pow_pos pos 3)]
      · intro x
        have hx := stop x
        unfold ε at hx
        linarith only [hx,one_sub_a_sub_rhoStar_lt_two_a2 (show 3 ≤ t by omega)]
    push Not at stop
    obtain ⟨i,hi⟩ := stop
    have big : 30000000 ≤ m+1 := by
      exact_mod_cast (show (30000000 : ℝ) ≤ (m : ℝ)+1 by linarith only [np,surv])
    have drop := potential_drop ht G big i hi
    have cost := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)/2)
      (show (n : ℝ)/2 ≤ (m : ℝ)+1 by linarith only [np,surv]) 2
    have next : Φ t (pullGraph G i.succAbove) + ((n : ℝ) - m) *
        (ε * (n : ℝ)^2 / 2) ≤ ξ t * (n : ℝ)^3 := by
      unfold ε at budget drop ⊢
      linarith only [budget,drop,cost]
    obtain ⟨k,hk,f,K,hK,eq,hb,hd,hD⟩ := ih _ (pullGraph_daisyFree ht' hg i.succAbove)
      (by omega) (by omega) next
    refine ⟨k,hk,f.trans ⟨i.succAbove,Fin.succAbove_right_injective⟩,K,hK,?_,hb,hd,hD⟩
    intro x y z
    exact (eq x y z).trans (I3_pullGraph ..)

theorem prune (ht : 32 ≤ t) (hn : 60000000 ≤ n)
    (G : RGraph 3 (Fin n)) (hg : IsDaisyFree 3 t G) (hd : rhoStar t - dbar G ≤ ξ t) :
    ∃ k, 0 < k ∧ ∃ f : Fin k ↪ Fin n, ∃ K : RGraph 3 (Fin k),
      IsDaisyFree 3 t K ∧ (∀ x y z, I3 K x y z = I3 G (f x) (f y) (f z)) ∧
      ((n : ℝ) - k) ≤ β₀ t * n ∧ rhoStar t - dbar K < 2 * ξ t ∧ Dense K t := by
  apply prune_aux ht hn G hg (by omega) le_rfl
  rw [potential_eq G (by omega), sub_self,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

/-! ### Changing the sampling measure one coordinate at a time -/

section Average
variable {V : Type*} [Fintype V] [Nonempty V]

theorem av_cap {f : V → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : av f ≤ c :=
  (av_le h).trans_eq (av_const _)

theorem av_floor {f : V → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ av f :=
  (av_const c).symm.le.trans (av_le h)

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  by_cases h : p <;> simp [h]

theorem nonzero_mass {p : V → Prop} {i : V} (h : p i) :
    0 < ℰ j, ind (p j) :=
  div_pos (sum_pos' (fun _ _ => ind_nn _) ⟨i,mem_univ _,by rw [ind_yes h]; norm_num⟩)
    (by positivity)

variable [NeZero n] [NeZero m] (f : Fin m ↪ Fin n)
  (hb : (n : ℝ) - m ≤ β₀ t * n)
include hb

theorem restore_lower (g : Fin n → ℝ) (h₀ : ∀ i, 0 ≤ g i) (h₁ : ∀ i, g i ≤ 1) :
    av (fun i => g (f i)) - β₀ t ≤ av g := by
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  have hsum : ∑ i, g (f i) ≤ ∑ j, g j := by
    rw [← sum_image f.injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h₀ i
  have h := av_cap (fun i => h₁ (f i))
  have le : (m : ℝ) ≤ n := by
    exact_mod_cast (show m ≤ n by simpa using Fintype.card_le_of_injective f f.injective)
  have eq : av (fun i => g (f i)) * (m : ℝ) ≤ av g * (n : ℝ) := by
    simpa only [av,Fintype.card_fin,div_mul_cancel₀ _ (by positivity : (m : ℝ) ≠ 0),
      div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] using hsum
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < n)
  linarith only [eq,hb,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr le)]

theorem restore (g : Fin n → ℝ) (h₀ : ∀ i, 0 ≤ g i) (h₁ : ∀ i, g i ≤ 1) :
    |av g - av (fun i => g (f i))| ≤ β₀ t := by
  have low := restore_lower f hb g h₀ h₁
  have high := restore_lower f hb (fun i => 1-g i)
    (fun i => sub_nonneg.mpr (h₁ i)) (fun i => sub_le_self _ (h₀ i))
  simp only [av_sub,av_const] at high
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem restore_three (p : Fin n → Fin n → Fin n → Prop) :
    (ℰ i, ℰ j, ℰ k, ind (p i j k)) ≤
      (ℰ i, ℰ j, ℰ k, ind (p (f i) (f j) (f k))) + 3 * β₀ t := by
  have step (g : Fin n → ℝ) (h₀ : ∀ i, 0 ≤ g i) (h₁ : ∀ i, g i ≤ 1) :
      av g ≤ av (fun i => g (f i)) + β₀ t := by
    linarith only [(abs_le.mp (restore f hb g h₀ h₁)).2]
  have e := step (fun i => ℰ j, ℰ k, ind (p i j k))
    (fun _ => av_nn fun _ => av_nn fun _ => ind_nn _)
    (fun _ => av_cap fun _ => av_cap fun _ => ind_one _)
  have d := av_le fun i => step (fun j => ℰ k, ind (p (f i) j k))
    (fun _ => av_nn fun _ => ind_nn _) (fun _ => av_cap fun _ => ind_one _)
  have c := av_le fun i => av_le fun j => step (fun k => ind (p (f i) (f j) k))
    (fun _ => ind_nn _) (fun _ => ind_one _)
  simp only [av_add,av_const] at c d
  linarith only [c,d,e]

end Average

/-! ### Frozen labels -/

variable {V : Type*} [Fintype V] [DecidableEq V] (H : RGraph 4 V)

def Edge (i j k l : V) := I4 H i j k l = 1
def A (i j k : V) := 0.139405 ≤ qxy (vertexLink4 H i) j k
def h (i j : V) := ℰ k, ind (A H i j k)
def G (i : V) := ℰ j, h H i j
def μ := av (G H)

theorem frozen (i j k : V) : A H i j k ↔ 0.139405 ≤ ℰ l, M4 H i j k l := by
  simp only [A,M4,I4_eq_vertexLink4,qxy,M3,av]

theorem edge_ind (i j k l : V) : ind (Edge H i j k l) = I4 H i j k l := by
  rw [Edge,I4_eq_vertexLink4,i_iff,← i_ind]

theorem swap₁ (i j k l : V) : I4 H i j k l = I4 H j i k l := by
  simp only [I4,insert_comm i j,ne_comm,and_left_comm]

theorem swap₂ (i j k l : V) : I4 H i j k l = I4 H i k j l := by
  rw [I4_eq_vertexLink4,I4_eq_vertexLink4,I3_symm]

theorem A₁ (i j k : V) : A H i j k = A H j i k := by
  apply propext
  simp only [frozen,M4,swap₁ H i j]

theorem A₂ (i j k : V) : A H i j k = A H i k j := by
  rw [A,A,qxy_symm]

theorem Arot (i j k : V) : A H i j k = A H j k i := by
  rw [A₁,A₂ H j]

theorem normal [Nonempty V] {i j k : V} (hn : ¬ A H i j k) :
    1 - 0.139405 ≤ ℰ l, ind (Edge H i j k l) := by
  rw [frozen] at hn
  simp only [M4,av_sub,av_const] at hn
  simp only [edge_ind]
  linarith

def labels (i : V) (f : Fin m ↪ V) : ExceptionalLabels (Fin m) where
  A j k := decide (A H i (f j) (f k))
  symm j k := by rw [A₂]

@[simp] theorem label_iff (i : V) (f : Fin m ↪ V) (j k : Fin m) :
    (labels H i f).A j k = true ↔ A H i (f j) (f k) := by simp [labels]

theorem frozen_threshold [NeZero n] [NeZero m] (ht : 32 ≤ t)
    (H : RGraph 4 (Fin n)) (i : Fin n) (f : Fin m ↪ Fin n)
    (K : RGraph 3 (Fin m))
    (he : ∀ x y z, I3 K x y z = I3 (vertexLink4 H i) (f x) (f y) (f z))
    (hb : (n : ℝ) - m ≤ β₀ t * n) : Threshold K (labels H i f) := by
  have dist (j k : Fin m) :
      |qxy (vertexLink4 H i) (f j) (f k) - qxy K j k| ≤ β₀ t := by
    have aux := restore f hb (M3 (vertexLink4 H i) (f j) (f k))
      (fun x => by rw [m_ind]; exact ind_nn _) (fun x => by rw [m_ind]; exact ind_one _)
    simpa only [qxy,av,M3,he] using aux
  have b := (small ht).2.1
  constructor
  · intro j k ha
    rw [label_iff,A] at ha
    linarith only [ha,b,(abs_le.mp (dist j k)).2]
  · intro j k ha
    rw [N_xy,label_iff,A] at ha
    linarith only [ha,b,(abs_le.mp (dist j k)).1]

/-- (17), retaining both the signed mean and the pointwise cutoff. -/
theorem restricted [Nonempty V] {K : RGraph 3 V} {F : ExceptionalLabels V}
    (ht : 32 ≤ t) (hk : IsDaisyFree 3 t K) (hd : Dense K t)
    (hf : Threshold K F) (gap : rhoStar t - dbar K < 2 * ξ t) :
    ∃ R : ResPartition K F t, (∀ x, h_x F x < 0.00945) ∧
      hStar t - p_err R ≤ av (h_x F) ∧ D_err R ≤ 17000 * ξ t ∧
      p_err R ≤ 2500 * ξ t ∧ R.b ≤ 2500 * ξ t ∧ R.m ≤ 5000 * ξ t ∧
      L_err F < 415 * ξ t := by
  obtain ⟨R,cut,mean,st,wedge⟩ := stability_and_wedge ht hk hd hf
  have j : 0 ≤ J F := av_nn fun _ => sq_nonneg _
  have u := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (theorem_A_upper ht).2) j
  obtain ⟨h₀,h₁⟩ := star_range ht
  have xp := (small ht).1
  have e : stabError K F t ≤ (1 + 1/993) * ξ t := by
    unfold stabError
    calc
      _ ≤ (1 + hStar t)/2 * (2 * ξ t) :=
        mul_le_mul_of_nonneg_left (by linarith only [u,gap]) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₁ xp.le]
  have m₀ := mul_nonneg (show 0 ≤ kParam t by linarith [k_min ht]) (moment_nn F t)
  have d : D_err R ≤ 17000 * ξ t := by linarith only [e,st,m₀,R.p_nn,xp]
  have p : p_err R ≤ 2500 * ξ t := by linarith only [e,st,m₀,R.D_nn,xp]
  have m' := av_le fun x => show R.m_x x ≤ 2 * R.p_x x by
    linarith only [R.mp x,R.vx_nn x]
  rw [av_left] at m'
  change R.m ≤ 2 * p_err R at m'
  exact ⟨R,cut,mean,d,p,R.bp.trans p,by linarith only [m',p],
    by linarith only [wedge,d,p,xp]⟩

/-! ### (18)–(20). Partial partitions in ambient coordinates -/

abbrev Parts (V : Type*) (t : ℕ) := V → V → Option (Fin t)

def D (i : V) (c : Parts V t) (j k l : V) :=
  A H i k l ∧ ¬ A H i j k ∧ ¬ A H i j l ∧ ¬ samePart (c j) k l

/-- In particular, a missing membership does not excuse a missing cross edge. -/
def P (i : V) (c : Parts V t) (j k l : V) :=
  ¬ A H i j k ∧ ¬ A H i j l ∧ ¬ samePart (c j) k l ∧ ¬ Edge H i j k l

def b (i : V) (c : Parts V t) (j k l : V) :=
  samePart (c j) k l ∧ Edge H i j k l

def L (i j k l : V) := A H i j k ∧ A H i j l ∧ ¬ A H i k l

def rate (p : V → V → V → Prop) := ℰ j, ℰ k, ℰ l, ind (p j k l)
def bound (t : ℕ) := 0.007 * aParam t ^ 3

structure Good (t : ℕ) (i : V) (T : V → Prop) (c : Parts V t) : Prop where
  supp : ∀ j k, (∃ r, c j k = some r) ↔ T j ∧ T k ∧ ¬ A H i j k
  lost : (ℰ j, ind (¬ T j)) ≤ β₀ t
  cut : ∀ j, T j → h H i j ≤ 0.00945 + β₀ t
  mean : hStar t - 0.00400025 * aParam t ^ 3 ≤ G H i
  top : G H i < 0.01
  d_le : rate (D H i c) ≤ 17000 * ξ t + 3 * β₀ t
  p_le : rate (P H i c) ≤ 5000 * ξ t + 3 * β₀ t
  b_le : rate (b H i c) ≤ 2500 * ξ t + 3 * β₀ t
  l_le : rate (L H i) ≤ 415 * ξ t + 3 * β₀ t

def extend (f : Fin m ↪ V) (c : Parts (Fin m) t) : Parts V t :=
  fun j k => if hj : ∃ x, f x = j then
    if hk : ∃ y, f y = k then c hj.choose hk.choose else none
  else none

omit [Fintype V] in
@[simp] theorem extend_eq (f : Fin m ↪ V) (c : Parts (Fin m) t) (j k : Fin m) :
    extend f c (f j) (f k) = c j k := by
  have a (x : Fin m) : ∃ y, f y = f x := ⟨x,rfl⟩
  simp only [extend,dite_eq_left (a _),f.injective (a j).choose_spec,f.injective (a k).choose_spec]

theorem restored_link [NeZero n] (ht : 32 ≤ t) (hn : 60000000 ≤ n)
    (H : RGraph 4 (Fin n)) (hH : IsDaisyFree 4 t H) (i : Fin n)
    (gap : rhoStar t - dbar (vertexLink4 H i) ≤ ξ t) :
    ∃ T c, Good H t i T c := by
  obtain ⟨m,hm,f,K,hK,he,hb,hg,hd⟩ := prune ht hn _
    (vertexLink4_daisyFree (by omega) hH i) gap
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨R,cut,mean,d,p,bb,mm,ll⟩ :=
    restricted ht hK hd (frozen_threshold ht H i f K he hb) hg
  let T := fun j => ∃ x, f x = j
  let c := extend f R.part_x
  have lost : (ℰ j, ind (¬ T j)) ≤ β₀ t := by
    have a := (abs_le.mp (restore f hb (fun j => ind (¬ T j))
      (fun _ => ind_nn _) (fun _ => ind_one _))).2
    have e (x) : T (f x) := ⟨x,rfl⟩
    simpa only [ind_no (not_not.mpr (e _)),av_const,sub_zero] using a
  have hc (j : Fin m) : |h H i (f j) - h_x (labels H i f) j| ≤ β₀ t := by
    simp only [h_x,label_iff]
    exact restore f hb _ (fun _ => ind_nn _) (fun _ => ind_one _)
  have point (j) (hj : T j) : h H i j ≤ 0.00945 + β₀ t := by
    obtain ⟨x,rfl⟩ := hj
    linarith only [(abs_le.mp (hc x)).2,cut x]
  have edge (j k l : Fin m) : Edge H i (f j) (f k) (f l) = I3Prop K j k l := by
    rw [Edge,I4_eq_vertexLink4,← he,i_iff]
  refine ⟨T,c,?_,lost,point,?_,?_,?_,?_,?_,?_⟩
  · intro j k
    by_cases hj : T j
    · by_cases hk : T k
      · obtain ⟨x,rfl⟩ := hj
        obtain ⟨y,rfl⟩ := hk
        have e (z) : T (f z) := ⟨z,rfl⟩
        simp only [c,extend_eq,R.supp_iff,N_xy,label_iff,e,true_and]
      · simp [c,extend,show ¬ ∃ y, f y = k from hk,hk]
    · simp [c,extend,show ¬ ∃ x, f x = j from hj,hj]
  · have a := restore_lower f hb (h H i) (fun _ => av_nn fun _ => ind_nn _)
      (fun _ => av_cap fun _ => ind_one _)
    have z := av_le fun j => show h_x (labels H i f) j - β₀ t ≤ h H i (f j) by
      linarith only [(abs_le.mp (hc j)).1]
    rw [av_sub,av_const] at z
    unfold G
    unfold ξ at p
    unfold β₀ at a z
    linarith only [a,z,p,mean]
  · have a := av_le fun j => show h H i j ≤ 0.00945 + β₀ t + ind (¬ T j) by
      by_cases z : T j
      · rw [ind_no (not_not.mpr z),add_zero]
        exact point j z
      · rw [ind_yes z]
        have q : h H i j ≤ 1 := av_cap fun _ => ind_one _
        have v := (a_range ht).1
        have u : 0 ≤ β₀ t := by unfold β₀; positivity
        linarith only [u,q]
    rw [av_add,av_const] at a
    unfold G
    linarith only [a,lost,(small ht).2.1]
  · refine (restore_three f hb (D H i c)).trans (add_le_add_left ?_ _)
    simpa only [D_err,ResPartition.cross,N_xy,label_iff,D,c,ResPartition.C_x,samePart,extend_eq] using d
  · refine (restore_three f hb (P H i c)).trans (add_le_add_left ?_ _)
    change (ℰ x, R.m_x x) ≤ 5000 * ξ t at mm
    simpa only [ResPartition.m_x,ResPartition.M,N_xy,label_iff,
      P,c,ResPartition.C_x,samePart,extend_eq,edge] using mm
  · refine (restore_three f hb (b H i c)).trans (add_le_add_left ?_ _)
    change (ℰ x, R.b_x x) ≤ 2500 * ξ t at bb
    simpa only [ResPartition.b_x,ResPartition.B,b,c,ResPartition.C_x,samePart,
      extend_eq,edge] using bb
  · refine (restore_three f hb (L H i)).trans (add_le_add_left ?_ _)
    simpa only [L_err,N_xy,label_iff,L] using ll.le

/-- A simultaneous choice, with no symmetry assumption on the ordered centers. -/
structure System (t : ℕ) where
  T : V → V → Prop
  part : V → Parts V t
  good : ∀ i, Good H t i (T i) (part i)

def mass (p : V → V → V → V → Prop) := ℰ i, rate (p i)

namespace System
variable {H} (S : System H t)

def C (i j k l : V) := samePart (S.part i j) k l
def dis (i : V) := D H i (S.part i)
def miss (i : V) := P H i (S.part i)
def bad (i : V) := b H i (S.part i)

theorem symm {i j k l : V} (h : S.C i j k l) : S.C i j l k := by
  obtain ⟨r,x,y⟩ := h
  exact ⟨r,y,x⟩

theorem trans {i j k l r : V} (h : S.C i j k l) (h' : S.C i j l r) :
    S.C i j k r := by
  obtain ⟨a,x,y⟩ := h
  obtain ⟨b,z,w⟩ := h'
  obtain rfl := Option.some.inj (y.symm.trans z)
  exact ⟨a,x,w⟩

theorem cn {i j k l : V} (h : S.C i j k l) : ¬ A H i j k := by
  obtain ⟨r,x,_⟩ := h
  exact (((S.good i).supp j k).mp ⟨r,x⟩).2.2

variable [Nonempty V]

/-- (19). The enlarged missing error has restricted mean m'. -/
theorem errors (ht : 32 ≤ t) : mass S.dis < bound t ∧ mass S.miss < bound t ∧
    mass S.bad < bound t ∧ mass (L H) < bound t := by
  have xp := (a_range ht).1
  have h {c : ℝ} (hc : c ≤ 17000) : c * ξ t + 3 * β₀ t < bound t := by
    apply lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right hc (small ht).1.le) _)
    unfold ξ β₀ bound
    linarith only [pow_pos xp 3]
  exact ⟨(av_cap fun i => (S.good i).d_le).trans_lt (h le_rfl),
    (av_cap fun i => (S.good i).p_le).trans_lt (h (by norm_num)),
    (av_cap fun i => (S.good i).b_le).trans_lt (h (by norm_num)),
    (av_cap fun i => (S.good i).l_le).trans_lt (h (by norm_num))⟩

include S in
theorem mean (ht : 32 ≤ t) : hStar t - 0.00400025 * aParam t ^ 3 ≤ μ H ∧
    0.99 * aParam t ^ 2 ≤ μ H ∧ β₀ t ≤ μ H / 15840 := by
  have low : hStar t - 0.00400025 * aParam t ^ 3 ≤ μ H := av_floor fun i => (S.good i).mean
  obtain ⟨p,a⟩ := a_range ht
  have u : kParam t ≤ 1 := by unfold kParam; nlinarith only [p,a]
  have q := mul_le_mul_of_nonneg_right u (star_range ht).1
  rw [(star_id ht).1] at q
  have z := mul_le_mul_of_nonneg_right a (sq_nonneg (aParam t))
  have e : 0.99 * aParam t ^ 2 ≤ μ H := by linarith only [z,low,q,sq_nonneg (aParam t)]
  unfold β₀
  exact ⟨low,e,by linarith only [e,z]⟩

end System

/-! ### Ordered sampling and (21) -/

def ordered (x y z : V) := A H x y z ∧ h H x z ≤ h H x y
def B (x y z : V) := ordered H x y z ∧ h H x y ≤ 0.01
def W (x y z w : V) := ind (B H x y z) * ind (B H x y w) / h H x y

theorem hnn (x y : V) : 0 ≤ h H x y := av_nn fun _ => ind_nn _
theorem hpos {x y z : V} (ha : A H x y z) : 0 < h H x y := by
  have : Nonempty V := ⟨z⟩
  exact nonzero_mass (p := A H x y) ha

theorem Wnn (x y z w : V) : 0 ≤ W H x y z w :=
  div_nonneg (mul_nonneg (ind_nn _) (ind_nn _)) (hnn H x y)

theorem Wsupport {x y z w : V} (hw : 0 < W H x y z w) : B H x y z ∧ B H x y w := by
  constructor
  · by_contra e
    simp [W,e] at hw
  · by_contra e
    simp [W,e] at hw

theorem B_le (x y : V) : (ℰ z, ind (B H x y z)) ≤ h H x y :=
  av_le fun _ => ind_mono fun e => e.1.1

theorem marginal_w (x y z : V) : (ℰ w, W H x y z w) ≤ ind (B H x y z) := by
  unfold W
  rw [av_div,av_left]
  by_cases hy : B H x y z
  · rw [ind_yes hy,one_mul,div_le_iff₀ (hpos H hy.1.1),one_mul]
    exact B_le H x y
  · simp [hy]

theorem marginal_z (x y w : V) : (ℰ z, W H x y z w) ≤ ind (B H x y w) := by
  simp only [W,mul_comm _ (ind (B H x y w))]
  exact marginal_w H x y w

theorem marginal_y (x z w : V) : (ℰ y, W H x y z w) ≤ 1 := by
  have h₀ (y : V) : W H x y z w ≤ ind (A H x z y) / h H x z := by
    rcases (Wnn H x y z w).eq_or_lt with he | hp
    · rw [← he]
      exact div_nonneg (ind_nn _) (hnn H x z)
    obtain ⟨a,b⟩ := Wsupport H hp
    have hz : A H x z y := by rw [A₂]; exact a.1.1
    rw [W,ind_yes a,ind_yes b,one_mul,ind_yes hz]
    exact one_div_le_one_div_of_le (hpos H hz) a.1.2
  refine (av_le h₀).trans ?_
  rw [av_div]
  change h H x z / h H x z ≤ 1
  rcases (hnn H x z).eq_or_lt with e | p
  · simp [← e]
  · rw [div_self p.ne']

namespace System
variable {H} (S : System H t) [Nonempty V]

include S in
theorem B_mass (ht : 32 ≤ t) :
    μ H / 2 - β₀ t ≤ ℰ x, ℰ y, ℰ z, ind (B H x y z) := by
  have point (x y z : V) : ind (A H x y z) ≤
      ind (ordered H x y z) + ind (ordered H x z y) := by
    by_cases a : A H x y z
    · rw [ind_yes a]
      rcases le_total (h H x z) (h H x y) with l | l
      · rw [ind_yes (show ordered H x y z from ⟨a,l⟩)]
        exact le_add_of_nonneg_right (ind_nn _)
      · rw [ind_yes (show ordered H x z y from ⟨by rw [A₂]; exact a,l⟩)]
        exact le_add_of_nonneg_left (ind_nn _)
    · rw [ind_no a]
      exact add_nonneg (ind_nn _) (ind_nn _)
  have keep (x y z : V) : ind (ordered H x y z) ≤ ind (B H x y z) + ind (¬ S.T x y) := by
    by_cases u : S.T x y
    · have v : h H x y ≤ 0.01 := by linarith only [(S.good x).cut y u,(small ht).2.1]
      simp [B,v,u]
    · rw [ind_yes u]
      exact (ind_one _).trans (le_add_of_nonneg_left (ind_nn _))
  have a := av_le fun x => av_le fun y => av_le (point x y)
  have b := av_le fun x => av_le fun y => av_le (keep x y)
  have e (x : V) : (ℰ y, ℰ z, ind (ordered H x z y)) = ℰ y, ℰ z, ind (ordered H x y z) :=
    av_comm _
  simp only [av_add,av_const,e] at a b
  have d := av_cap fun x => (S.good x).lost
  change (ℰ x, ℰ y, ℰ z, ind (A H x y z)) / 2 - β₀ t ≤ _
  linarith only [a,b,d]

end System

/-! ### The six-vertex experiment -/

def core (x y u v : V) := Edge H x y u v ∧ ¬ A H x y u ∧ ¬ A H x u v

/-- Coordinates in the argument of the test are always x,y,z,w,u,v. -/
def six (p : V → V → V → V → V → V → Prop) :=
  ℰ x, ℰ y, ℰ u, ℰ v, ℰ z, ℰ w, W H x y z w * ind (p x y z w u v)

theorem exclude (p q : Prop) : ind p - ind q ≤ ind (p ∧ ¬ q) := by
  by_cases hq : q
  · rw [ind_yes hq]
    exact (sub_nonpos.mpr (ind_one _)).trans (ind_nn _)
  · simp [hq]

theorem union (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · simp [hp,ind_nn]
  · simp [hp]

namespace System
variable {H} (S : System H t)

def success (x y z w u v : V) := core H x y u v ∧ S.C u v z w
def Ψ := six H S.success

def live (u v z : V) := S.T u v ∧ S.T u z ∧ ¬ A H u v z
def X (x y u v : V) := ℰ z, ind (B H x y z ∧ core H x y u v ∧ S.live u v z)
def EX := ℰ x, ℰ y, ℰ u, ℰ v, S.X x y u v

variable [Nonempty V]

include S in
theorem test_prob {x y z : V} (a : B H x y z) :
    0.99 * (1 - 0.139405) - 0.02 ≤
      ℰ u, ℰ v, ind (core H x y u v ∧ ¬ A H u v z) := by
  have step (u : V) : (1 - 0.139405) * (1 - ind (A H x y u)) ≤
      ℰ v, ind (Edge H x y u v ∧ ¬ A H x y u) := by
    by_cases e : A H x y u
    · simp [e,av_const]
    · simpa [e] using normal H e
  have edge := av_le step
  rw [av_left,av_sub,av_const] at edge
  have diff (u v : V) :
      ind (Edge H x y u v ∧ ¬ A H x y u) - ind (A H x u v) - ind (A H z u v) ≤
        ind (core H x y u v ∧ ¬ A H u v z) := by
    rw [Arot H z u v]
    unfold core
    simp only [← and_assoc]
    exact (sub_le_sub_right (exclude _ _) _).trans (exclude _ _)
  have d := av_le fun u => av_le (diff u)
  simp only [av_sub] at d
  have gx := (S.good x).top
  have gz := (S.good z).top
  have hy := a.2
  unfold G h at gx gz
  unfold h at hy
  linarith only [hy,gx,gz,edge,d]

omit [Nonempty V] in
theorem X_point (x y z u v : V) :
    ind (B H x y z) * ind (core H x y u v ∧ ¬ A H u v z) -
      ind (¬ S.T u v) - ind (¬ S.T u z) ≤
    ind (B H x y z ∧ core H x y u v ∧ S.live u v z) := by
  rw [← ind_and]
  refine (sub_le_sub_right (exclude _ _) _).trans ((exclude _ _).trans (ind_mono ?_))
  rintro ⟨⟨⟨a,c,n⟩,v'⟩,z'⟩
  exact ⟨a,c,not_not.mp v',not_not.mp z',n⟩

theorem EX_raw :
    (0.99 * (1 - 0.139405) - 0.02) * (ℰ x, ℰ y, ℰ z, ind (B H x y z)) -
      2 * β₀ t ≤ S.EX := by
  have prob (x y z : V) :
      (0.99 * (1 - 0.139405) - 0.02) * ind (B H x y z) ≤
      ℰ u, ℰ v, ind (B H x y z) * ind (core H x y u v ∧ ¬ A H u v z) := by
    by_cases a : B H x y z
    · simpa only [ind_yes a,mul_one,one_mul] using S.test_prob a
    · simp [a,av_const]
  have p := av_le fun x => av_le fun y => av_le (prob x y)
  simp only [av_left] at p
  have d := av_le fun x => av_le fun y => av_le fun z => av_le fun u =>
    av_le (S.X_point x y z u)
  have e : S.EX = ℰ x, ℰ y, ℰ z, ℰ u, ℰ v,
      ind (B H x y z ∧ core H x y u v ∧ S.live u v z) := by
    symm
    exact av_eq fun _ => av_eq fun _ => ResPartition.rotate _
  have loss := av_cap fun u => (S.good u).lost
  simp only [av_sub,av_const,av_left] at d
  rw [av_comm (fun z u => ind (¬ S.T u z))] at d
  rw [e]
  linarith only [p,d,loss]

theorem EX_lower (ht : 32 ≤ t) :
    0.4158157378125 * μ H ≤ S.EX ∧ 0.41 * μ H < S.EX := by
  obtain ⟨_,m,ratio⟩ := S.mean ht
  have pos := pow_pos (a_range ht).1 2
  constructor <;> linarith only [S.EX_raw,S.B_mass ht,m,ratio,pos]

/-- Normalized mass inside the Cauchy–Schwarz square. -/
theorem EX_ratio (ht : 32 ≤ t) :
    0.4158157378125 ≤ S.EX / μ H ∧ (0.41 : ℝ) < 0.4158157378125 := by
  have ap := (a_range ht).1
  have pos : 0 < μ H := lt_of_lt_of_le (by positivity) (S.mean ht).2.1
  exact ⟨(le_div_iff₀ pos).mpr (S.EX_lower ht).1,by linarith only⟩

end System

/-! ### Cauchy–Schwarz with absent memberships -/

omit [DecidableEq V] in
theorem part_squares (c : V → Option (Fin t)) (f : V → ℝ) :
    (ℰ z, ℰ w, f z * f w * ind (samePart c z w)) =
      ∑ i, (ℰ z, f z * ind (c z = some i)) ^ 2 := by
  have point (z w : V) : f z * f w * ind (samePart c z w) =
      ∑ i, (f z * ind (c z = some i)) * (f w * ind (c w = some i)) := by
    cases e : c z with
    | none => simp [samePart,e]
    | some i =>
      rw [sum_eq_single i]
      · simp [samePart,e,mul_assoc]
      · intro j _ h
        simp [Ne.symm h]
      · simp
  simp only [point,av_sum,av_left,av_right,sq]

omit [DecidableEq V] in
theorem part_total (c : V → Option (Fin t)) (f : V → ℝ) :
    (ℰ z, f z * ind (∃ i, c z = some i)) =
      ∑ i, ℰ z, f z * ind (c z = some i) := by
  rw [← av_sum]
  apply av_eq
  intro z
  cases e : c z with
  | none => simp
  | some i =>
    rw [sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp

omit [DecidableEq V] in
theorem part_cs (ht : 32 ≤ t) (c : V → Option (Fin t)) (f : V → ℝ) :
    aParam t * (ℰ z, f z * ind (∃ i, c z = some i)) ^ 2 ≤
    ℰ z, ℰ w, f z * f w * ind (samePart c z w) := by
  rw [part_total,part_squares,aParam,one_div,inv_mul_le_iff₀ (by positivity)]
  have aux := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin t => (1 : ℝ))
    (fun i => ℰ z, f z * ind (c z = some i))
  simpa using aux

namespace System
variable {H} (S : System H t)

def slice (x y u v : V) := ℰ z, ℰ w, W H x y z w * ind (S.success x y z w u v)

theorem X_zero {x y : V} (e : h H x y = 0) (u v : V) : S.X x y u v = 0 := by
  have a (z : V) : ¬ B H x y z := fun b => (hpos H b.1.1).ne' e
  simp [X,a,av]

theorem conditional (ht : 32 ≤ t) (x y u v : V) :
    aParam t * S.X x y u v ^ 2 / h H x y ≤ S.slice x y u v := by
  by_cases hc : core H x y u v
  case neg => simp [X,slice,success,hc,av]
  have supp (z : V) : (∃ i, S.part u v z = some i) ↔ S.live u v z :=
    (S.good u).supp v z
  have cs := part_cs ht (S.part u v) (fun z => ind (B H x y z))
  simp only [supp] at cs
  have e : S.X x y u v = ℰ z, ind (B H x y z) * ind (S.live u v z) := by
    simp only [X,hc,true_and,ind_and]
  rw [e]
  refine (div_le_div_of_nonneg_right cs (hnn H x y)).trans_eq ?_
  simp only [slice,success,hc,true_and,C,W,div_mul_eq_mul_div,av_div]

/-- Supporting line for X²/h. The zero fiber has zero X, so this
also proves the weighted Cauchy–Schwarz step for a vanishing denominator. -/
theorem tangent (ht : 32 ≤ t) (s : ℝ) (x y u v : V) :
    aParam t * (2 * s * S.X x y u v - s^2 * h H x y) ≤ S.slice x y u v := by
  refine le_trans ?_ (S.conditional ht x y u v)
  rcases (hnn H x y).eq_or_lt with e | p
  · rw [S.X_zero e.symm,← e]
    simp
  rw [le_div_iff₀ p,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (a_range ht).1.le
  linarith only [sq_nonneg (S.X x y u v - s * h H x y)]

variable [Nonempty V]

theorem cs (ht : 32 ≤ t) : aParam t / μ H * S.EX ^ 2 ≤ S.Ψ := by
  have pos : 0 < μ H := lt_of_lt_of_le (by have := (a_range ht).1; positivity)
    (S.mean ht).2.1
  let s := S.EX / μ H
  have g := av_le fun x => av_le fun y => av_le fun u => av_le (S.tangent ht s x y u)
  simp only [av_left,av_sub,av_const] at g
  change aParam t * (2 * s * S.EX - s^2 * μ H) ≤ S.Ψ at g
  refine le_trans (le_of_eq ?_) g
  unfold s
  field_simp
  ring

/-- (22). The two failed survival tests were charged in EX_raw, before squaring. -/
theorem lower (ht : 32 ≤ t) : 0.166419 * aParam t ^ 3 ≤ S.Ψ := by
  have ap := (a_range ht).1
  have hμ := (S.mean ht).2.1
  have pos : 0 < μ H := lt_of_lt_of_le (by positivity) hμ
  have c := pow_le_pow_left₀ (by positivity) (S.EX_lower ht).2.le 2
  calc
    _ ≤ 0.41^2 * aParam t * μ H := by
      linarith only [mul_le_mul_of_nonneg_left hμ ap.le]
    _ = aParam t / μ H * (0.41 * μ H)^2 := by field_simp
    _ ≤ aParam t / μ H * S.EX ^ 2 := mul_le_mul_of_nonneg_left c (by positivity)
    _ ≤ _ := S.cs ht

end System

/-! ### Integrating the charges of Tables 2–4 -/

abbrev Test (V : Type*) := V → V → V → V → V → V → Prop

theorem six_union (p q : Test V) :
    six H (fun x y z w u v => p x y z w u v ∨ q x y z w u v) ≤ six H p + six H q := by
  have a := av_le fun x => av_le fun y => av_le fun u => av_le fun v =>
    av_le fun z => av_le fun w => mul_le_mul_of_nonneg_left
      (union (p x y z w u v) (q x y z w u v)) (Wnn H x y z w)
  simpa only [six,mul_add,av_add] using a

theorem six_mono {p q : Test V} (imp : ∀ x y z w u v, 0 < W H x y z w →
    p x y z w u v → q x y z w u v) : six H p ≤ six H q := by
  refine av_le fun x => av_le fun y => av_le fun u => av_le fun v =>
    av_le fun z => av_le fun w => ?_
  rcases (Wnn H x y z w).eq_or_lt with e | pos
  · rw [← e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (ind_mono (imp x y z w u v pos)) pos.le

omit [DecidableEq V] in
theorem pairs (f : V → V → V → V → ℝ) :
    (ℰ u, ℰ v, ℰ z, ℰ w, f u v z w) = ℰ z, ℰ w, ℰ u, ℰ v, f u v z w := by
  rw [ResPartition.rotate]
  rw [show (ℰ v, ℰ z, ℰ u, ℰ w, f u v z w) =
      ℰ v, ℰ z, ℰ w, ℰ u, f u v z w from av_eq fun _ => av_eq fun _ => av_comm _]
  rw [ResPartition.rotate]
  exact av_eq fun _ => av_eq fun _ => av_comm _

theorem six_eq (p : Test V) : six H p =
    ℰ x, ℰ y, ℰ z, ℰ w, W H x y z w * (ℰ u, ℰ v, ind (p x y z w u v)) := by
  refine av_eq fun x => av_eq fun y => ?_
  rw [pairs]
  simp only [av_left]

theorem charge_w (p : V → V → V → V → V → Prop) :
    six H (fun x y z _ u v => p x y u v z) ≤
      ℰ x, ℰ y, ℰ u, ℰ v, ℰ z, ind (p x y u v z) := by
  refine av_le fun x => av_le fun y => av_le fun u => av_le fun v => av_le fun z => ?_
  rw [av_right]
  exact mul_le_of_le_one_left (ind_nn _) ((marginal_w H x y z).trans (ind_one _))

theorem charge_z (p : V → V → V → V → V → Prop) :
    six H (fun x y _ w u v => p x y u v w) ≤
      ℰ x, ℰ y, ℰ u, ℰ v, ℰ w, ind (p x y u v w) := by
  refine av_le fun x => av_le fun y => av_le fun u => av_le fun v => ?_
  rw [av_comm]
  refine av_le fun w => ?_
  rw [av_right]
  exact mul_le_of_le_one_left (ind_nn _) ((marginal_z H x y w).trans (ind_one _))

theorem charge_y (p : V → V → V → V → V → Prop) :
    six H (fun x _ z w u v => p x u v z w) ≤
      ℰ x, ℰ u, ℰ v, ℰ z, ℰ w, ind (p x u v z w) := by
  refine av_le fun x => ?_
  rw [ResPartition.rotate]
  refine av_le fun u => av_le fun v => ?_
  rw [ResPartition.rotate]
  refine av_le fun z => av_le fun w => ?_
  rw [av_right]
  exact mul_le_of_le_one_left (ind_nn _) (marginal_y H x z w)

section Charges
variable [Nonempty V] (p : V → V → V → V → Prop)

/-- The subscripts list the four arguments of the charged event, in order. -/
theorem charge_xuyz : six H (fun x y z _ u _ => p x u y z) ≤ mass p := by
  refine (charge_w H (fun x y u _ z => p x u y z)).trans_eq ?_
  simp only [av_const]
  exact av_eq fun _ => av_comm _

theorem charge_xuyw : six H (fun x y _ w u _ => p x u y w) ≤ mass p := by
  refine (charge_z H (fun x y u _ w => p x u y w)).trans_eq ?_
  simp only [av_const]
  exact av_eq fun _ => av_comm _

theorem charge_xuzw : six H (fun x _ z w u _ => p x u z w) ≤ mass p := by
  refine (charge_y H (fun x u _ z w => p x u z w)).trans_eq ?_
  simp only [av_const]
  rfl

theorem charge_xzuy : six H (fun x y z _ u _ => p x z u y) ≤ mass p := by
  refine (charge_w H (fun x y u _ z => p x z u y)).trans_eq ?_
  simp only [av_const]
  refine av_eq fun _ => ?_
  rw [ResPartition.rotate,av_comm]
  rfl

theorem charge_zwux : six H (fun x _ z w u _ => p z w u x) ≤ mass p := by
  refine (charge_y H (fun x u _ z w => p z w u x)).trans_eq ?_
  simp only [av_const]
  rw [av_comm,pairs]
  rfl

theorem charge_uvzw : six H (fun _ _ z w u v => p u v z w) ≤ mass p := by
  refine (charge_y H (fun _ u v z w => p u v z w)).trans_eq ?_
  simp only [av_const]
  rfl

theorem charge_zuxw : six H (fun x _ z w u _ => p z u x w) ≤ mass p := by
  refine (charge_y H (fun x u _ z w => p z u x w)).trans_eq ?_
  simp only [av_const]
  rw [ResPartition.rotate,av_comm]
  rfl

theorem charge_zuvw : six H (fun _ _ z w u v => p z u v w) ≤ mass p := by
  refine (charge_y H (fun _ u v z w => p z u v w)).trans_eq ?_
  simp only [av_const]
  symm
  exact ResPartition.rotate _

theorem charge_zuxv : six H (fun x _ z _ u v => p z u x v) ≤ mass p := by
  refine (charge_w H (fun x _ u v z => p z u x v)).trans_eq ?_
  simp only [av_const]
  rw [av_comm]
  symm
  unfold mass rate
  rw [ResPartition.rotate]
  exact av_eq fun _ => av_eq fun _ => av_comm _

theorem charge_xuzv : six H (fun x _ z _ u v => p x u z v) ≤ mass p := by
  refine (charge_w H (fun x _ u v z => p x u z v)).trans_eq ?_
  simp only [av_const]
  exact av_eq fun _ => av_eq fun _ => av_comm _

theorem charge_xuyv : six H (fun x y _ _ u v => p x u y v) ≤ mass p := by
  refine (charge_z H (fun x y u v _ => p x u y v)).trans_eq ?_
  simp only [av_const]
  exact av_eq fun _ => av_comm _

end Charges

theorem join {H : RGraph 4 V} {p q : Test V} {a b : ℝ}
    (hp : six H p ≤ a) (hq : six H q ≤ b) :
    six H (fun x y z w u v => p x y z w u v ∨ q x y z w u v) ≤ a + b :=
  (six_union H p q).trans (add_le_add hp hq)

namespace System
variable {H} (S : System H t)

/-- The fresh test vertex s occupies the u slot after dropping the original
u,v restrictions. The final slot integrates freely. -/
def initial (x y z w s _v : V) :=
  S.dis x s y z ∨ S.dis x s y w ∨ S.bad x s z w

theorem test_cover {x y z w : V} (a : A H x y z) (b : A H x y w) (s v : V) :
    ind (Edge H x z w s) - ind (A H x y s) - ind (A H x z s) - ind (A H x w s) ≤
      ind (S.initial x y z w s v) := by
  refine (sub_le_sub_right (sub_le_sub_right (exclude _ _) _) _).trans ?_
  refine (sub_le_sub_right (exclude _ _) _).trans ((exclude _ _).trans (ind_mono ?_))
  rintro ⟨⟨⟨e,ny⟩,nz⟩,nw⟩
  rw [A₂ H x y] at ny
  rw [A₂ H x z] at nz
  rw [A₂ H x w] at nw
  by_cases yz : S.C x s y z
  · by_cases yw : S.C x s y w
    · refine Or.inr (Or.inr ⟨S.trans (S.symm yz) yw,?_⟩)
      rw [Edge,I4_eq_vertexLink4,irot]
      rwa [Edge,I4_eq_vertexLink4] at e
    exact Or.inr (Or.inl ⟨b,ny,nw,yw⟩)
  exact Or.inl ⟨a,ny,nz,yz⟩

variable [Nonempty V]

theorem test_lower {x y z w : V} (hw : 0 < W H x y z w) :
    0.830595 * ind (¬ A H x z w) ≤ ℰ s, ℰ v, ind (S.initial x y z w s v) := by
  by_cases n : A H x z w
  · rw [ind_no (not_not.mpr n),mul_zero]
    exact av_nn fun _ => av_nn fun _ => ind_nn _
  obtain ⟨a,b⟩ := Wsupport H hw
  have test := av_le fun s => av_le (S.test_cover a.1.1 b.1.1 s)
  simp only [av_const,av_sub] at test
  have hy := a.2
  have hz := a.1.2.trans hy
  have hw' := b.1.2.trans hy
  unfold h at hy hz hw'
  rw [ind_yes n]
  linarith only [test,hy,hz,hw',normal H n]

/-- Table 2. The separate w,z,y integrations cost D,D,b. -/
theorem initial_wedge :
    0.830595 * six H (fun x _ z w _ _ => ¬ A H x z w) ≤
      2 * mass S.dis + mass S.bad := by
  have charges : six H S.initial ≤ 2 * mass S.dis + mass S.bad := by
    rw [two_mul,add_assoc]
    exact join (charge_xuyz H S.dis) (join (charge_xuyw H S.dis) (charge_xuzw H S.bad))
  refine le_trans ?_ charges
  rw [six_eq,six_eq]
  simp only [av_const,← av_left (0.830595 : ℝ)]
  refine av_le fun x => av_le fun y => av_le fun z => av_le fun w => ?_
  rcases (Wnn H x y z w).eq_or_lt with e | pos
  · simp [← e]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (S.test_lower pos) pos.le

end System

namespace System
variable {H} (S : System H t)

def wedges (H : RGraph 4 V) (x y z w u _v : V) := L H x z u y ∨ L H z w u x

def charges (x y z w u v : V) :=
  S.bad u v z w ∨ S.dis z u x w ∨ S.miss z u v w ∨ S.bad z u x v ∨
  S.miss x u z v ∨ S.dis x u y z ∨ S.bad x u y v

/-- Table 4. Negate the seven charges. Rows 4 and 8 use transitivity
in the partitions (z,u) and (x,u) respectively. -/
theorem implications {x y z w u v : V} (a : A H x y z) (d : A H x z w)
    (e : core H x y u v) (c : S.C u v z w) (n : ¬ A H x u z) (m : ¬ A H z u w) :
    S.charges x y z w u v := by
  by_contra fail
  simp only [charges,not_or] at fail
  obtain ⟨r1,r2,r3,r5,r6,r7,r9⟩ := fail
  have n' : ¬ A H z u x := by rw [Arot,A₁ H u]; exact n
  have nv : ¬ A H z u v := by rw [Arot]; exact S.cn c
  have ny : ¬ A H x u y := by rw [A₂]; exact e.2.1
  have miss₁ : ¬ Edge H u v z w := fun h => r1 ⟨c,h⟩
  have xw : S.C z u x w := by
    by_contra h
    exact r2 ⟨by rw [A₁]; exact d,n',m,h⟩
  have vw : S.C z u v w := by
    by_contra h
    refine r3 ⟨nv,m,h,?_⟩
    rw [Edge,swap₁,swap₂]
    exact miss₁
  have xv := S.trans xw (S.symm vw)
  have miss₂ : ¬ Edge H z u x v := fun h => r5 ⟨xv,h⟩
  have zv : S.C x u z v := by
    by_contra h
    refine r6 ⟨n,e.2.2,h,?_⟩
    rw [Edge,swap₁,swap₂,swap₁]
    exact miss₂
  have yz : S.C x u y z := by
    by_contra h
    exact r7 ⟨a,ny,n,h⟩
  have yv := S.trans yz zv
  exact r9 ⟨yv,by rw [Edge,swap₂]; exact e.1⟩

/-- Table 3 imposes the two normalities in order. In the second wedge,
the first normality is already available. -/
theorem cover (x y z w u v : V) (hw : 0 < W H x y z w) (s : S.success x y z w u v) :
    ¬ A H x z w ∨ wedges H x y z w u v ∨ S.charges x y z w u v := by
  have a := (Wsupport H hw).1.1.1
  by_cases d : A H x z w
  case neg => exact Or.inl d
  right
  by_cases n : A H x u z
  · exact Or.inl (Or.inl ⟨by rw [A₂]; exact n,by rw [A₂]; exact a,
      by rw [A₂]; exact s.1.2.1⟩)
  by_cases m : A H z u w
  · exact Or.inl (Or.inr ⟨by rw [A₂]; exact m,by rw [Arot H x z w] at d; exact d,
      by rw [Arot,A₁ H u]; exact n⟩)
  exact Or.inr (S.implications a d s.1 s.2 n m)

variable [Nonempty V]

theorem wedge_cost : six H (wedges H) ≤ 2 * mass (L H) := by
  rw [two_mul]
  exact join (charge_xzuy H (L H)) (charge_zwux H (L H))

theorem table_cost : six H S.charges ≤
    3 * mass S.bad + 2 * mass S.dis + 2 * mass S.miss := by
  have cost := join (charge_uvzw H S.bad) (join (charge_zuxw H S.dis)
    (join (charge_zuvw H S.miss) (join (charge_zuxv H S.bad)
      (join (charge_xuzv H S.miss) (join (charge_xuyz H S.dis) (charge_xuyv H S.bad))))))
  exact cost.trans_eq (by ring)

theorem upper_raw : S.Ψ ≤ (2 * mass S.dis + mass S.bad) / 0.830595 +
    2 * mass (L H) + (3 * mass S.bad + 2 * mass S.dis + 2 * mass S.miss) := by
  have initial : six H (fun x _ z w _ _ => ¬ A H x z w) ≤
      (2 * mass S.dis + mass S.bad) / 0.830595 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact S.initial_wedge
  rw [add_assoc]
  exact (six_mono H S.cover).trans (join initial (join (wedge_cost (H := H)) S.table_cost))

/-- (23). The initial test and the nine remaining charges. -/
theorem upper (ht : 32 ≤ t) :
    S.Ψ ≤ 7329 / 83000 * aParam t ^ 3 ∧ 7329 / 83000 * aParam t ^ 3 < 0.089 * aParam t ^ 3 := by
  obtain ⟨d,p,b,l⟩ := S.errors ht
  unfold bound at d p b l
  have pos := pow_pos (a_range ht).1 3
  constructor
  · have q : (2 * mass S.dis + mass S.bad) / 0.830595 < 21 / 830 * aParam t ^ 3 := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith only [d,b,pos]
    linarith only [S.upper_raw,q,d,p,b,l]
  · linarith only [pos]

theorem impossible (ht : 32 ≤ t) (S : System H t) : False := by
  obtain ⟨u,v⟩ := S.upper ht
  linarith only [S.lower ht,u,v,pow_pos (a_range ht).1 3]

end System

theorem gap_four (ht : 32 ≤ t) : piDaisy 4 t ≤ rhoStar t - ξ t := by
  by_contra! hp
  obtain ⟨n,hn,H,hH,_,links⟩ := extremal_links ht hp
  have : NeZero n := ⟨by omega⟩
  choose T c good using fun i => restored_link ht hn H hH i (links i).2
  exact System.impossible ht (H := H) ⟨T,c,good⟩

end Separation

/-- Theorem B, (24). The quantitative gap is uniform in r ≥ 4. -/
theorem theorem_B_lower {t r : ℕ} (ht : 32 ≤ t) (hr : 4 ≤ r) :
    rhoStar t - piDaisy r t ≥ 1 / 10^10 * (1 / (t : ℝ)^3) := by
  have h := (piDaisy_antitone (by decide : 3 ≤ 4) hr (by omega : 2 ≤ t)).trans
    (Separation.gap_four ht)
  simp only [Separation.ξ,aParam,div_pow,one_pow] at h
  linarith only [h]

/-- Theorem B, (25). Along prime powers the plane realizes the triple density,
and the independent-vector construction gives the matching order of decay. -/
theorem theorem_B_prime_power {t r : ℕ} (ht : 32 ≤ t) (hr : 4 ≤ r)
    (hp : IsPrimePow (t - 1)) :
    1 / 10^10 * (1 / (t : ℝ)^3) ≤ piDaisy 3 t - piDaisy r t ∧
    piDaisy 3 t - piDaisy r t = rhoStar t - piDaisy r t ∧
    rhoStar t - piDaisy r t < 3 / ((t - 1 : ℕ) : ℝ)^3 := by
  have ht' : 3 ≤ t := by omega
  have plane := exists_projectivePlane_of_isPrimePow (by omega : 2 ≤ t - 1) hp
  have eq := (theorem_A_upper ht).2.antisymm (plane_imp_piDaisy_ge_rhoStar ht' plane)
  rw [eq]
  exact ⟨theorem_B_lower ht hr,rfl,prime_power_separation_upper ht' hr hp⟩

end Daisies

