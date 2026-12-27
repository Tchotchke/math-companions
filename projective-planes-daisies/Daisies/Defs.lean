module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Projective planes, partite links and generalized daisies

Parameters, finite extremal problems and the preliminary estimates of Sections 1–2.
All ordered sampling uses the ambient vertex set, including isolated vertices.
-/

@[expose] public section

noncomputable section
namespace Daisies

open Finset Filter Topology

/-! ## Parameters -/

def qParam (t : ℕ) := t - 1
def sParam (t : ℕ) := (t - 1)^2 + (t - 1) + 1
def aParam (t : ℕ) : ℝ := 1 / (t : ℝ)
def kParam (t : ℕ) : ℝ := 1 - aParam t + (aParam t)^2
def hStar (t : ℕ) : ℝ := 1 / (sParam t : ℝ)
def uStar (t : ℕ) : ℝ := 1 - hStar t
def cStar (t : ℕ) : ℝ := ((t - 1 : ℕ) : ℝ)^2 / (sParam t : ℝ)
def rhoStar (t : ℕ) : ℝ := ((t - 1 : ℕ) : ℝ)^2 / ((sParam t + 1 : ℕ) : ℝ)
def luoU (r q : ℕ) : ℝ := ((q - 1 : ℕ) : ℝ) * (q : ℝ)^(r - 1) / ((q : ℝ)^r - 1)

section Parameters

variable {t : ℕ}

theorem sParam_eq_t2_sub_t_add_1 (ht : 3 ≤ t) :
    sParam t = t^2 - t + 1 := by
  have h : t = (t-1)+1 := by omega
  unfold sParam
  have : t^2 = (t-1)^2 + (t-1) + (t-1) + 1 := by
    conv => lhs; rw [h]
    ring
  omega

theorem cast_sParam (ht : 3 ≤ t) : (sParam t : ℝ) = (t : ℝ)^2 - t + 1 := by
  unfold sParam
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ t)]
  push_cast
  ring

private theorem kParam_eq (ht : 3 ≤ t) : kParam t = (sParam t : ℝ) / (t : ℝ)^2 := by
  have ht' : (0 : ℝ) < t := by positivity
  rw [cast_sParam ht, kParam, aParam]
  field_simp

theorem hStar_eq_a2_div_k (ht : 3 ≤ t) : hStar t = (aParam t)^2 / kParam t := by
  have ht' : (0 : ℝ) < t := by positivity
  have hs : (0 : ℝ) < sParam t := by unfold sParam; positivity
  rw [kParam_eq ht, hStar, aParam]
  field_simp

theorem uStar_eq (ht : 3 ≤ t) : uStar t = (1 - aParam t) / kParam t := by
  have ht' : (0 : ℝ) < t := by positivity
  have hs : (0 : ℝ) < sParam t := by unfold sParam; positivity
  rw [kParam_eq ht, uStar, hStar, aParam]
  field_simp
  rw [cast_sParam ht]
  ring

theorem cStar_eq (ht : 3 ≤ t) : cStar t = (1 - aParam t) * uStar t := by
  have ht' : (0 : ℝ) < t := by positivity
  have hs : (0 : ℝ) < sParam t := by unfold sParam; positivity
  rw [cStar, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, uStar_eq ht, kParam_eq ht, aParam]
  field_simp

theorem rhoStar_eq_frac (ht : 3 ≤ t) :
    rhoStar t = ((t : ℝ) - 1)^2 / ((t : ℝ)^2 - t + 2) := by
  rw [rhoStar, Nat.cast_add, cast_sParam ht, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  ring

theorem rhoStar_eq (ht : 3 ≤ t) :
    rhoStar t = (1 - aParam t)^2 / (1 - aParam t + 2 * (aParam t)^2) := by
  have ht' : (0 : ℝ) < t := by positivity
  rw [rhoStar_eq_frac ht, aParam]
  have h : 1 - 1 / (t : ℝ) + 2 * (1 / (t : ℝ))^2 =
      ((t : ℝ)^2 - t + 2) / (t : ℝ)^2 := by field_simp
  rw [h, div_div_eq_mul_div]
  congr 1
  field_simp

theorem luoU_three_eq_cStar (ht : 3 ≤ t) : luoU 3 (qParam t) = cStar t := by
  have hq : (1 : ℝ) < (qParam t : ℝ) := by
    exact_mod_cast (show 1 < qParam t by unfold qParam; omega)
  have hd : (qParam t : ℝ) - 1 ≠ 0 := by linarith
  rw [luoU, Nat.cast_sub (by unfold qParam; omega : 1 ≤ qParam t), Nat.cast_one,
    show (qParam t : ℝ)^3 - 1 = ((qParam t : ℝ) - 1) * (sParam t : ℝ) by
      unfold sParam qParam
      push_cast
      ring, mul_div_mul_left _ _ hd]
  rfl

theorem rhoStar_fixed_point (t : ℕ) :
    rhoStar t = ((sParam t : ℝ) - 1) * (qParam t : ℝ)^2 / (sParam t : ℝ)^2 +
      rhoStar t / (sParam t : ℝ)^2 := by
  have hs : (0 : ℝ) < sParam t := by unfold sParam; positivity
  rw [rhoStar, Nat.cast_add, Nat.cast_one, qParam]
  field_simp
  ring

theorem one_sub_a_sub_rhoStar_lt_two_a2 (ht : 3 ≤ t) :
    1 - aParam t - rhoStar t < 2 * (aParam t)^2 := by
  have ht' : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have ha : 0 < aParam t := by unfold aParam; positivity
  have hb : aParam t < 1 := (div_lt_one (by linarith : (0 : ℝ) < t)).mpr ht'
  have hd : 0 < 1 - aParam t + 2 * (aParam t)^2 := by positivity
  rw [rhoStar_eq ht, sub_lt_comm, lt_div_iff₀ hd]
  nlinarith [show 0 < (aParam t)^4 by positivity]

end Parameters

/-! ## Hypergraphs and links -/

section Hypergraphs

structure RGraph (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {r t m n : ℕ}

def edgeCount (H : RGraph r V) : ℕ := H.edges.card

def linkGraph (H : RGraph r V) (S : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ insert x (insert y S) ∈ H.edges

def IsCliqueFree (m : ℕ) (G : V → V → Prop) : Prop :=
  ¬ ∃ K : Finset V, K.card = m ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G x y

def IsDaisyFree (r t : ℕ) (H : RGraph r V) : Prop :=
  ∀ S : Finset V, S.card = r - 2 → IsCliqueFree (t + 1) (linkGraph H S)

def IsProperColoring (t : ℕ) (G : V → V → Prop) (col : V → Fin t) : Prop :=
  ∀ x y, G x y → col x ≠ col y

def HasPartiteLinks (t : ℕ) (H : RGraph 3 V) : Prop :=
  ∀ x : V, ∃ col : V → Fin t, IsProperColoring t (linkGraph H {x}) col

/-! ### Ordered sampling with replacement -/

def I3Prop (H : RGraph 3 V) (x y z : V) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset V) ∈ H.edges

instance (H : RGraph 3 V) (x y z : V) : Decidable (I3Prop H x y z) := by
  unfold I3Prop
  infer_instance

def I3Bool (H : RGraph 3 V) (x y z : V) : Bool := decide (I3Prop H x y z)
def I3 (H : RGraph 3 V) (x y z : V) : ℝ := if I3Prop H x y z then 1 else 0
def M3 (H : RGraph 3 V) (x y z : V) : ℝ := 1 - I3 H x y z
def qxy (H : RGraph 3 V) (x y : V) : ℝ := (∑ z, M3 H x y z) / Fintype.card V
def dx (H : RGraph 3 V) (x : V) : ℝ := (∑ y, ∑ z, I3 H x y z) / (Fintype.card V : ℝ)^2
def dbar (H : RGraph 3 V) : ℝ := (∑ x, dx H x) / Fintype.card V

def I4 (H : RGraph 4 V) (w x y z : V) : ℝ :=
  if w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ({w, x, y, z} : Finset V) ∈ H.edges then 1 else 0

def M4 (H : RGraph 4 V) (w x y z : V) : ℝ := 1 - I4 H w x y z
def orderedDensity4 (H : RGraph 4 V) : ℝ := 24 * (H.edges.card : ℝ) / (Fintype.card V : ℝ)^4

/-- Independent classes are the fibers of the projection. -/
def pullGraph (H : RGraph r V) (f : W → V) : RGraph r W where
  edges := (univ.powersetCard r).filter fun e => e.image f ∈ H.edges
  uniform _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

@[simp] theorem mem_pullGraph {H : RGraph r V} {f : W → V} {e : Finset W} :
    e ∈ (pullGraph H f).edges ↔ e.card = r ∧ e.image f ∈ H.edges := by
  simp [pullGraph]

/-- The ambient vertex set is retained, with the center isolated. -/
def vertexLink (H : RGraph (r+1) V) (i : V) : RGraph r V where
  edges := univ.filter fun e => i ∉ e ∧ insert i e ∈ H.edges
  uniform e he := by
    obtain ⟨hi, h⟩ := (mem_filter.mp he).2
    simpa [card_insert_of_notMem hi] using H.uniform _ h

@[simp] theorem mem_vertexLink {H : RGraph (r+1) V} {i : V} {e : Finset V} :
    e ∈ (vertexLink H i).edges ↔ i ∉ e ∧ insert i e ∈ H.edges := by
  simp [vertexLink]

def vertexLink4 (H : RGraph 4 V) (i : V) : RGraph 3 V := vertexLink H i

/-! ### Finite extrema -/

instance : Finite (RGraph r V) :=
  Finite.of_injective RGraph.edges (by rintro ⟨e, h⟩ ⟨f, k⟩ rfl; rfl)

instance : Fintype (RGraph r V) := Fintype.ofFinite _

open scoped Classical in
def exDaisy (r t n : ℕ) : ℕ :=
  ((univ : Finset (RGraph r (Fin n))).filter (IsDaisyFree r t)).sup edgeCount

open scoped Classical in
def exLink (t n : ℕ) : ℕ :=
  ((univ : Finset (RGraph 3 (Fin n))).filter (HasPartiteLinks t)).sup edgeCount

theorem edgeCount_le_exDaisy {H : RGraph r (Fin n)} (h : IsDaisyFree r t H) :
    H.edges.card ≤ exDaisy r t n := by
  classical
  unfold exDaisy
  exact le_sup (f := edgeCount) (mem_filter.mpr ⟨mem_univ H, h⟩)

/-- Empty graphs supply admissible examples even on the smallest orders. -/
def emptyGraph (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] : RGraph r V :=
  ⟨∅, by simp⟩

theorem emptyGraph_daisyFree (r : ℕ) (ht : 2 ≤ t) :
    IsDaisyFree r t (emptyGraph r V) := by
  rintro S _ ⟨K, hk, hK⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨y, hy, hne⟩ := exists_mem_ne (show 1 < K.card by omega) x
  exact notMem_empty _ (hK y hy x hx hne).2.2.2

theorem exists_exDaisy (r n : ℕ) (ht : 2 ≤ t) :
    ∃ H : RGraph r (Fin n), IsDaisyFree r t H ∧ H.edges.card = exDaisy r t n := by
  classical
  let A := (univ : Finset (RGraph r (Fin n))).filter (IsDaisyFree r t)
  have ha : A.Nonempty :=
    ⟨emptyGraph r _, mem_filter.mpr ⟨mem_univ _, emptyGraph_daisyFree r ht⟩⟩
  obtain ⟨H, h, he⟩ := A.exists_mem_eq_sup ha edgeCount
  exact ⟨H, (mem_filter.mp h).2, he.symm⟩

theorem exists_exLink (n : ℕ) (ht : 2 ≤ t) :
    ∃ H : RGraph 3 (Fin n), HasPartiteLinks t H ∧ H.edges.card = exLink t n := by
  classical
  let A := (univ : Finset (RGraph 3 (Fin n))).filter (HasPartiteLinks t)
  have h0 : HasPartiteLinks t (emptyGraph 3 (Fin n)) :=
    fun _ => ⟨fun _ => ⟨0, by omega⟩, fun _ _ h => (notMem_empty _ h.2.2.2).elim⟩
  obtain ⟨H, h, he⟩ := A.exists_mem_eq_sup ⟨_, mem_filter.mpr ⟨mem_univ _, h0⟩⟩ edgeCount
  exact ⟨H, (mem_filter.mp h).2, he.symm⟩

/-! ## Projections and closure under links -/

theorem hasPartiteLinks_imp_daisyFree {H : RGraph 3 V} (h : HasPartiteLinks t H) :
    IsDaisyFree 3 t H := by
  intro S hS
  obtain ⟨i, rfl⟩ := card_eq_one.mp hS
  obtain ⟨col, hc⟩ := h i
  rintro ⟨K, hk, hK⟩
  have hle := card_le_card_of_injOn (s := K) (t := univ) col
    (fun _ _ => mem_univ _) (fun x hx y hy he => by
      by_contra hn
      exact hc x y (hK x hx y hy hn) he)
  simp [hk] at hle

theorem I3_symm (H : RGraph 3 V) (x y z : V) : I3 H x y z = I3 H y x z := by
  simp only [I3, I3Prop, insert_comm x y, ne_comm (a := x) (b := y), and_left_comm]

theorem I3_swap23 (H : RGraph 3 V) (x y z : V) : I3 H x y z = I3 H x z y := by
  simp only [I3, I3Prop, pair_comm y z, ne_comm (a := y) (b := z), and_left_comm]

theorem qxy_symm (H : RGraph 3 V) (x y : V) : qxy H x y = qxy H y x := by
  simp only [qxy, M3, I3_symm H x y]

/-- Every edge projects injectively, since its image still has full size. -/
theorem linkGraph_pullGraph {H : RGraph r V} {f : W → V} {S : Finset W} {x y : W}
    (h : linkGraph (pullGraph H f) S x y) :
    (S.image f).card = S.card ∧ linkGraph H (S.image f) (f x) (f y) := by
  obtain ⟨hxy, hxS, hyS, he⟩ := h
  obtain ⟨hc, he⟩ := mem_pullGraph.mp he
  rw [image_insert, image_insert] at he
  have hcard : (insert x (insert y S)).card = S.card + 2 := by
    rw [card_insert_of_notMem (by simp [hxy, hxS]), card_insert_of_notMem hyS]
  have hsize := H.uniform _ he
  have h1 := card_insert_le (f x) (insert (f y) (S.image f))
  have h2 := card_insert_le (f y) (S.image f)
  have h3 := card_image_le (s := S) (f := f)
  have hx : f x ∉ insert (f y) (S.image f) := fun h' => by
    have := card_insert_of_mem h'
    omega
  rw [mem_insert, not_or] at hx
  exact ⟨by omega, hx.1, hx.2, fun h' => by have := card_insert_of_mem h'; omega, he⟩

theorem pullGraph_daisyFree {H : RGraph r V} (ht : 2 ≤ t) (h : IsDaisyFree r t H)
    (f : W → V) : IsDaisyFree r t (pullGraph H f) := by
  rintro S hS ⟨K, hk, hK⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨y, hy, hne⟩ := exists_mem_ne (show 1 < K.card by omega) x
  have hc := (linkGraph_pullGraph (hK y hy x hx hne)).1
  apply h _ (hc.trans hS)
  refine ⟨K.image f, ?_, ?_⟩
  · rw [← hk, card_image_iff]
    intro a ha b hb he
    by_contra hn
    exact (linkGraph_pullGraph (hK a ha b hb hn)).2.1 he
  · intro a ha b hb hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact (linkGraph_pullGraph (hK i hi j hj (ne_of_apply_ne f hn))).2

theorem vertexLink_daisyFree {H : RGraph (r+1) V} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (h : IsDaisyFree (r+1) t H) (i : V) : IsDaisyFree r t (vertexLink H i) := by
  rintro S hS ⟨K, hk, hK⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨y, hy, hne⟩ := exists_mem_ne (show 1 < K.card by omega) x
  have hi := (mem_vertexLink.mp (hK y hy x hx hne).2.2.2).1
  simp only [mem_insert, not_or] at hi
  apply h (insert i S) (by rw [card_insert_of_notMem hi.2.2]; omega)
  refine ⟨K, hk, ?_⟩
  intro a ha b hb hn
  obtain ⟨_, h1, h2, he⟩ := hK a ha b hb hn
  obtain ⟨hne', he⟩ := mem_vertexLink.mp he
  simp only [mem_insert, not_or] at hne'
  rw [insert_comm i a, insert_comm i b] at he
  exact ⟨hn, by simp [h1, Ne.symm hne'.1], by simp [h2, Ne.symm hne'.2.1], he⟩

theorem vertexLink4_daisyFree {H : RGraph 4 V} (ht : 2 ≤ t) (h : IsDaisyFree 4 t H)
    (i : V) : IsDaisyFree 3 t (vertexLink4 H i) :=
  vertexLink_daisyFree (by decide) ht h i

/-! ## Degrees and ordered densities -/

def incidentCount (H : RGraph r V) (x : V) : ℕ :=
  (H.edges.filter (x ∈ ·)).card

def deg3 (H : RGraph 3 V) (x : V) : ℕ := incidentCount H x
def deg4 (H : RGraph 4 V) (x : V) : ℕ := incidentCount H x

theorem sum_incidentCount (H : RGraph r V) :
    ∑ x, incidentCount H x = r * H.edges.card := by
  calc
    _ = ∑ x : V, ∑ e ∈ H.edges, if x ∈ e then 1 else 0 := by
      simp [incidentCount]
    _ = ∑ _e ∈ H.edges, r := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← H.uniform e he]
      exact (card_eq_sum_ite (subset_univ e)).symm
    _ = _ := by simp [Nat.mul_comm]

theorem incidentCount_eq_link_card (H : RGraph (r+1) V) (x : V) :
    incidentCount H x = (vertexLink H x).edges.card := by
  unfold incidentCount
  refine card_bij' (fun e _ => e.erase x) (fun e _ => insert x e) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨he, hx⟩ := mem_filter.mp he
    exact mem_vertexLink.mpr ⟨notMem_erase _ _, by rwa [insert_erase hx]⟩
  · intro e he
    exact mem_filter.mpr ⟨(mem_vertexLink.mp he).2, mem_insert_self _ _⟩
  · exact fun _ he => insert_erase (mem_filter.mp he).2
  · exact fun _ he => erase_insert (mem_vertexLink.mp he).1

theorem deg4_eq_vertexLink4_card (H : RGraph 4 V) (i : V) :
    deg4 H i = (vertexLink4 H i).edges.card :=
  incidentCount_eq_link_card H i

/-- Each completion of the ordered pair corresponds to a singleton in the iterated link. -/
private theorem sum_I3_eq_link_degree (H : RGraph 3 V) (x y : V) :
    ∑ z, I3 H x y z = (incidentCount (vertexLink H x) y : ℝ) := by
  unfold I3
  rw [sum_boole, incidentCount_eq_link_card]
  have hmem (z : V) : I3Prop H x y z ↔
      {z} ∈ (vertexLink (vertexLink H x) y).edges := by
    simp [I3Prop, and_assoc, and_left_comm]
  congr 1
  refine card_bij (fun z _ => {z}) ?_ ?_ ?_
  · exact fun z hz => (hmem z).mp (mem_filter.mp hz).2
  · intro z _ w _ h
    simpa using h
  · intro e he
    obtain ⟨z, rfl⟩ := card_eq_one.mp ((vertexLink (vertexLink H x) y).uniform e he)
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, (hmem z).mpr he⟩, rfl⟩

theorem dx_eq_degree (H : RGraph 3 V) (x : V) :
    dx H x = 2 * (deg3 H x : ℝ) / (Fintype.card V : ℝ)^2 := by
  unfold dx deg3
  simp_rw [sum_I3_eq_link_degree]
  rw [← Nat.cast_sum, sum_incidentCount, incidentCount_eq_link_card H]
  norm_num

theorem dbar_eq_ordered_density (H : RGraph 3 V) :
    dbar H = 6 * (H.edges.card : ℝ) / (Fintype.card V : ℝ)^3 := by
  unfold dbar
  simp_rw [dx_eq_degree, deg3, div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, ← Nat.cast_sum, sum_incidentCount]
  push_cast
  ring

/-! ## Independent cloning -/

/-- Replacing `y` by a clone of `x` keeps all edges avoiding `y` and gives a new edge
through `y` for each old edge containing `x` but not `y`. -/
private theorem exclusive_degree_le {H : RGraph r (Fin n)} (ht : 2 ≤ t)
    (h : IsDaisyFree r t H) (hmax : H.edges.card = exDaisy r t n) (x y : Fin n) :
    ((H.edges.filter (x ∈ ·)).filter (y ∉ ·)).card ≤ incidentCount H y := by
  let f : Fin n → Fin n := fun z => if z = y then x else z
  let G := pullGraph H f
  have hfix (e : Finset (Fin n)) (hy : y ∉ e) : e.image f = e := by
    refine (image_congr (g := id) ?_).trans image_id
    intro z hz
    exact ite_eq_right (show z ≠ y from fun he => hy (he ▸ hz))
  have hkeep : (H.edges.filter (y ∉ ·)).card ≤ (G.edges.filter (y ∉ ·)).card := by
    apply card_le_card
    intro e he
    obtain ⟨he, hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_pullGraph.mpr ⟨H.uniform e he, by rwa [hfix e hy]⟩, hy⟩
  let A := (H.edges.filter (x ∈ ·)).filter (y ∉ ·)
  let clone (e : Finset (Fin n)) := insert y (e.erase x)
  have horig (e) (he : e ∈ A) : (clone e).image f = e := by
    obtain ⟨hx, hy⟩ := mem_filter.mp he
    have hye : y ∉ e.erase x := fun hmem => hy (mem_of_mem_erase hmem)
    rw [show clone e = insert y (e.erase x) from rfl, image_insert, hfix _ hye,
      show f y = x by simp [f], insert_erase (mem_filter.mp hx).2]
  have hnew : A.card ≤ (G.edges.filter (y ∈ ·)).card := by
    refine card_le_card_of_injOn clone ?_ ?_
    · intro e he
      obtain ⟨hx, hy⟩ := mem_filter.mp he
      obtain ⟨hedge, hx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_pullGraph.mpr ⟨?_, by rwa [horig e he]⟩, mem_insert_self _ _⟩
      have hye : y ∉ e.erase x := fun hmem => hy (mem_of_mem_erase hmem)
      exact (card_insert_of_notMem hye).trans ((card_erase_add_one hx).trans (H.uniform e hedge))
    · intro e he e' he' heq
      exact (horig e he).symm.trans ((congrArg (image f) heq).trans (horig e' he'))
  have hle := Nat.add_le_add hnew hkeep
  rw [card_filter_add_card_filter_not] at hle
  have hG : G.edges.card ≤ H.edges.card := by
    rw [hmax]
    exact edgeCount_le_exDaisy (pullGraph_daisyFree ht h f)
  have htotal := hle.trans hG
  rw [← card_filter_add_card_filter_not (s := H.edges) (y ∈ ·)] at htotal
  exact Nat.le_of_add_le_add_right htotal

/-- Deleting a fixed pair injects its incident edges into the possible completions. -/
private theorem pair_count_le (hn : 2 ≤ n) (H : RGraph r (Fin n)) {x y : Fin n} (hxy : x ≠ y) :
    ((H.edges.filter (x ∈ ·)).filter (y ∈ ·)).card ≤ (n - 2).choose (r - 2) := by
  let P : Finset (Fin n) := {x, y}
  let B := (H.edges.filter (x ∈ ·)).filter (y ∈ ·)
  have hP : P.card = 2 := card_pair hxy
  have hsub (e) (he : e ∈ B) : P ⊆ e := by
    obtain ⟨hx, hy⟩ := mem_filter.mp he
    exact insert_subset_iff.mpr ⟨(mem_filter.mp hx).2, singleton_subset_iff.mpr hy⟩
  have hsize : (univ \ P).card = n - 2 := by
    apply Nat.add_right_cancel (m := 2)
    rw [Nat.sub_add_cancel hn, ← hP, card_sdiff_add_card_eq_card (subset_univ P),
      card_univ, Fintype.card_fin]
  rw [← hsize, ← card_powersetCard]
  refine card_le_card_of_injOn (fun e => e \ P) ?_ ?_
  · intro e he
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ e) (Subset.refl P), ?_⟩
    rw [card_sdiff_of_subset (hsub e he), hP, H.uniform e (mem_filter.mp (mem_filter.mp he).1).1]
  · intro e he e' he' heq
    exact (union_sdiff_of_subset (hsub e he)).symm.trans
      ((congrArg (P ∪ ·) heq).trans (union_sdiff_of_subset (hsub e' he')))

private theorem cloning_degree_spread {H : RGraph r (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree r t H) (hmax : H.edges.card = exDaisy r t n) (x y : Fin n) :
    |(incidentCount H x : ℝ) - incidentCount H y| ≤ ((n - 2).choose (r - 2) : ℝ) := by
  have bound (a b : Fin n) : (incidentCount H a : ℝ) - incidentCount H b ≤
      ((n - 2).choose (r - 2) : ℝ) := by
    by_cases hab : a = b
    · rw [hab, sub_self]
      positivity
    rw [sub_le_iff_le_add]
    norm_cast
    have hle := Nat.add_le_add (pair_count_le hn H hab) (exclusive_degree_le ht h hmax a b)
    rwa [card_filter_add_card_filter_not] at hle
  exact abs_sub_le_iff.mpr ⟨bound x y, bound y x⟩

theorem cloning_degree_spread_3 {H : RGraph 3 (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree 3 t H) (hmax : H.edges.card = exDaisy 3 t n) (x y : Fin n) :
    |(deg3 H x : ℝ) - deg3 H y| ≤ (n : ℝ) - 2 := by
  simpa [deg3, Nat.cast_sub hn] using cloning_degree_spread ht hn h hmax x y

theorem cloning_degree_spread_4 {H : RGraph 4 (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree 4 t H) (hmax : H.edges.card = exDaisy 4 t n) (x y : Fin n) :
    |(deg4 H x : ℝ) - deg4 H y| ≤ ((n - 2).choose 2 : ℝ) := by
  exact cloning_degree_spread ht hn h hmax x y

/-! ## Pointwise estimates relative to the mean -/

theorem orderedDensity4_eq_mean_degree (H : RGraph 4 V) :
    orderedDensity4 H =
      (∑ i, 6 * (deg4 H i : ℝ) / (Fintype.card V : ℝ)^3) / Fintype.card V := by
  unfold orderedDensity4
  simp_rw [deg4, div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, ← Nat.cast_sum, sum_incidentCount]
  push_cast
  ring

private theorem deviation_le_of_spread (hn : 0 < (n : ℝ)) (f : Fin n → ℝ) (x : Fin n)
    {B : ℝ} (h : ∀ y, |f x - f y| ≤ B) :
    |f x - (∑ y, f y) / (n : ℝ)| ≤ B := by
  have hmean : f x - (∑ y, f y) / (n : ℝ) = (∑ y, (f x - f y)) / (n : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hmean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc
    _ ≤ ∑ y, |f x - f y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Fin n, B := sum_le_sum fun y _ => h y
    _ = _ := by simp [mul_comm]

theorem cloning_dx_sub_dbar_le {H : RGraph 3 (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree 3 t H) (hmax : H.edges.card = exDaisy 3 t n) (x : Fin n) :
    |dx H x - dbar H| ≤ 2 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [dbar, Fintype.card_fin]
  apply deviation_le_of_spread hn' (dx H) x
  intro y
  rw [dx_eq_degree, dx_eq_degree, Fintype.card_fin, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < (n : ℝ)^2)]
  calc
    _ ≤ 2 * (n : ℝ) / (n : ℝ)^2 := by
      gcongr
      exact (cloning_degree_spread_3 ht hn h hmax x y).trans (sub_le_self _ (by norm_num))
    _ = _ := by field_simp

theorem cloning_link_density_4_le {H : RGraph 4 (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree 4 t H) (hmax : H.edges.card = exDaisy 4 t n) (i : Fin n) :
    |6 * (deg4 H i : ℝ) / (n : ℝ)^3 - orderedDensity4 H| ≤ 3 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [orderedDensity4_eq_mean_degree, Fintype.card_fin]
  apply deviation_le_of_spread hn' (fun j => 6 * (deg4 H j : ℝ) / (n : ℝ)^3) i
  intro j
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_pos (by positivity : 0 < (n : ℝ)^3)]
  have hchoose : ((n - 2).choose 2 : ℝ) ≤ (n : ℝ)^2 / 2 := by
    refine (Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le n 2))).trans ?_
    simpa [Nat.factorial_two] using (Nat.choose_le_pow_div (α := ℝ) 2 n)
  calc
    _ ≤ 6 * ((n : ℝ)^2 / 2) / (n : ℝ)^3 := by
      gcongr
      exact (cloning_degree_spread_4 ht hn h hmax i j).trans hchoose
    _ = _ := by
      field_simp
      ring

/-! ## Ordinary densities and averaging -/

theorem pullGraph_partite {H : RGraph 3 V} (h : HasPartiteLinks t H)
    (f : W → V) : HasPartiteLinks t (pullGraph H f) := by
  intro x
  obtain ⟨col, hc⟩ := h (f x)
  refine ⟨col ∘ f, fun y z he => hc _ _ ?_⟩
  simpa only [image_singleton] using (linkGraph_pullGraph he).2

theorem edgeCount_le_exLink {H : RGraph 3 (Fin n)} (h : HasPartiteLinks t H) :
    H.edges.card ≤ exLink t n := by
  classical
  unfold exLink
  exact le_sup (f := edgeCount) (mem_filter.mpr ⟨mem_univ H, h⟩)

/-- Relabel the vertices other than i by Fin n. -/
theorem delete_card (H : RGraph r (Fin (n+1))) (i : Fin (n+1)) :
    (H.edges.filter (i ∉ ·)).card = (pullGraph H i.succAbove).edges.card := by
  classical
  symm
  apply card_bij (fun e _ => e.image i.succAbove)
  · intro e he
    refine mem_filter.mpr ⟨(mem_pullGraph.mp he).2, ?_⟩
    rintro h
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    exact i.succAbove_ne j hj
  · exact fun _ _ _ _ h => image_injective Fin.succAbove_right_injective h
  · intro e he
    obtain ⟨he, hi⟩ := mem_filter.mp he
    let d := e.preimage i.succAbove Fin.succAbove_right_injective.injOn
    have hd : d.image i.succAbove = e := by
      unfold d
      rw [image_preimage]
      exact filter_true_of_mem fun x hx =>
        Fin.exists_succAbove_eq (show x ≠ i from fun h => hi (h ▸ hx))
    refine ⟨d, mem_pullGraph.mpr ⟨?_, hd.symm ▸ he⟩, hd⟩
    rw [← card_image_of_injective d (Fin.succAbove_right_injective (p := i)), hd, H.uniform _ he]

private theorem deletion_averaging (H : RGraph r (Fin (n+1))) (b : ℕ)
    (hb : ∀ i : Fin (n+1), (pullGraph H i.succAbove).edges.card ≤ b) :
    H.edges.card * (n+1-r) ≤ b * (n+1) := by
  calc
    _ = ∑ i : Fin (n+1), (H.edges.filter (i ∉ ·)).card := by
      simp only [card_filter]
      rw [sum_comm]
      symm
      apply sum_const_nat
      intro e he
      rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _),
        card_univ, Fintype.card_fin, H.uniform _ he]
    _ ≤ ∑ _ : Fin (n+1), b := sum_le_sum fun i _ => (delete_card H i).le.trans (hb i)
    _ = _ := by simp [mul_comm]

private theorem averaging_ratio {a b : ℕ} (hn : r ≤ n)
    (h : a * (n+1-r) ≤ b * (n+1)) :
    (a : ℝ) / (n+1).choose r ≤ (b : ℝ) / n.choose r := by
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (show r ≤ n+1 by omega))
    (by exact_mod_cast Nat.choose_pos hn)]
  suffices a * n.choose r ≤ b * (n+1).choose r by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
  rw [mul_assoc a, Nat.choose_mul_succ_eq]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left ((n+1).choose r) h

def daisyDensity (r t n : ℕ) : ℝ := (exDaisy r t n : ℝ) / n.choose r
def linkDensity (t n : ℕ) : ℝ := (exLink t n : ℝ) / n.choose 3

theorem exDaisy_ratio_antitone (ht : 2 ≤ t) (hn : r ≤ n) :
    daisyDensity r t (n+1) ≤ daisyDensity r t n := by
  classical
  apply averaging_ratio hn
  rw [← Nat.le_div_iff_mul_le (show 0 < n+1-r by omega)]
  apply Finset.sup_le
  intro H hH
  rw [Nat.le_div_iff_mul_le (show 0 < n+1-r by omega)]
  exact deletion_averaging H _ fun i =>
    edgeCount_le_exDaisy (pullGraph_daisyFree ht (mem_filter.mp hH).2 i.succAbove)

theorem exLink_ratio_antitone (t : ℕ) (hn : 3 ≤ n) :
    linkDensity t (n+1) ≤ linkDensity t n := by
  classical
  apply averaging_ratio hn
  rw [← Nat.le_div_iff_mul_le (show 0 < n+1-3 by omega)]
  apply Finset.sup_le
  intro H hH
  rw [Nat.le_div_iff_mul_le (show 0 < n+1-3 by omega)]
  exact deletion_averaging H _ fun i =>
    edgeCount_le_exLink (pullGraph_partite (mem_filter.mp hH).2 i.succAbove)

def piDaisy (r t : ℕ) : ℝ := Filter.lim (Filter.map (daisyDensity r t) atTop)
def piLink (t : ℕ) : ℝ := Filter.lim (Filter.map (linkDensity t) atTop)

/-- Indexing the tail by n + r omits orders with zero binomial denominator. -/
private theorem tendsto_tail_inf {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n)
    (hm : ∀ ⦃n⦄, r ≤ n → f (n+1) ≤ f n) :
    Tendsto f atTop (𝓝 (⨅ n : ℕ, f (n+r))) := by
  rw [← tendsto_add_atTop_iff_nat r]
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    rw [show n+1+r = n+r+1 by omega]
    exact hm (by omega)
  · exact ⟨0, by rintro _ ⟨i, rfl⟩; exact hn _⟩

theorem piDaisy_eq_iInf (r : ℕ) (ht : 2 ≤ t) :
    piDaisy r t = ⨅ n : ℕ, daisyDensity r t (n+r) :=
  (tendsto_tail_inf (f := daisyDensity r t) (fun n => by unfold daisyDensity; positivity)
    (fun _ => exDaisy_ratio_antitone ht)).limUnder_eq

theorem piLink_eq_iInf (t : ℕ) : piLink t = ⨅ n : ℕ, linkDensity t (n+3) :=
  (tendsto_tail_inf (f := linkDensity t) (fun n => by unfold linkDensity; positivity)
    (fun _ => exLink_ratio_antitone t)).limUnder_eq

theorem tendsto_piDaisy (r : ℕ) (ht : 2 ≤ t) :
    Tendsto (daisyDensity r t) atTop (𝓝 (piDaisy r t)) := by
  rw [piDaisy_eq_iInf r ht]
  exact tendsto_tail_inf (fun n => by unfold daisyDensity; positivity)
    (fun _ => exDaisy_ratio_antitone ht)

theorem tendsto_piLink (t : ℕ) : Tendsto (linkDensity t) atTop (𝓝 (piLink t)) := by
  rw [piLink_eq_iInf]
  exact tendsto_tail_inf (fun n => by unfold linkDensity; positivity)
    (fun _ => exLink_ratio_antitone t)

theorem piLink_le_piDaisy3 (ht : 2 ≤ t) : piLink t ≤ piDaisy 3 t := by
  classical
  apply le_of_tendsto_of_tendsto' (tendsto_piLink t) (tendsto_piDaisy 3 ht)
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  exact fun _ h => edgeCount_le_exDaisy (hasPartiteLinks_imp_daisyFree (mem_filter.mp h).2)

/-! ## Reduction of ordinary density by vertex links -/

theorem daisyDensity_succ_le (hr : 3 ≤ r) (ht : 2 ≤ t) (hn : r ≤ n) :
    daisyDensity (r+1) t (n+1) ≤ daisyDensity r t n := by
  classical
  have hcount : exDaisy (r+1) t (n+1) * (r+1) ≤ (n+1) * exDaisy r t n := by
    rw [← Nat.le_div_iff_mul_le (by omega : 0 < r+1)]
    apply Finset.sup_le
    intro H hH
    have h := (mem_filter.mp hH).2
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r+1), mul_comm, edgeCount, ← sum_incidentCount]
    calc
      _ ≤ ∑ _i : Fin (n+1), exDaisy r t n := by
        apply sum_le_sum
        intro i _
        have hi : ((vertexLink H i).edges.filter (i ∉ ·)) = (vertexLink H i).edges :=
          filter_eq_self.mpr fun _ he => (mem_vertexLink.mp he).1
        rw [incidentCount_eq_link_card, ← hi, delete_card]
        exact edgeCount_le_exDaisy
          (pullGraph_daisyFree ht (vertexLink_daisyFree (by omega) ht h i) i.succAbove)
      _ = _ := by simp
  unfold daisyDensity
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hn))
    (by exact_mod_cast Nat.choose_pos hn)]
  suffices exDaisy (r+1) t (n+1) * n.choose r ≤ exDaisy r t n * (n+1).choose (r+1) by
    exact_mod_cast this
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  rw [mul_assoc (exDaisy r t n), ← Nat.add_one_mul_choose_eq]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_right (n.choose r) hcount

theorem piDaisy_succ_le (hr : 3 ≤ r) (ht : 2 ≤ t) : piDaisy (r+1) t ≤ piDaisy r t := by
  apply le_of_tendsto_of_tendsto ((tendsto_piDaisy (r+1) ht).comp (tendsto_add_atTop_nat 1))
    (tendsto_piDaisy r ht)
  filter_upwards [eventually_ge_atTop r] with n hn
  exact daisyDensity_succ_le hr ht hn

theorem piDaisy_antitone {j : ℕ} (hj : 3 ≤ j) (hjr : j ≤ r) (ht : 2 ≤ t) :
    piDaisy r t ≤ piDaisy j t := by
  induction r, hjr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hjr ih => exact (piDaisy_succ_le (hj.trans hjr) ht).trans ih

/-! ## Weighted sampling and independent blow-ups -/

theorem I3_pullGraph (H : RGraph 3 V) (f : W → V) (x y z : W) :
    I3 (pullGraph H f) x y z = I3 H (f x) (f y) (f z) := by
  have h : I3Prop (pullGraph H f) x y z ↔ I3Prop H (f x) (f y) (f z) := by
    simp only [I3Prop, mem_pullGraph, image_insert, image_singleton, card_triple_eq_three_iff]
    constructor
    · rintro ⟨_, _, _, _, he⟩
      obtain ⟨ha, hb, hc⟩ := card_triple_eq_three_iff.mp (H.uniform _ he)
      exact ⟨ha, hb, hc, he⟩
    · rintro ⟨ha, hb, hc, he⟩
      have hp := And.intro (ne_of_apply_ne f ha)
        (And.intro (ne_of_apply_ne f hb) (ne_of_apply_ne f hc))
      exact ⟨hp.1, hp.2.1, hp.2.2, hp, he⟩
  simp only [I3, h]

theorem dbar_eq_sum (H : RGraph 3 V) :
    dbar H = (∑ x, ∑ y, ∑ z, I3 H x y z) / (Fintype.card V : ℝ)^3 := by
  simp only [dbar, dx, div_eq_mul_inv, ← sum_mul]
  ring

/-- Use exactly b x copies of x, allowing empty classes. -/
def classProjection (b : V → ℕ) : Fin (∑ x, b x) → V :=
  fun i => ((Fintype.equivFinOfCardEq
    (show Fintype.card (Σ x : V, Fin (b x)) = ∑ x, b x by simp [Fintype.card_sigma])).symm i).1

omit [DecidableEq V] in
theorem sum_classProjection (b : V → ℕ) (g : V → ℝ) :
    ∑ i, g (classProjection b i) = ∑ x, (b x : ℝ) * g x := by
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Σ x : V, Fin (b x)) = ∑ x, b x by simp [Fintype.card_sigma])).symm
  exact (e.sum_comp (fun p => g p.1)).trans (by simp [Fintype.sum_sigma])

theorem dbar_blowup (H : RGraph 3 V) (b : V → ℕ) :
    dbar (pullGraph H (classProjection b)) =
    ∑ x, ∑ y, ∑ z, I3 H x y z * ((b x : ℝ) / (∑ i, b i : ℕ)) *
      ((b y : ℝ) / (∑ i, b i : ℕ)) * ((b z : ℝ) / (∑ i, b i : ℕ)) := by
  rw [dbar_eq_sum, Fintype.card_fin]
  simp_rw [I3_pullGraph]
  rw [sum_classProjection b (fun x => ∑ j, ∑ k, I3 H x (classProjection b j) (classProjection b k))]
  have h₂ (x : V) := sum_classProjection b (fun y => ∑ k, I3 H x y (classProjection b k))
  have h₃ (x y : V) := sum_classProjection b (I3 H x y)
  simp_rw [h₂, h₃]
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

theorem dbar_le_daisyDensity {H : RGraph 3 (Fin n)} (h : IsDaisyFree 3 t H) (hn : 3 ≤ n) :
    dbar H ≤ daisyDensity 3 t n := by
  rw [dbar_eq_ordered_density, Fintype.card_fin, daisyDensity]
  have hfac : 6 * n.choose 3 ≤ n^3 := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] using
      Nat.descFactorial_le_pow n 3
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.choose_pos hn)]
  have he := Nat.mul_le_mul (edgeCount_le_exDaisy h) hfac
  rw [← mul_assoc, mul_comm H.edges.card 6] at he
  exact_mod_cast he

/-- (W), with the ambient probability factor already absorbed into each weight. -/
theorem weighted_density_le_pi3 {H : RGraph 3 V} (ht : 2 ≤ t) (h : IsDaisyFree 3 t H)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    (∑ x, ∑ y, ∑ z, I3 H x y z * w x * w y * w z) ≤ piDaisy 3 t := by
  let b (u : ℝ) (x : V) := ⌊w x * u⌋₊
  let m (u : ℝ) := ∑ x, b u x
  have hb (x : V) : Tendsto (fun u => (b u x : ℝ) / u) atTop (𝓝 (w x)) :=
    tendsto_nat_floor_mul_div_atTop (hw x)
  have hm : Tendsto (fun u => (m u : ℝ) / u) atTop (𝓝 1) := by
    have hl := tendsto_finsetSum univ (fun x _ => hb x)
    simpa only [m, Nat.cast_sum, div_eq_mul_inv, sum_mul, hw1] using hl
  have hm' : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hm.pos_mul_atTop zero_lt_one tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_mul_cancel₀ _ hu.ne'
  have hratio (x : V) : Tendsto (fun u => (b u x : ℝ) / m u) atTop (𝓝 (w x)) := by
    have hl := (hb x).div hm one_ne_zero
    rw [div_one] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_div_div_cancel_right₀ hu.ne' _ _
  have hl : Tendsto (fun u => dbar (pullGraph H (classProjection (b u)))) atTop
      (𝓝 (∑ x, ∑ y, ∑ z, I3 H x y z * w x * w y * w z)) := by
    simp_rw [dbar_blowup]
    refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      tendsto_finsetSum _ fun z _ => ?_
    exact (((hratio x).const_mul (I3 H x y z)).mul (hratio y)).mul (hratio z)
  apply le_of_tendsto_of_tendsto hl ((tendsto_piDaisy 3 ht).comp hm')
  filter_upwards [hm'.eventually (eventually_ge_atTop 3)] with u hu
  exact dbar_le_daisyDensity (pullGraph_daisyFree ht h (classProjection (b u))) hu

theorem ordered_density_le_pi3 [Nonempty V] {H : RGraph 3 V} (ht : 2 ≤ t)
    (h : IsDaisyFree 3 t H) :
    6 * (H.edges.card : ℝ) / (Fintype.card V : ℝ)^3 ≤ piDaisy 3 t := by
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  rw [← dbar_eq_ordered_density, dbar_eq_sum]
  have hw := weighted_density_le_pi3 ht h (fun _ => 1 / (Fintype.card V : ℝ))
    (fun _ => by positivity) (by simp [hn.ne'])
  simp only [div_eq_mul_inv, ← sum_mul, one_mul] at hw ⊢
  convert hw using 1
  ring

/-! ## Ordered sampling on extremal sequences -/

theorem I4_eq_vertexLink4 (H : RGraph 4 V) (w x y z : V) :
    I4 H w x y z = I3 (vertexLink4 H w) x y z := by
  simp [I4, I3, I3Prop, vertexLink4, and_assoc, and_left_comm]

theorem dbar_vertexLink4 (H : RGraph 4 V) (i : V) :
    dbar (vertexLink4 H i) = 6 * (deg4 H i : ℝ) / (Fintype.card V : ℝ)^3 := by
  rw [dbar_eq_ordered_density, deg4_eq_vertexLink4_card]

theorem cloning_vertexLink4_le {H : RGraph 4 (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree 4 t H) (hmax : H.edges.card = exDaisy 4 t n) (i : Fin n) :
    |dbar (vertexLink4 H i) - orderedDensity4 H| ≤ 3 / (n : ℝ) := by
  rw [dbar_vertexLink4, Fintype.card_fin]
  exact cloning_link_density_4_le ht hn h hmax i

theorem cloning_max_dx_sub_dbar_le {H : RGraph 3 (Fin n)} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (h : IsDaisyFree 3 t H) (hmax : H.edges.card = exDaisy 3 t n) :
    (⨆ x, |dx H x - dbar H|) ≤ 2 / (n : ℝ) :=
  Real.iSup_le (cloning_dx_sub_dbar_le ht hn h hmax) (by positivity)

theorem tendsto_max_dx_sub_dbar (ht : 2 ≤ t) (H : ∀ n, RGraph 3 (Fin n))
    (h : ∀ᶠ n in atTop, IsDaisyFree 3 t (H n) ∧ (H n).edges.card = exDaisy 3 t n) :
    Tendsto (fun n => ⨆ x, |dx (H n) x - dbar (H n)|) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    (Eventually.of_forall fun n => Real.iSup_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [h, eventually_ge_atTop 2] with n hh hn
  exact cloning_max_dx_sub_dbar_le ht hn hh.1 hh.2

/-- The probability of distinct coordinates tends to one in fixed uniformity. -/
theorem tendsto_distinct_ratio (r : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial r : ℝ) / (n : ℝ)^r) atTop (𝓝 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hl := ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).const_sub 1).mul ih
    rw [sub_zero, one_mul] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with n hr hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hr, pow_succ]
    field_simp

theorem tendsto_ordered_extremal (r : ℕ) (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ => (r.factorial : ℝ) * exDaisy r t n / (n : ℝ)^r)
      atTop (𝓝 (piDaisy r t)) := by
  have hl := (tendsto_piDaisy r ht).mul (tendsto_distinct_ratio r)
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop r] with n hn
  have hc : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [daisyDensity, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    ← mul_div_assoc, mul_comm (r.factorial : ℝ) (n.choose r : ℝ), ← mul_assoc,
    div_mul_cancel₀ _ hc.ne', mul_comm]

theorem tendsto_max_dx_sub_pi3 (ht : 2 ≤ t) (H : ∀ n, RGraph 3 (Fin n))
    (h : ∀ᶠ n in atTop, IsDaisyFree 3 t (H n) ∧ (H n).edges.card = exDaisy 3 t n) :
    Tendsto (fun n => ⨆ x, |dx (H n) x - piDaisy 3 t|) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => dbar (H n)) atTop (𝓝 (piDaisy 3 t)) := by
    apply (tendsto_ordered_extremal 3 ht).congr'
    filter_upwards [h] with n hn
    rw [dbar_eq_ordered_density, Fintype.card_fin, hn.2]
    norm_num [Nat.factorial]
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).add ((hd.sub_const (piDaisy 3 t)).abs)
  rw [sub_self, abs_zero, add_zero] at hl
  refine tendsto_const_nhds.squeeze' hl
    (Eventually.of_forall fun n => Real.iSup_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [h, eventually_ge_atTop 2] with n hh hn
  apply Real.iSup_le _ (by positivity)
  intro x
  exact (abs_sub_le _ (dbar (H n)) _).trans
    (add_le_add_left (cloning_dx_sub_dbar_le ht hn hh.1 hh.2 x) _)

/-! ## Positive codegrees -/

/-- The number of vertices completing a face to an edge. -/
def codegree (H : RGraph r V) (F : Finset V) : ℕ :=
  (univ.filter fun v => v ∉ F ∧ insert v F ∈ H.edges).card

theorem codegree_pos_iff {H : RGraph r V} {F : Finset V} :
    0 < codegree H F ↔ ∃ v ∉ F, insert v F ∈ H.edges := by
  simp [codegree, card_pos, Finset.Nonempty]

theorem card_of_codegree_pos {H : RGraph r V} {F : Finset V}
    (h : 0 < codegree H F) : F.card + 1 = r := by
  obtain ⟨v, hv, he⟩ := codegree_pos_iff.mp h
  rw [← card_insert_of_notMem hv, H.uniform _ he]

def positiveCodegrees (H : RGraph r V) : Set ℕ :=
  {d | ∃ F : Finset V, F.card = r - 1 ∧ 0 < codegree H F ∧ d = codegree H F}

/-- The minimum positive codegree, with value zero when there are no positive faces. -/
def minPosCodegree (H : RGraph r V) : ℕ := sInf (positiveCodegrees H)

theorem minPosCodegree_eq_zero {H : RGraph r V} (h : positiveCodegrees H = ∅) :
    minPosCodegree H = 0 := by
  rw [minPosCodegree, h, Nat.sInf_empty]

theorem minPosCodegree_of_empty {H : RGraph r V} (he : H.edges = ∅) :
    minPosCodegree H = 0 := by
  apply minPosCodegree_eq_zero
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro d ⟨F, _, hp, _⟩
  obtain ⟨v, _, hv⟩ := codegree_pos_iff.mp hp
  simp [he] at hv

theorem positiveCodegrees_nonempty {H : RGraph r V} (hr : 0 < r)
    (hne : H.edges.Nonempty) : (positiveCodegrees H).Nonempty := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by rwa [H.uniform _ he])
  refine ⟨_, e.erase v, by rw [card_erase_of_mem hv, H.uniform _ he], ?_, rfl⟩
  exact codegree_pos_iff.mpr ⟨v, notMem_erase _ _, by rwa [insert_erase hv]⟩

theorem minPosCodegree_le {H : RGraph r V} {F : Finset V}
    (hF : F.card = r - 1) (h : 0 < codegree H F) :
    minPosCodegree H ≤ codegree H F :=
  Nat.sInf_le (s := positiveCodegrees H) ⟨F, hF, h, rfl⟩

theorem minPosCodegree_le_of_pos {H : RGraph r V} {F : Finset V}
    (h : 0 < codegree H F) : minPosCodegree H ≤ codegree H F :=
  minPosCodegree_le (by rw [← card_of_codegree_pos h, Nat.add_sub_cancel]) h

theorem le_minPosCodegree_iff {H : RGraph r V} {d : ℕ} (hr : 0 < r)
    (hne : H.edges.Nonempty) :
    d ≤ minPosCodegree H ↔
      ∀ F : Finset V, F.card = r - 1 → 0 < codegree H F → d ≤ codegree H F := by
  refine ⟨fun hd _ hF hp => hd.trans (minPosCodegree_le hF hp), fun h => ?_⟩
  apply le_csInf (positiveCodegrees_nonempty hr hne)
  rintro _ ⟨F, hF, hp, rfl⟩
  exact h F hF hp

theorem minPosCodegree_pos {H : RGraph r V} (hr : 0 < r) (hne : H.edges.Nonempty) :
    0 < minPosCodegree H :=
  (le_minPosCodegree_iff (d := 1) hr hne).mpr fun _ _ h => h

theorem minPosCodegree_le_card (H : RGraph r V) : minPosCodegree H ≤ Fintype.card V := by
  rcases (positiveCodegrees H).eq_empty_or_nonempty with h | h
  · rw [minPosCodegree_eq_zero h]
    exact Nat.zero_le _
  obtain ⟨_, F, hF, hp, rfl⟩ := h
  exact (minPosCodegree_le hF hp).trans (card_le_univ _)

/-! ## Finite maxima and the supremum over finite examples -/

open scoped Classical in
/-- The best minimum positive codegree at order `n`, or zero if there is no example. -/
def maxPosCodegree (r t n : ℕ) : ℕ :=
  ((univ : Finset (RGraph r (Fin n))).filter fun H =>
    H.edges.Nonempty ∧ IsDaisyFree r t H).sup minPosCodegree

def maxPosCodegreeRatio (r t : ℕ) : Set ℝ :=
  {x | ∃ (n : ℕ) (H : RGraph r (Fin n)), H.edges.Nonempty ∧ IsDaisyFree r t H ∧
    x = (minPosCodegree H : ℝ) / n}

def gammaPlus (r t : ℕ) : ℝ := sSup (maxPosCodegreeRatio r t)

theorem minPosCodegree_le_maxPosCodegree {H : RGraph r (Fin n)}
    (hne : H.edges.Nonempty) (h : IsDaisyFree r t H) :
    minPosCodegree H ≤ maxPosCodegree r t n := by
  classical
  unfold maxPosCodegree
  exact le_sup (f := minPosCodegree) (mem_filter.mpr ⟨mem_univ _, hne, h⟩)

theorem maxPosCodegreeRatio_bddAbove (r t : ℕ) : BddAbove (maxPosCodegreeRatio r t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, H, _, _, rfl⟩
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast (show minPosCodegree H ≤ n by simpa using minPosCodegree_le_card H)

theorem gammaPlus_nonneg (r t : ℕ) : 0 ≤ gammaPlus r t := by
  apply Real.sSup_nonneg
  rintro _ ⟨n, H, _, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem minPosCodegree_div_le_gammaPlus {H : RGraph r (Fin n)}
    (hne : H.edges.Nonempty) (h : IsDaisyFree r t H) :
    (minPosCodegree H : ℝ) / n ≤ gammaPlus r t :=
  le_csSup (maxPosCodegreeRatio_bddAbove r t) ⟨n, H, hne, h, rfl⟩

theorem maxPosCodegree_div_le_gammaPlus (r t n : ℕ) :
    (maxPosCodegree r t n : ℝ) / n ≤ gammaPlus r t := by
  classical
  let S := (univ : Finset (RGraph r (Fin n))).filter fun H =>
    H.edges.Nonempty ∧ IsDaisyFree r t H
  change ((S.sup minPosCodegree : ℕ) : ℝ) / n ≤ gammaPlus r t
  rcases S.eq_empty_or_nonempty with h | h
  · simpa [h] using gammaPlus_nonneg r t
  obtain ⟨H, hH, heq⟩ := S.exists_mem_eq_sup h minPosCodegree
  obtain ⟨hne, hd⟩ := (mem_filter.mp hH).2
  rw [heq]
  exact minPosCodegree_div_le_gammaPlus hne hd

theorem gammaPlus_eq_sup (r t : ℕ) :
    gammaPlus r t = ⨆ n : ℕ, (maxPosCodegree r t n : ℝ) / n := by
  have hb : BddAbove (Set.range fun n : ℕ => (maxPosCodegree r t n : ℝ) / n) :=
    ⟨gammaPlus r t, by rintro _ ⟨n, rfl⟩; exact maxPosCodegree_div_le_gammaPlus r t n⟩
  refine le_antisymm (Real.sSup_le ?_ (Real.iSup_nonneg fun _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (ciSup_le (maxPosCodegree_div_le_gammaPlus r t))
  rintro _ ⟨n, H, hne, h, rfl⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (minPosCodegree_le_maxPosCodegree hne h))
    (Nat.cast_nonneg n)).trans (le_ciSup hb n)

/-! ## Independent blow-ups -/

theorem codegree_pos_image_of_pullGraph {H : RGraph r V} {f : W → V} {F : Finset W}
    (hp : 0 < codegree (pullGraph H f) F) : 0 < codegree H (F.image f) := by
  have hsize := card_of_codegree_pos hp
  obtain ⟨v, _, he⟩ := codegree_pos_iff.mp hp
  have him := (mem_pullGraph.mp he).2
  rw [image_insert] at him
  refine codegree_pos_iff.mpr ⟨f v, ?_, him⟩
  intro hv
  have hc := H.uniform _ him
  rw [card_insert_of_mem hv] at hc
  have := card_image_le (s := F) (f := f)
  omega

/-- Retain the ambient type and make the vertices outside U isolated. -/
def onVertices (H : RGraph r V) (U : Finset V) : RGraph r V where
  edges := H.edges.filter (· ⊆ U)
  uniform e he := H.uniform e (mem_filter.mp he).1

@[simp] theorem mem_onVertices {H : RGraph r V} {U e : Finset V} :
    e ∈ (onVertices H U).edges ↔ e ∈ H.edges ∧ e ⊆ U := mem_filter

theorem onVertices_daisyFree {H : RGraph r V} (h : IsDaisyFree r t H) (U : Finset V) :
    IsDaisyFree r t (onVertices H U) := by
  rintro S hS ⟨K, hk, hK⟩
  apply h S hS
  refine ⟨K, hk, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hne, ha, hb, he⟩ := hK x hx y hy hxy
  exact ⟨hne, ha, hb, (mem_onVertices.mp he).1⟩

/-- Keep just the b designated copies of each vertex, with all other vertices
isolated. A covered face lies entirely in the retained blocks. -/
theorem padded_blowup {b : ℕ} {H : RGraph r V} {f : W → V}
    (hr : 0 < r) (hne : H.edges.Nonempty) (hb : 0 < b)
    (s : Fin b × V → W) (hs : Function.Injective s) (hf : ∀ p, f (s p) = p.2) :
    let G := onVertices (pullGraph H f) (univ.image s)
    G.edges.Nonempty ∧ b * minPosCodegree H ≤ minPosCodegree G := by
  let G := onVertices (pullGraph H f) (univ.image s)
  have hne' : G.edges.Nonempty := by
    obtain ⟨e, he⟩ := hne
    let g : V → W := fun v => s (⟨0, hb⟩, v)
    have hg : Function.LeftInverse f g := fun v => hf (⟨0, hb⟩, v)
    refine ⟨e.image g, mem_onVertices.mpr ⟨mem_pullGraph.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · rw [card_image_of_injective _ hg.injective, H.uniform _ he]
    · rwa [image_image, show f ∘ g = id from funext hg, image_id]
    · exact image_subset_iff.mpr fun v _ => mem_image_of_mem s (mem_univ ((⟨0, hb⟩ : Fin b), v))
  refine ⟨hne', (le_minPosCodegree_iff hr hne').mpr ?_⟩
  intro F _ hp
  have hsize := card_of_codegree_pos hp
  obtain ⟨v, hv, he⟩ := codegree_pos_iff.mp hp
  obtain ⟨he, hsub⟩ := mem_onVertices.mp he
  have hp' := codegree_pos_image_of_pullGraph
    (codegree_pos_iff.mpr ⟨v, hv, he⟩)
  apply (Nat.mul_le_mul_left b (minPosCodegree_le_of_pos hp')).trans
  unfold codegree
  rw [← Fintype.card_fin b, ← card_univ, ← card_product]
  refine card_le_card_of_injOn s ?_ hs.injOn
  intro p hp''
  obtain ⟨hy, hE⟩ := (mem_filter.mp (mem_product.mp hp'').2).2
  have hnot : s p ∉ F := fun h => hy (hf p ▸ mem_image_of_mem f h)
  refine mem_filter.mpr ⟨mem_univ _, hnot, mem_onVertices.mpr ⟨mem_pullGraph.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · rw [card_insert_of_notMem hnot, hsize]
  · rwa [image_insert, hf]
  · exact insert_subset_iff.mpr ⟨mem_image_of_mem s (mem_univ p), (insert_subset_iff.mp hsub).2⟩

/-- Relabel a finite vertex type using one copy of each vertex. -/
theorem minPosCodegree_div_le_gammaPlus_of_fintype {H : RGraph r V}
    (hr : 3 ≤ r) (ht : 2 ≤ t) (hne : H.edges.Nonempty) (h : IsDaisyFree r t H) :
    (minPosCodegree H : ℝ) / Fintype.card V ≤ gammaPlus r t := by
  let e := Fintype.equivFin V
  let s : Fin 1 × V → Fin (Fintype.card V) := fun p => e p.2
  have hs : Function.Injective s := fun _ _ h' =>
    Prod.ext (Subsingleton.elim _ _) (e.injective h')
  obtain ⟨hne', hle⟩ := padded_blowup (f := e.symm) (by omega) hne
    (by decide) s hs (fun p => e.symm_apply_apply p.2)
  rw [one_mul] at hle
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)).trans
    (minPosCodegree_div_le_gammaPlus hne' (onVertices_daisyFree (pullGraph_daisyFree ht h e.symm) _))

/-- The first `(n / m) * m` vertices form complete blocks. The remaining vertices
are isolated by restricting the blow-up to the image of s. -/
theorem blowup_le_maxPosCodegree {H : RGraph r (Fin m)}
    (hr : 3 ≤ r) (ht : 2 ≤ t) (hne : H.edges.Nonempty) (h : IsDaisyFree r t H)
    (hm : 0 < m) (hmn : m ≤ n) :
    n / m * minPosCodegree H ≤ maxPosCodegree r t n := by
  let f : Fin n → Fin m := fun i => ⟨i.val % m, Nat.mod_lt _ hm⟩
  let s : Fin (n / m) × Fin m → Fin n :=
    Fin.castLE (Nat.div_mul_le_self n m) ∘ finProdFinEquiv
  have hs : Function.Injective s :=
    (Fin.castLE_injective _).comp finProdFinEquiv.injective
  have hf : ∀ p, f (s p) = p.2 := by
    intro p
    apply Fin.ext
    change (p.2.val + m * p.1.val) % m = p.2.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  obtain ⟨hne', hle⟩ := padded_blowup (by omega) hne (Nat.div_pos hmn hm) s hs hf
  exact hle.trans (minPosCodegree_le_maxPosCodegree hne' (onVertices_daisyFree (pullGraph_daisyFree ht h f) _))

/-! ## Limit of the normalized maxima -/

private theorem tendsto_posCodegree_blocks (hm : 0 < m) (d : ℕ) :
    Tendsto (fun n : ℕ => ((n / m * d : ℕ) : ℝ) / n) atTop (𝓝 ((d : ℝ) / m)) := by
  have h := ((tendsto_mod_div_atTop_nhds_zero_nat hm).const_sub 1).mul_const ((d : ℝ) / m)
  rw [sub_zero, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (n : ℝ) - ((n % m : ℕ) : ℝ) = (m : ℝ) * ((n / m : ℕ) : ℝ) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (Nat.div_add_mod n m).symm
  rw [Nat.cast_mul]
  field_simp
  rw [he]
  ring

/-- Every fixed example gives an eventual lower bound up to the vanishing
rounding error from the incomplete block. -/
theorem tendsto_maxPosCodegree_div (hr : 3 ≤ r) (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ => (maxPosCodegree r t n : ℝ) / n) atTop (𝓝 (gammaPlus r t)) := by
  refine tendsto_order.mpr ⟨?_, fun _ ha => Eventually.of_forall fun n =>
    (maxPosCodegree_div_le_gammaPlus r t n).trans_lt ha⟩
  intro a ha
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun n =>
      ha0.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))
  have hex : ∃ x ∈ maxPosCodegreeRatio r t, a < x := by
    by_contra! h
    exact ha.not_ge (Real.sSup_le h (le_of_not_gt ha0))
  obtain ⟨_, ⟨m, H, hne, h, rfl⟩, hlt⟩ := hex
  have hm : 0 < m := by
    obtain ⟨e, he⟩ := hne
    have hcard := card_le_univ e
    rw [H.uniform _ he, Fintype.card_fin] at hcard
    omega
  have hl := (tendsto_posCodegree_blocks hm (minPosCodegree H)).eventually_const_lt hlt
  filter_upwards [hl, eventually_ge_atTop m] with n hn hmn
  exact hn.trans_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (blowup_le_maxPosCodegree hr ht hne h hm hmn)) (Nat.cast_nonneg n))

theorem liminf_maxPosCodegree_div (hr : 3 ≤ r) (ht : 2 ≤ t) :
    liminf (fun n : ℕ => (maxPosCodegree r t n : ℝ) / n) atTop =
      sSup (maxPosCodegreeRatio r t) :=
  (tendsto_maxPosCodegree_div hr ht).liminf_eq

/-! ## Reduction of uniformity by vertex links -/

theorem codegree_vertexLink {H : RGraph (r+1) V} {i : V} {F : Finset V} (hi : i ∉ F) :
    codegree (vertexLink H i) F = codegree H (insert i F) := by
  unfold codegree
  apply congrArg Finset.card
  apply filter_congr
  intro v _
  simp [hi, insert_comm i v, ne_comm (a := i) (b := v), and_left_comm, and_assoc]

theorem minPosCodegree_le_vertexLink {H : RGraph (r+1) V} {i : V}
    (hr : 0 < r) (hne : (vertexLink H i).edges.Nonempty) :
    minPosCodegree H ≤ minPosCodegree (vertexLink H i) := by
  apply (le_minPosCodegree_iff hr hne).mpr
  intro F _ hp
  have hi : i ∉ F := by
    obtain ⟨v, _, he⟩ := codegree_pos_iff.mp hp
    exact fun h => (mem_vertexLink.mp he).1 (mem_insert_of_mem h)
  rw [codegree_vertexLink hi] at hp ⊢
  exact minPosCodegree_le_of_pos hp

theorem gammaPlus_succ_le (hr : 3 ≤ r) (ht : 2 ≤ t) :
    gammaPlus (r+1) t ≤ gammaPlus r t := by
  refine Real.sSup_le ?_ (gammaPlus_nonneg r t)
  rintro _ ⟨n, H, ⟨e, he⟩, h, rfl⟩
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < e.card by rw [H.uniform _ he]; omega)
  have hne : (vertexLink H i).edges.Nonempty :=
    ⟨e.erase i, mem_vertexLink.mpr ⟨notMem_erase _ _, by rwa [insert_erase hi]⟩⟩
  have hle := minPosCodegree_le_vertexLink (by omega) hne
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)).trans
    (minPosCodegree_div_le_gammaPlus hne (vertexLink_daisyFree (by omega) ht h i))

theorem gammaPlus_antitone {j : ℕ} (hj : 3 ≤ j) (hjr : j ≤ r) (ht : 2 ≤ t) :
    gammaPlus r t ≤ gammaPlus j t := by
  induction r, hjr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hjr ih => exact (gammaPlus_succ_le (hj.trans hjr) ht).trans ih

end Hypergraphs

section Greedy

open scoped Classical

/-! ## Greedy partition (Section 2.2)

All masses use the ambient denominator, even when the graph is restricted to `U`.
The labels record the order in which parts were removed.
-/

variable {V : Type*} {t : ℕ}

def induced (G : V → V → Prop) (U : Finset V) (x y : V) : Prop :=
  x ∈ U ∧ y ∈ U ∧ G x y

def PartSupported (U : Finset V) (part : V → Option (Fin t)) : Prop :=
  ∀ x, (∃ i, part x = some i) ↔ x ∈ U

section Masses

variable [Fintype V]

def uMass (U : Finset V) : ℝ := (U.card : ℝ) / Fintype.card V

def partMass (part : V → Option (Fin t)) (i : Fin t) : ℝ :=
  uMass (univ.filter fun x => part x = some i)

def edgeMass (G : V → V → Prop) (U : Finset V) : ℝ :=
  ((∑ x ∈ U, (U.filter (G x)).card : ℕ) : ℝ) / (Fintype.card V : ℝ)^2

def bMass (G : V → V → Prop) (U : Finset V) (part : V → Option (Fin t)) : ℝ :=
  ((∑ x ∈ U, (U.filter fun y => part y = part x ∧ G x y).card : ℕ) : ℝ) /
    (Fintype.card V : ℝ)^2

def mMass (G : V → V → Prop) (U : Finset V) (part : V → Option (Fin t)) : ℝ :=
  ((∑ x ∈ U, (U.filter fun y => part y ≠ part x ∧ ¬ G x y).card : ℕ) : ℝ) /
    (Fintype.card V : ℝ)^2

def vMass (U : Finset V) (part : V → Option (Fin t)) : ℝ :=
  ∑ i, (partMass part i - aParam t * uMass U)^2

def pMass (t : ℕ) (G : V → V → Prop) (U : Finset V) : ℝ :=
  (1 - aParam t) * uMass U ^ 2 - edgeMass G U

end Masses

/-- Only missing pairs to strictly later parts are needed to pay for internal degrees. -/
def GreedyCharges (G : V → V → Prop) (U : Finset V) (part : V → Option (Fin t)) : Prop :=
  ∀ x ∈ U, (U.filter fun y => part y = part x ∧ G x y).card ≤
    (U.filter fun y => (part x).elim 0 Fin.val < (part y).elim 0 Fin.val ∧ ¬ G x y).card

variable {G : V → V → Prop} {U : Finset V} {part : V → Option (Fin t)}

/-- The pointwise inequality used in the treatment of normal opposite pairs. -/
theorem greedy_pivot_bound (hc : GreedyCharges G U part) (x : V) (hx : x ∈ U) :
    (U.filter fun y => part y = part x ∧ G x y).card ≤
    (U.filter fun y => part y ≠ part x ∧ ¬ G x y).card := by
  apply (hc x hx).trans
  apply card_le_card
  intro y hy
  obtain ⟨hy, hlt, hmiss⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy, fun he => (lt_irrefl _ (he ▸ hlt)), hmiss⟩

/-- In a residual set, maximality of the pivot pays for the degree inside its
nonneighborhood from missing edges to its neighborhood `B`. -/
private theorem greedy_head_charge [DecidableEq V] (B : Finset V) (hB : B ⊆ U) (x : V)
    (hmax : (U.filter (G x)).card ≤ B.card) :
    (U.filter fun y => G x y ∧ y ∉ B).card ≤ (B.filter fun y => ¬ G x y).card := by
  have he : ((U.filter (G x)).filter (· ∈ B)) = B.filter (G x) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hB h.1, h.2⟩, h.1⟩⟩
  have ht := card_filter_add_card_filter_not (s := U.filter (G x)) (· ∈ B)
  rw [he, filter_filter] at ht
  have hb := card_filter_add_card_filter_not (s := B) (G x)
  omega

/-- The clique bound here is relative to the current set. This handles the last
recursive call with zero labels, where even a singleton must be excluded. -/
private def NoCliqueIn (k : ℕ) (G : V → V → Prop) (U : Finset V) : Prop :=
  ¬ ∃ K : Finset V, K ⊆ U ∧ K.card = k ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G x y

private theorem greedy_neighborhood [DecidableEq V] (hsym : ∀ ⦃x y⦄, G x y → G y x)
    (hirr : ∀ x, ¬ G x x) (hfree : NoCliqueIn (t + 2) G U) (z : V) (hz : z ∈ U) :
    NoCliqueIn (t + 1) G (U.filter (G z)) := by
  rintro ⟨K, hK, hcard, hcl⟩
  have hzK : z ∉ K := fun h => hirr z (mem_filter.mp (hK h)).2
  apply hfree
  refine ⟨insert z K, insert_subset hz (hK.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [card_insert_of_notMem hzK, hcard]
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact (hne rfl).elim
  · exact (mem_filter.mp (hK hy')).2
  · exact hsym (mem_filter.mp (hK hx')).2
  · exact hcl x hx' y hy' hne

private def HasPartPivots (G : V → V → Prop) (U : Finset V)
    (part : V → Option (Fin t)) : Prop :=
  ∀ x ∈ U, ∃ z ∈ U, ∀ y ∈ U, part y = part x → ¬ G z y

private theorem greedy_construct [DecidableEq V] (hsym : ∀ ⦃x y⦄, G x y → G y x)
    (hirr : ∀ x, ¬ G x x) (hfree : NoCliqueIn (t + 1) G U) :
    ∃ part : V → Option (Fin t),
      PartSupported U part ∧ GreedyCharges G U part ∧ HasPartPivots G U part := by
  induction t generalizing U with
  | zero =>
    have hu : U = ∅ := by
      by_contra h
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp h
      exact hfree ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
    subst U
    exact ⟨fun _ => none, by simp [PartSupported, GreedyCharges, HasPartPivots]⟩
  | succ t ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨fun _ => none, by simp [PartSupported, GreedyCharges, HasPartPivots]⟩
    obtain ⟨z, hz, hmax⟩ := exists_max_image U (fun x => (U.filter (G x)).card) hU
    let B := U.filter (G z)
    have hB : B ⊆ U := filter_subset _ _
    obtain ⟨q, hq, hcharge, hpiv⟩ := ih (greedy_neighborhood hsym hirr hfree z hz)
    let p : V → Option (Fin (t + 1)) := fun x =>
      if x ∈ B then (q x).map Fin.succ else if x ∈ U then some 0 else none
    have tail {x : V} (hx : x ∈ B) : ∃ i, q x = some i ∧ p x = some i.succ := by
      obtain ⟨i, hi⟩ := (hq x).mpr hx
      exact ⟨i, hi, by simp [p, hx, hi]⟩
    have head {x : V} (hx : x ∈ U) (hxB : x ∉ B) : p x = some 0 := by
      simp [p, hx, hxB]
    have same {x y : V} (hx : x ∈ B) (hy : y ∈ U) (he : p y = p x) :
        y ∈ B ∧ q y = q x := by
      obtain ⟨i, hxi, hpi⟩ := tail hx
      by_cases hyB : y ∈ B
      · obtain ⟨j, hyj, hpj⟩ := tail hyB
        rw [hpj, hpi, Option.some.injEq, Fin.succ_inj] at he
        exact ⟨hyB, by rw [hyj, hxi, he]⟩
      · rw [head hy hyB, hpi] at he
        exact (Fin.succ_ne_zero i (Option.some.inj he.symm)).elim
    refine ⟨p, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ B
      · obtain ⟨i, _, hi⟩ := tail hx
        exact iff_of_true ⟨i.succ, hi⟩ (hB hx)
      · by_cases hu : x ∈ U <;> simp [p, hx, hu]
    · intro x hx
      by_cases hxB : x ∈ B
      · refine le_trans (card_le_card ?_) ((hcharge x hxB).trans (card_le_card ?_))
        · intro y hy
          obtain ⟨hy, he, hg⟩ := mem_filter.mp hy
          obtain ⟨hyB, hqeq⟩ := same hxB hy he
          exact mem_filter.mpr ⟨hyB, hqeq, hg⟩
        · intro y hy
          obtain ⟨hyB, hlt, hm⟩ := mem_filter.mp hy
          obtain ⟨i, hxi, hpi⟩ := tail hxB
          obtain ⟨j, hyj, hpj⟩ := tail hyB
          refine mem_filter.mpr ⟨hB hyB, ?_, hm⟩
          rw [hxi, hyj] at hlt
          rw [hpi, hpj]
          exact Nat.succ_lt_succ hlt
      · have hc := greedy_head_charge (G := G) B hB x (hmax x hx)
        refine le_trans (card_le_card ?_) (hc.trans (card_le_card ?_))
        · intro y hy
          obtain ⟨hy, he, hg⟩ := mem_filter.mp hy
          refine mem_filter.mpr ⟨hy, hg, fun hyB => ?_⟩
          obtain ⟨i, _, hi⟩ := tail hyB
          rw [hi, head hx hxB] at he
          exact Fin.succ_ne_zero i (Option.some.inj he)
        · intro y hy
          obtain ⟨hyB, hm⟩ := mem_filter.mp hy
          obtain ⟨i, _, hi⟩ := tail hyB
          refine mem_filter.mpr ⟨hB hyB, ?_, hm⟩
          rw [head hx hxB, hi]
          exact Nat.zero_lt_succ i.val
    · intro x hx
      by_cases hxB : x ∈ B
      · obtain ⟨w, hw, hp⟩ := hpiv x hxB
        refine ⟨w, hB hw, fun y hy he => ?_⟩
        obtain ⟨hyB, hqeq⟩ := same hxB hy he
        exact hp y hyB hqeq
      · refine ⟨z, hz, fun y hy he hg => ?_⟩
        obtain ⟨i, _, hi⟩ := tail (x := y) (mem_filter.mpr ⟨hy, hg⟩)
        rw [hi, head hx hxB] at he
        exact Fin.succ_ne_zero i (Option.some.inj he)

/-- Summing the charges in both orientations uses each ordered missing
cross-pair at most once. -/
theorem greedy_missing_bound [Fintype V] (hsym : ∀ ⦃x y⦄, G x y → G y x)
    (hc : GreedyCharges G U part) : 2 * bMass G U part ≤ mMass G U part := by
  unfold bMass mMass
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  norm_cast
  rw [two_mul]
  refine (Nat.add_le_add (sum_le_sum hc) (sum_le_sum hc)).trans ?_
  simp only [card_filter]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hg : G x y
  · simp [hg, hsym hg]
  have hyx : ¬ G y x := fun h => hg (hsym h)
  by_cases he : part y = part x
  · simp [he]
  simp only [he, hg, hyx, not_false_eq_true, and_true, ↓reduceIte]
  split <;> split <;> omega

/-- Count on all ordered pairs, including the diagonal. -/
private theorem greedy_pair_count (G : V → V → Prop) (U : Finset V)
    (part : V → Option (Fin t)) :
    (∑ x ∈ U, (U.filter fun y => part y ≠ part x ∧ ¬ G x y).card) +
    (∑ x ∈ U, (U.filter fun y => part y = part x).card) +
    (∑ x ∈ U, (U.filter (G x)).card) =
    U.card ^ 2 + ∑ x ∈ U, (U.filter fun y => part y = part x ∧ G x y).card := by
  have hu : U.card ^ 2 = ∑ _ ∈ U, U.card := by simp [sq]
  rw [hu, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs =>
    lhs
    rw [card_eq_sum_ones]
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : part y = part x <;> by_cases hg : G x y <;> simp [he, hg]

section Accounting

variable [Fintype V]

private theorem greedy_fiber_eq (hs : PartSupported U part) (i : Fin t) :
    (U.filter fun x => part x = some i) = univ.filter fun x => part x = some i := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨(hs x).mp ⟨i, h⟩, h⟩⟩

private theorem greedy_fiberwise (hs : PartSupported U part) (f : V → ℕ) :
    (∑ x ∈ U, f x) = ∑ i : Fin t, ∑ x ∈ univ with part x = some i, f x := by
  have hm : ∀ x ∈ U, part x ∈ univ.image (@some (Fin t)) := by
    intro x hx
    obtain ⟨i, hi⟩ := (hs x).mpr hx
    exact mem_image.mpr ⟨i, mem_univ _, hi.symm⟩
  rw [← sum_fiberwise_of_maps_to hm f, sum_image (Option.some_injective _).injOn]
  simp only [greedy_fiber_eq hs]

theorem sum_partMass (hs : PartSupported U part) : ∑ i, partMass part i = uMass U := by
  have hcard : (∑ i, (univ.filter fun x => part x = some i).card) = U.card := by
    simpa using (greedy_fiberwise hs (fun _ => 1)).symm
  simp only [partMass, uMass, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hcard]

private theorem greedy_same_mass (hs : PartSupported U part) :
    ((∑ x ∈ U, (U.filter fun y => part y = part x).card : ℕ) : ℝ) /
      (Fintype.card V : ℝ)^2 = ∑ i, partMass part i ^ 2 := by
  have hsq : (∑ x ∈ U, (U.filter fun y => part y = part x).card) =
      ∑ i, (univ.filter fun x => part x = some i).card ^ 2 := by
    rw [greedy_fiberwise hs]
    refine sum_congr rfl fun i _ => ?_
    rw [sq]
    apply sum_const_nat
    intro x hx
    rw [(mem_filter.mp hx).2, greedy_fiber_eq hs]
  simp only [hsq, Nat.cast_sum, Nat.cast_pow, partMass, uMass, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]

private theorem greedy_variance (ht : 1 ≤ t) (hs : PartSupported U part) :
    vMass U part = (∑ i, partMass part i ^ 2) - aParam t * uMass U ^ 2 := by
  have hpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  simp only [vMass, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_partMass hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, aParam]
  field_simp
  ring

/-- The mass identity holds for every supported partition, independently of
the pivot choices and of the clique bound. -/
theorem greedy_mass_identity (ht : 1 ≤ t) (hs : PartSupported U part) (G : V → V → Prop) :
    mMass G U part + vMass U part = pMass t G U + bMass G U part := by
  have h := congrArg (fun k : ℕ => (k : ℝ) / (Fintype.card V : ℝ)^2)
    (greedy_pair_count G U part)
  simp only [Nat.cast_add, Nat.cast_pow, add_div, greedy_same_mass hs] at h
  rw [greedy_variance ht hs]
  unfold pMass uMass edgeMass mMass bMass
  rw [div_pow]
  linarith only [h]

end Accounting

private theorem greedy_part_bound [Fintype V] (hs : PartSupported U part)
    (hp : HasPartPivots G U part) (c : ℝ)
    (hmin : ∀ x ∈ U, c * Fintype.card V ≤ ((U.filter (G x)).card : ℝ))
    (i : Fin t) (hi : ∃ x, part x = some i) :
    partMass part i ≤ uMass U - c := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨z, hz, hmiss⟩ := hp x ((hs x).mp ⟨i, hx⟩)
  have hsub : (univ.filter fun y => part y = some i) ⊆ U.filter fun y => ¬ G z y := by
    intro y hy
    have he := (mem_filter.mp hy).2
    have hyU := (hs y).mp ⟨i, he⟩
    exact mem_filter.mpr ⟨hyU, hmiss y hyU (he.trans hx.symm)⟩
  have hcount : (univ.filter fun y => part y = some i).card + (U.filter (G z)).card ≤
      U.card := by
    have hsum := card_filter_add_card_filter_not (s := U) (G z)
    have hle := card_le_card hsub
    omega
  have hreal : ((univ.filter fun y => part y = some i).card : ℝ) +
      ((U.filter (G z)).card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcount
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  unfold partMass uMass
  rw [le_sub_iff_add_le, le_div_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith only [hreal, hmin z hz]

/-- Lemma 1. The same ordered partition satisfies the exact identity, the
two-to-one charging bound, both inequalities (G), the pointwise pivot bound
and, for every minimum degree lower bound, the nonempty part size bound. -/
theorem greedy_partition [Fintype V] [DecidableEq V] (ht : 1 ≤ t)
    (hsym : ∀ ⦃x y⦄, G x y → G y x) (hirr : ∀ x, ¬ G x x)
    (hfree : IsCliqueFree (t + 1) (induced G U)) :
    ∃ part : V → Option (Fin t),
      PartSupported U part ∧ GreedyCharges G U part ∧
      mMass G U part + vMass U part = pMass t G U + bMass G U part ∧
      2 * bMass G U part ≤ mMass G U part ∧
      bMass G U part + vMass U part ≤ pMass t G U ∧
      mMass G U part + vMass U part ≤ 2 * pMass t G U ∧
      (∀ x ∈ U, (U.filter fun y => part y = part x ∧ G x y).card ≤
        (U.filter fun y => part y ≠ part x ∧ ¬ G x y).card) ∧
      (∀ c : ℝ, (∀ x ∈ U, c * Fintype.card V ≤ ((U.filter (G x)).card : ℝ)) →
        ∀ i : Fin t, (∃ x, part x = some i) → partMass part i ≤ uMass U - c) := by
  have hlocal : NoCliqueIn (t + 1) G U := by
    rintro ⟨K, hK, hcard, hcl⟩
    exact hfree ⟨K, hcard, fun x hx y hy hne => ⟨hK hx, hK hy, hcl x hx y hy hne⟩⟩
  obtain ⟨part, hs, hc, hp⟩ := greedy_construct hsym hirr hlocal
  have hid := greedy_mass_identity ht hs G
  have hm := greedy_missing_bound hsym hc
  have hv : 0 ≤ vMass U part := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨part, hs, hc, hid, hm, ?_, ?_, greedy_pivot_bound hc, greedy_part_bound hs hp⟩
  · linarith only [hid, hm]
  · linarith only [hid, hm, hv]

/-! ## Pointwise masses and the four-vertex event -/

variable [Fintype V]

def internalNeighborMass (G : V → V → Prop) (U : Finset V) (part : V → Option (Fin t))
    (w : V) : ℝ := uMass (U.filter fun y => part y = part w ∧ G w y)

def missingCrossMass (G : V → V → Prop) (U : Finset V) (part : V → Option (Fin t))
    (w : V) : ℝ := uMass (U.filter fun y => part y ≠ part w ∧ ¬ G w y)

theorem greedy_pivot_mass_bound {G : V → V → Prop} {U : Finset V} {part : V → Option (Fin t)}
    (hc : GreedyCharges G U part) (w : V) (hw : w ∈ U) :
    internalNeighborMass G U part w ≤ missingCrossMass G U part w :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (greedy_pivot_bound hc w hw)) (Nat.cast_nonneg _)

end Greedy

/-! ## Weighted Turán and the neighborhood count (Sections 2.2–2.3) -/

section Weighted

variable {V : Type*}

private theorem wtCauchy (s : Finset V) (w : V → ℝ) :
    (∑ x ∈ s, w x) ^ 2 ≤ (∑ x ∈ s, w x ^ 2) * (s.card : ℝ) := by
  simpa using sum_mul_sq_le_sq_mul_sq s w (fun _ => (1 : ℝ))

private def wtDegree (M : V → V → ℝ) (s : Finset V) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ s, w y * M x y

variable [DecidableEq V]

/-- Move all the weight of b to a. Since the pair and both diagonals are missing,
the two missing degrees stay unchanged. Choose a to have the smaller degree. -/
private theorem wtMerge (M : V → V → ℝ) (hsym : ∀ x y, M x y = M y x)
    (hdiag : ∀ x, M x x = 1) (s : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hm : M a b = 1)
    (hle : wtDegree M s w a ≤ wtDegree M s w b) :
    ∃ u : V → ℝ, (∀ x, 0 ≤ u x) ∧ (∑ x ∈ s.erase b, u x) = (∑ x ∈ s, w x) ∧
      (∑ x ∈ s.erase b, u x * wtDegree M (s.erase b) u x) ≤
        ∑ x ∈ s, w x * wtDegree M s w x := by
  let u := fun x => w x + if x = a then w b else 0
  have ha' : a ∈ s.erase b := mem_erase.mpr ⟨hab, ha⟩
  have shift (g : V → ℝ) :
      (∑ x ∈ s.erase b, u x * g x) =
        (∑ x ∈ s, w x * g x) - w b * g b + w b * g a := by
    simp only [u, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', ite_eq_left ha']
    rw [sum_erase_eq_sub hb]
  refine ⟨u, fun x => add_nonneg (hw x) (by split <;> simp [hw]), ?_, ?_⟩
  · simpa using shift (fun _ => 1)
  have da : wtDegree M (s.erase b) u a = wtDegree M s w a := by
    simpa [wtDegree, hm, hdiag] using shift (M a)
  have db : wtDegree M (s.erase b) u b = wtDegree M s w b := by
    have hba := (hsym b a).trans hm
    simpa [wtDegree, hba, hdiag] using shift (M b)
  have cross : (∑ x ∈ s, w x * wtDegree M (s.erase b) u x) =
      ∑ y ∈ s.erase b, u y * wtDegree M s w y := by
    simp only [wtDegree, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [hsym x y, mul_comm (w x) (u y)]
  rw [shift, da, db, cross, shift]
  linarith only [mul_le_mul_of_nonneg_left hle (hw b)]

open scoped Classical

/-- Induct on the finite set carrying the weights. A clique needs only the
diagonal estimate. Otherwise one of a nonadjacent pair can be erased. -/
private theorem weightedOn (G : V → V → Prop) (hsym : ∀ ⦃x y⦄, G x y → G y x)
    (hirr : ∀ x, ¬ G x x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Finset V)
    (hfree : ∀ K ⊆ s, K.card = ℓ + 1 → (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G x y) → False)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ s, ∑ y ∈ s, if ¬ G x y then w x * w y else 0) ≥
      (∑ x ∈ s, w x) ^ 2 / (ℓ : ℝ) := by
  let M := fun x y => if ¬ G x y then (1 : ℝ) else 0
  have msym (x y : V) : M x y = M y x := by
    have h : G x y ↔ G y x := ⟨fun h => hsym h, fun h => hsym h⟩
    simp only [M, h]
  have diag (x : V) : M x x = 1 := ite_eq_left (hirr x)
  suffices (∑ x ∈ s, w x * wtDegree M s w x) ≥ (∑ x ∈ s, w x) ^ 2 / (ℓ : ℝ) by
    simpa only [wtDegree, M, mul_sum, mul_ite, mul_one, mul_zero] using this
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hc : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G x y
    · have hcard : s.card ≤ ℓ := by
        by_contra! h
        obtain ⟨K, hK, hsize⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
        exact hfree K hK hsize fun x hx y hy => hc x (hK hx) y (hK hy)
      have hd (x : V) (hx : x ∈ s) : wtDegree M s w x = w x := by
        unfold wtDegree
        rw [sum_eq_single_of_mem x hx, diag, mul_one]
        intro y hy hyx
        simp [M, hc x hx y hy hyx.symm]
      apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ : (0 : ℝ) < ℓ)).mpr
      refine (wtCauchy s w).trans ?_
      rw [show (∑ x ∈ s, w x * wtDegree M s w x) = ∑ x ∈ s, w x ^ 2 from
        sum_congr rfl fun x hx => by rw [hd x hx, sq]]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (sum_nonneg fun x _ => sq_nonneg _)
    · simp only [not_forall] at hc
      obtain ⟨a, ha, b, hb, hab, hmiss⟩ := hc
      have step (x y : V) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) (hm : M x y = 1)
          (hle : wtDegree M s w x ≤ wtDegree M s w y) :
          (∑ x ∈ s, w x * wtDegree M s w x) ≥ (∑ x ∈ s, w x) ^ 2 / (ℓ : ℝ) := by
        obtain ⟨u, hu, hsum, hmass⟩ := wtMerge M msym diag s w hw hx hy hne hm hle
        have h := ih (s.erase y) (erase_ssubset hy)
          (fun K hK => hfree K (hK.trans (erase_subset y s))) u hu
        rw [hsum] at h
        exact h.trans hmass
      rcases le_total (wtDegree M s w a) (wtDegree M s w b) with h | h
      · exact step a b ha hb hab (ite_eq_left hmiss) h
      · exact step b a hb ha hab.symm ((msym b a).trans (ite_eq_left hmiss)) h

/-- Weighted Turán for ordered missing pairs, including the diagonal.
The weights already incorporate the measure. -/
theorem weighted_turan_missing [Fintype V] (G : V → V → Prop) (hsym : ∀ ⦃x y⦄, G x y → G y x)
    (hirr : ∀ x, ¬ G x x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hfree : IsCliqueFree (ℓ + 1) G)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, ∑ y, if ¬ G x y then w x * w y else 0) ≥ (∑ x, w x) ^ 2 / (ℓ : ℝ) :=
  weightedOn G hsym hirr hℓ univ (fun K _ hk hc => hfree ⟨K, hk, hc⟩) w hw

variable [Fintype V] {t : ℕ}

/-- Neighborhood count (N). Each weight f y includes the measure of y. -/
theorem neighborhood_count (ht : 2 ≤ t) {H : RGraph 3 V} (hH : IsDaisyFree 3 t H)
    (x w : V) (part : V → Option (Fin t)) {j : Fin t} (hw : part w = some j)
    (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (S : Fin t → Finset V) (hj : S j = ∅)
    (hS : ∀ i, ∀ y ∈ S i, part y = some i ∧ I3 H x y w = 1) :
    (∑ i, ∑ y ∈ S i, ∑ z ∈ S i, f y * f z * M3 H w y z) ≥
      (∑ i, (∑ y ∈ S i, f y) ^ 2) / ((t - 1 : ℕ) : ℝ) ∧
    (∑ i, (∑ y ∈ S i, f y) ^ 2) / ((t - 1 : ℕ) : ℝ) ≥
      (∑ i, ∑ y ∈ S i, f y) ^ 2 / ((t - 1 : ℕ) : ℝ) ^ 2 := by
  have hq : 1 ≤ t - 1 := by omega
  have symm : ∀ ⦃y z⦄, linkGraph H {w} y z → linkGraph H {w} z y := by
    rintro y z ⟨hne, hy, hz, he⟩
    exact ⟨hne.symm, hz, hy, by rw [insert_comm]; exact he⟩
  -- A clique of size t among eligible vertices would extend by x in L(w).
  have free (i : Fin t) (K : Finset V) (hK : K ⊆ S i) (hk : K.card = t - 1 + 1)
      (hc : ∀ y ∈ K, ∀ z ∈ K, y ≠ z → linkGraph H {w} y z) : False := by
    have adj (y : V) (hy : y ∈ K) : linkGraph H {w} x y := by
      obtain ⟨hp, hI⟩ := hS i y (hK hy)
      have hyw : y ∉ ({w} : Finset V) := by
        intro h
        have hij := Option.some.inj (hp.symm.trans ((congrArg part (mem_singleton.mp h)).trans hw))
        simpa [hij, hj] using hK hy
      have he : I3Prop H x y w := by
        by_contra hn
        simp [I3, hn] at hI
      exact ⟨he.1, by simpa only [mem_singleton] using he.2.1, hyw, he.2.2.2⟩
    have hx : x ∉ K := fun h => (adj x h).1 rfl
    apply hH {w} (by simp)
    refine ⟨insert x K, ?_, ?_⟩
    · rw [card_insert_of_notMem hx, hk]
      omega
    intro y hy z hz hne
    rcases mem_insert.mp hy with rfl | hyK <;> rcases mem_insert.mp hz with rfl | hzK
    · exact (hne rfl).elim
    · exact adj _ hzK
    · exact symm (adj _ hyK)
    · exact hc y hyK z hzK hne
  constructor
  · rw [div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← div_eq_mul_inv]
    refine (weightedOn (linkGraph H {w}) symm (fun _ h => h.1 rfl) hq (S i) (free i) f hf).trans_eq ?_
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    have h : linkGraph H {w} y z ↔ I3Prop H y z w := by
      simp only [linkGraph, I3Prop, mem_singleton, ne_eq]
    rw [M3, I3_symm H w y z, I3_swap23 H y w z]
    by_cases he : I3Prop H y z w <;> simp [h, I3, he]
  · -- The excluded part has zero mass, so Cauchy uses just t - 1 indices.
    let R := fun i => ∑ y ∈ S i, f y
    have hR : R j = 0 := by simp [R, hj]
    have hcs := wtCauchy (univ.erase j) R
    rw [sum_erase univ hR, sum_erase univ (f := fun i => R i ^ 2) (a := j) (by simp [hR]),
      card_erase_of_mem (mem_univ j), card_fin] at hcs
    have hpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hq
    rw [sq ((t - 1 : ℕ) : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hpos).mpr hcs) hpos.le

end Weighted

section Events

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

/-- Cₓ(y,z) is false if either endpoint is outside the partition. -/
def samePart (part : V → Option (Fin t)) (y z : V) : Prop :=
  ∃ i, part y = some i ∧ part z = some i

def EStar (H : RGraph 3 V) (part : V → V → Option (Fin t)) (x y z w : V) : Prop :=
  samePart (part x) y z ∧ ¬ samePart (part x) y w ∧
    I3 H x y w = 1 ∧ I3 H x z w = 1 ∧ M3 H w y z = 1

end Events

end Daisies
end
end
