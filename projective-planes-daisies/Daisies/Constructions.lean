module

public import Daisies.Defs
public import Mathlib.Combinatorics.Configuration
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Plane constructions, independent bases and the Bruck–Ryser obstruction
-/

@[expose] public section
noncomputable section
namespace Daisies

open Finset Filter Topology
open scoped LinearAlgebra.Projectivization

/-- A finite projective plane on a fixed vertex set. The order bound excludes
degenerate planes. The number of lines and pencil sizes follow by counting. -/
structure ProjectivePlane (q : ℕ) where
  two_le : 2 ≤ q
  lines : Finset (Finset (Fin (q^2 + q + 1)))
  line_card : ∀ L ∈ lines, L.card = q + 1
  exists_unique_line : ∀ x y, x ≠ y → ∃! L ∈ lines, x ∈ L ∧ y ∈ L
  inter_card : ∀ L ∈ lines, ∀ M ∈ lines, L ≠ M → (L ∩ M).card = 1

namespace ProjectivePlane

variable {q : ℕ}

/-- Transport a line system along a bijection with the standard vertex set. -/
def ofIncidence {V : Type*} [Fintype V] [DecidableEq V] (hq : 2 ≤ q)
    (hV : Fintype.card V = q^2 + q + 1) (B : Finset (Finset V))
    (hc : ∀ L ∈ B, L.card = q + 1)
    (hu : ∀ x y, x ≠ y → ∃! L ∈ B, x ∈ L ∧ y ∈ L)
    (hi : ∀ L ∈ B, ∀ M ∈ B, L ≠ M → (L ∩ M).card = 1) :
    ProjectivePlane q := by
  let e := Fintype.equivFinOfCardEq hV
  refine ⟨hq, B.image (Finset.map e.toEmbedding), ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨L, hLB, rfl⟩ := mem_image.mp hL
    rw [card_map, hc L hLB]
  · intro x y hxy
    obtain ⟨L, ⟨hL, hx, hy⟩, h⟩ := hu (e.symm x) (e.symm y) (e.symm.injective.ne hxy)
    refine ⟨L.map e.toEmbedding, ⟨mem_image_of_mem _ hL, ?_, ?_⟩, ?_⟩
    · exact mem_map.mpr ⟨_, hx, e.apply_symm_apply x⟩
    · exact mem_map.mpr ⟨_, hy, e.apply_symm_apply y⟩
    · rintro M ⟨hM, hxM, hyM⟩
      obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hxM
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hyM
      rw [h N ⟨hN, by simpa using ha, by simpa using hb⟩]
  · intro L hL M hM
    obtain ⟨L, hLB, rfl⟩ := mem_image.mp hL
    obtain ⟨M, hMB, rfl⟩ := mem_image.mp hM
    intro h
    rw [← map_inter, card_map, hi L hLB M hMB (ne_of_apply_ne _ h)]

variable (P : ProjectivePlane q)
local notation "V" => Fin (q^2 + q + 1)

def pencil (x : V) := P.lines.filter (x ∈ ·)

theorem pencil_partition (x : V) :
    (∀ L ∈ P.pencil x, (L.erase x).card = q) ∧
    (∀ y : V, y ≠ x → ∃! L ∈ P.pencil x, y ∈ L.erase x) := by
  constructor
  · intro L h
    obtain ⟨hL, hx⟩ := mem_filter.mp h
    rw [card_erase_of_mem hx, P.line_card L hL, Nat.add_sub_cancel]
  · intro y hy
    simpa [pencil, hy, and_assoc] using P.exists_unique_line x y hy.symm

theorem pencil_card (x : V) : (P.pencil x).card = q + 1 := by
  have h := P.pencil_partition x
  have hcount : (P.pencil x).card * q = (univ.erase x).card := by
    calc
      _ = ∑ L ∈ P.pencil x, (L.erase x).card := (sum_const_nat h.1).symm
      _ = ∑ y ∈ univ.erase x, (P.pencil x |>.filter (y ∈ ·.erase x)).card := by
        simp only [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun L _ => card_eq_sum_ite (erase_subset_erase x (subset_univ L))
      _ = _ := by
        rw [← mul_one (univ.erase x).card]
        refine sum_const_nat fun y hy => card_eq_one_iff_existsUnique.mpr ?_
        simpa only [mem_filter] using h.2 y (mem_erase.mp hy).1
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hcount
  exact Nat.mul_right_cancel (by have := P.two_le; omega : 0 < q) (hcount.trans (by ring))

theorem lines_card : P.lines.card = q^2 + q + 1 := by
  let H : RGraph (q+1) V := ⟨P.lines, P.line_card⟩
  have h := sum_incidentCount H
  change ∑ x, (P.pencil x).card = (q+1) * P.lines.card at h
  simp only [pencil_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [mul_comm] at h
  exact Nat.mul_left_cancel (by omega : 0 < q+1) h.symm

end ProjectivePlane

/-- The orthogonal model of PG(2,F) from Mathlib, relabelled by finite ordinals. -/
def PG2 (F : Type*) [Field F] [Fintype F] : ProjectivePlane (Fintype.card F) := by
  classical
  let X := ℙ F (Fin 3 → F)
  letI : Fintype X := Fintype.ofFinite X
  let q := Fintype.card F
  have hc : Fintype.card X = q^2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank F _ (n := 3)
      (by simp [Module.finrank_fintype_fun_eq_card])]
    simp [sum_range_succ, Nat.card_eq_fintype_card, q]
    ring
  have ho : Configuration.ProjectivePlane.order X X = q := by
    have h := Configuration.ProjectivePlane.card_points X X
    rw [hc] at h
    nlinarith
  let pts (L : X) := univ.filter (fun x : X => x ∈ L)
  have mem (L x : X) : x ∈ pts L ↔ x ∈ L := by simp [pts]
  refine ProjectivePlane.ofIncidence Fintype.one_lt_card hc (univ.image pts) ?_ ?_ ?_
  · intro A hA
    obtain ⟨L, -, rfl⟩ := mem_image.mp hA
    have h := Configuration.ProjectivePlane.pointCount_eq X L
    rw [ho, Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  · intro x y hxy
    obtain ⟨L, ⟨hx, hy⟩, hu⟩ := Configuration.HasLines.existsUnique_line X X x y hxy
    refine ⟨pts L, ⟨mem_image_of_mem _ (mem_univ _), (mem L x).mpr hx, (mem L y).mpr hy⟩, ?_⟩
    rintro A ⟨hA, hxA, hyA⟩
    obtain ⟨M, -, rfl⟩ := mem_image.mp hA
    rw [hu M ⟨(mem M x).mp hxA, (mem M y).mp hyA⟩]
  · intro A hA B hB
    obtain ⟨L, -, rfl⟩ := mem_image.mp hA
    obtain ⟨M, -, rfl⟩ := mem_image.mp hB
    intro h
    rw [card_eq_one_iff_existsUnique]
    simp only [mem_inter, mem]
    exact Configuration.HasPoints.existsUnique_point X X L M (ne_of_apply_ne pts h)

private theorem field_of_primePower {q : ℕ} (h : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  obtain ⟨p, m, hp, rfl⟩ := (isPrimePow_iff_pow_succ q).mp h
  let _ : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let _ : Fintype (GaloisField p (m+1)) := Fintype.ofFinite _
  exact ⟨GaloisField p (m+1), inferInstance, inferInstance,
    (Nat.card_eq_fintype_card.symm.trans (GaloisField.card p (m+1) (by omega)))⟩

theorem exists_projectivePlane_of_isPrimePow {q : ℕ} (_ : 2 ≤ q) (h : IsPrimePow q) :
    Nonempty (ProjectivePlane q) := by
  obtain ⟨F, _, _, rfl⟩ := field_of_primePower h
  exact ⟨PG2 F⟩

/-! ## Noncollinear triples -/

section PlaneGraph

variable {t : ℕ} (P : ProjectivePlane (t-1))
local notation "X" => Fin (sParam t)

open scoped Classical in
def planeHypergraph : RGraph 3 X where
  edges := (univ.powersetCard 3).filter fun e => ∀ L ∈ P.lines, ¬ e ⊆ L
  uniform _ h := (mem_powersetCard.mp (mem_filter.mp h).1).2

theorem mem_planeHypergraph {e : Finset X} :
    e ∈ (planeHypergraph P).edges ↔ e.card = 3 ∧ ∀ L ∈ P.lines, ¬ e ⊆ L := by
  simp [planeHypergraph]

theorem planeHypergraph_hasPartiteLinks : HasPartiteLinks t (planeHypergraph P) := by
  have ht := P.two_le
  intro x
  let x' : Fin ((t-1)^2 + (t-1) + 1) := x
  let f := equivFinOfCardEq (show (P.pencil x').card = t by rw [P.pencil_card]; omega)
  have hex (y : X) (hy : y ≠ x) : ∃ L : P.pencil x', y ∈ L.val := by
    obtain ⟨L, hL, hx, hyL⟩ := (P.exists_unique_line x y hy.symm).exists
    exact ⟨⟨L, mem_filter.mpr ⟨hL, hx⟩⟩, hyL⟩
  let line (y : X) (hy : y ≠ x) := (hex y hy).choose
  refine ⟨fun y => if hy : y = x then ⟨0, by omega⟩ else f (line y hy), ?_⟩
  rintro y z ⟨_, hy, hz, he⟩ h
  simp only [mem_singleton] at hy hz
  simp only [dite_eq_right hy, dite_eq_right hz] at h
  have heq : line y hy = line z hz := f.injective h
  obtain ⟨hL, hx⟩ := mem_filter.mp (line z hz).property
  apply (mem_planeHypergraph P |>.mp he).2 _ hL
  refine insert_subset_iff.mpr ⟨?_, insert_subset_iff.mpr
    ⟨(hex z hz).choose_spec, singleton_subset_iff.mpr hx⟩⟩
  rw [← heq]
  exact (hex y hy).choose_spec

theorem planeHypergraph_isDaisyFree : IsDaisyFree 3 t (planeHypergraph P) :=
  hasPartiteLinks_imp_daisyFree (planeHypergraph_hasPartiteLinks P)

theorem planeHypergraph_codegrees (S : Finset X) (hS : S.card = 2) :
    codegree (planeHypergraph P) S = (t-1)^2 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
  obtain ⟨L, ⟨hL, hx, hy⟩, hu⟩ := P.exists_unique_line x y hxy
  let l : Finset X := L
  have hl : l.card = t-1+1 := P.line_card L hL
  have hxl : x ∈ l := hx
  have hyl : y ∈ l := hy
  have heq : (univ.filter fun z : X => z ∉ ({x,y} : Finset X) ∧
      insert z {x,y} ∈ (planeHypergraph P).edges) = univ \ l := by
    ext z
    simp only [mem_filter, Finset.mem_sdiff, mem_univ, true_and, mem_planeHypergraph]
    constructor
    · rintro ⟨_, _, h⟩ hz
      have hsub : ({z,x,y} : Finset X) ⊆ l := by
        simp [insert_subset_iff, singleton_subset_iff, hz, hxl, hyl]
      exact h L hL hsub
    · intro hz
      have hn : z ∉ ({x,y} : Finset X) := fun h => hz ((show ({x,y} : Finset X) ⊆ l by
        simp [insert_subset_iff, singleton_subset_iff, hxl, hyl]) h)
      refine ⟨hn, by rw [card_insert_of_notMem hn, hS], ?_⟩
      intro M hM h
      have hM' : M = L := hu M ⟨hM, h (by simp), h (by simp)⟩
      subst M
      exact hz (h (by simp))
  rw [codegree, heq, card_sdiff_of_subset (subset_univ l), hl, card_univ,
    Fintype.card_fin]
  unfold sParam
  omega

include P in
private theorem plane_pair : ∃ S : Finset X, S.card = 2 := by
  have h : 2 ≤ (univ : Finset X).card := by
    rw [card_univ, Fintype.card_fin]
    unfold sParam
    have := P.two_le
    omega
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq h
  exact ⟨S, hS⟩

theorem planeHypergraph_nonempty : (planeHypergraph P).edges.Nonempty := by
  obtain ⟨S, hS⟩ := plane_pair P
  have hp : 0 < codegree (planeHypergraph P) S := by
    rw [planeHypergraph_codegrees P S hS]
    have := P.two_le
    positivity
  obtain ⟨z, _, hz⟩ := codegree_pos_iff.mp hp
  exact ⟨_, hz⟩

theorem planeHypergraph_minPosCodegree : minPosCodegree (planeHypergraph P) = (t-1)^2 := by
  obtain ⟨S, hS⟩ := plane_pair P
  apply le_antisymm
  · have hp : 0 < codegree (planeHypergraph P) S := by
      rw [planeHypergraph_codegrees P S hS]
      have := P.two_le
      positivity
    exact (minPosCodegree_le hS hp).trans_eq (planeHypergraph_codegrees P S hS)
  · exact (le_minPosCodegree_iff (by decide) (planeHypergraph_nonempty P)).mpr
      fun S hS _ => (planeHypergraph_codegrees P S hS).ge

theorem plane_imp_gammaPlus_ge_cStar (_ : 3 ≤ t) (h : Nonempty (ProjectivePlane (t-1))) :
    cStar t ≤ gammaPlus 3 t := by
  obtain ⟨P⟩ := h
  have hle := minPosCodegree_div_le_gammaPlus (planeHypergraph_nonempty P)
    (planeHypergraph_isDaisyFree P)
  rwa [planeHypergraph_minPosCodegree, Nat.cast_pow] at hle

theorem planeHypergraph_dbar :
    dbar (planeHypergraph P) =
      ((sParam t : ℝ) - 1) * (qParam t : ℝ)^2 / (sParam t : ℝ)^2 := by
  have hsum (x y : X) : (∑ z, I3 (planeHypergraph P) x y z) =
      if y = x then 0 else (qParam t : ℝ)^2 := by
    by_cases he : y = x
    · simp [I3, I3Prop, he]
    rw [ite_eq_right he, qParam, ← Nat.cast_pow]
    refine Eq.trans ?_ (congrArg Nat.cast (planeHypergraph_codegrees P {x,y} (card_pair (Ne.symm he))))
    unfold I3 codegree
    rw [sum_boole]
    congr 2
    ext z
    simp only [mem_filter, I3Prop, mem_insert, mem_singleton, not_or, mem_univ, true_and,
      insert_comm z x, pair_comm z y, ne_eq, Ne.symm he, not_false_eq_true]
    grind
  have hs : 0 < sParam t := by unfold sParam; positivity
  rw [dbar_eq_sum]
  simp only [hsum, Fintype.card_fin]
  have hif (y x : X) (a : ℝ) : (if y = x then 0 else a) = a - (if y = x then a else 0) := by
    split <;> simp
  simp_rw [hif]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

end PlaneGraph

/-! ## Goldwasser's recursion -/

section Recursion

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {t : ℕ}

/-- Use G across distinct classes and H inside each class. A triple meeting
exactly two classes fails both tests. -/
def goldwasserStep (G : RGraph 3 V) (H : RGraph 3 W) : RGraph 3 (V × W) where
  edges := (univ.powersetCard 3).filter fun e =>
    e.image Prod.fst ∈ G.edges ∨
      (e.image Prod.fst).card ≤ 1 ∧ e.image Prod.snd ∈ H.edges
  uniform _ h := (mem_powersetCard.mp (mem_filter.mp h).1).2

private theorem triple_iff (G : RGraph 3 V) (x y z : V) :
    I3Prop G x y z ↔ ({x,y,z} : Finset V) ∈ G.edges :=
  ⟨fun h => h.2.2.2, fun h => by
    obtain ⟨a,b,c⟩ := card_triple_eq_three_iff.mp (G.uniform _ h)
    exact ⟨a,b,c,h⟩⟩

private theorem goldwasser_triple (G : RGraph 3 V) (H : RGraph 3 W) (x y z : V × W) :
    I3Prop (goldwasserStep G H) x y z ↔
      I3Prop G x.1 y.1 z.1 ∨ x.1 = z.1 ∧ y.1 = z.1 ∧ I3Prop H x.2 y.2 z.2 := by
  have hsmall : ({x.1,y.1,z.1} : Finset V).card ≤ 1 ↔ x.1 = z.1 ∧ y.1 = z.1 := by
    constructor
    · intro h
      exact ⟨card_le_one.mp h _ (by simp) _ (by simp), card_le_one.mp h _ (by simp) _ (by simp)⟩
    · rintro ⟨h,k⟩
      simp [h,k]
  rw [triple_iff]
  simp only [goldwasserStep, mem_filter, mem_powersetCard, subset_univ, true_and,
    image_insert, image_singleton, hsmall, and_assoc, ← triple_iff]
  refine ⟨And.right, fun h => ⟨card_triple_eq_three_iff.mpr ?_, h⟩⟩
  rcases h with h | ⟨_, _, h⟩
  · exact ⟨ne_of_apply_ne Prod.fst h.1, ne_of_apply_ne Prod.fst h.2.1,
      ne_of_apply_ne Prod.fst h.2.2.1⟩
  · exact ⟨ne_of_apply_ne Prod.snd h.1, ne_of_apply_ne Prod.snd h.2.1,
      ne_of_apply_ne Prod.snd h.2.2.1⟩

theorem goldwasserStep_partite {G : RGraph 3 V} {H : RGraph 3 W}
    (hG : HasPartiteLinks t G) (hH : HasPartiteLinks t H) :
    HasPartiteLinks t (goldwasserStep G H) := by
  intro z
  obtain ⟨c, hc⟩ := hG z.1
  obtain ⟨d, hd⟩ := hH z.2
  refine ⟨fun x => if x.1 = z.1 then d x.2 else c x.1, ?_⟩
  intro x y h
  rcases (goldwasser_triple G H x y z).mp ((triple_iff _ _ _ _).mpr h.2.2.2) with h | ⟨a,b,h⟩
  · simp only [ite_eq_right h.2.1, ite_eq_right h.2.2.1]
    exact hc _ _ ⟨h.1, by simpa using h.2.1, by simpa using h.2.2.1, h.2.2.2⟩
  · simp only [a, b, ↓reduceIte]
    exact hd _ _ ⟨h.1, by simpa using h.2.1, by simpa using h.2.2.1, h.2.2.2⟩

private theorem goldwasser_indicator (G : RGraph 3 V) (H : RGraph 3 W)
    (x y z : V) (a b c : W) :
    I3 (goldwasserStep G H) (x,a) (y,b) (z,c) =
      I3 G x y z + if x = z then (if y = z then I3 H a b c else 0) else 0 := by
  by_cases hx : x = z
  · subst x
    have h : ¬ I3Prop G z y z := fun h => h.2.1 rfl
    simp only [I3, goldwasser_triple, h, false_or, true_and, ↓reduceIte]
    by_cases hy : y = z <;> simp [hy]
  · simp [I3, goldwasser_triple, hx]

theorem goldwasserStep_dbar [Nonempty V] [Nonempty W] (G : RGraph 3 V) (H : RGraph 3 W) :
    dbar (goldwasserStep G H) = dbar G + dbar H / (Fintype.card V : ℝ)^2 := by
  rw [dbar_eq_sum, dbar_eq_sum, dbar_eq_sum, Fintype.card_prod]
  have hi (x y : V) (f : W → ℝ) :
      (∑ i, if x = y then f i else 0) = if x = y then ∑ i, f i else 0 := by
    by_cases h : x = y <;> simp [h]
  simp only [Fintype.sum_prod_type, goldwasser_indicator, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum, hi, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte,
    Nat.cast_mul]
  field_simp

private theorem dbar_relabel (H : RGraph 3 V) (e : W ≃ V) :
    dbar (pullGraph H e) = dbar H := by
  simp only [dbar_eq_sum, I3_pullGraph, Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun x => ?_
  refine Fintype.sum_equiv e _ _ fun y => ?_
  exact e.sum_comp (I3 H (e x) (e y))

end Recursion

section Goldwasser

variable {t : ℕ} (P : ProjectivePlane (t-1))

def splitClass (s j : ℕ) : Fin (s^(j+1)) ≃ Fin s × Fin (s^j) :=
  (Fintype.equivFinOfCardEq (by simp [pow_succ, mul_comm] :
    Fintype.card (Fin s × Fin (s^j)) = s^(j+1))).symm

/-- The depth-zero graph is a singleton. Each step adds one class coordinate. -/
def goldwasser : ∀ j : ℕ, RGraph 3 (Fin ((sParam t)^j))
  | 0 => emptyGraph 3 _
  | j+1 => pullGraph (goldwasserStep (planeHypergraph P) (goldwasser j))
      (splitClass (sParam t) j)

theorem goldwasser_hasPartiteLinks (j : ℕ) : HasPartiteLinks t (goldwasser P j) := by
  induction j with
  | zero =>
    have := P.two_le
    exact fun _ => ⟨fun _ => ⟨0, by omega⟩, fun _ _ h => (notMem_empty _ h.2.2.2).elim⟩
  | succ j ih =>
    exact pullGraph_partite (goldwasserStep_partite (planeHypergraph_hasPartiteLinks P) ih) _

theorem goldwasser_zero : dbar (goldwasser P 0) = 0 := by
  rw [dbar_eq_ordered_density, goldwasser]
  simp [emptyGraph]
  rfl

theorem goldwasser_succ (j : ℕ) :
    dbar (goldwasser P (j+1)) =
      ((sParam t : ℝ) - 1) * (qParam t : ℝ)^2 / (sParam t : ℝ)^2 +
        dbar (goldwasser P j) / (sParam t : ℝ)^2 := by
  have : NeZero (sParam t) := ⟨by unfold sParam; omega⟩
  rw [goldwasser, dbar_relabel, goldwasserStep_dbar, Fintype.card_fin, planeHypergraph_dbar]

include P in
private theorem order_gt_one : 1 < sParam t := by
  have := P.two_le
  unfold sParam
  omega

theorem tendsto_goldwasser : Tendsto (fun j => dbar (goldwasser P j)) atTop (𝓝 (rhoStar t)) := by
  let a := 1 / (sParam t : ℝ)^2
  have ha : 1 < (sParam t : ℝ)^2 :=
    one_lt_pow₀ (by exact_mod_cast order_gt_one P) (by decide)
  have h (j : ℕ) : dbar (goldwasser P j) = rhoStar t - rhoStar t * a^j := by
    induction j with
    | zero => rw [goldwasser_zero, pow_zero, mul_one, sub_self]
    | succ j ih =>
      rw [goldwasser_succ, ih, pow_succ a j]
      have hf := rhoStar_fixed_point t
      unfold a
      simp only [div_eq_mul_inv] at hf ⊢
      linarith only [hf]
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (r := a)
    (by unfold a; positivity) ((div_lt_one (by linarith)).mpr ha)
  simp_rw [h]
  simpa using (hl.const_mul (rhoStar t)).const_sub (rhoStar t)

private theorem tendsto_link_ordered (t : ℕ) :
    Tendsto (fun n : ℕ => 6 * (exLink t n : ℝ) / (n : ℝ)^3) atTop (𝓝 (piLink t)) := by
  have hl := (tendsto_piLink t).mul (tendsto_distinct_ratio 3)
  rw [mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hc := Nat.choose_pos hn
  simp only [linkDensity, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat]
  field_simp

theorem plane_imp_piLink_ge_rhoStar (_ : 3 ≤ t) (h : Nonempty (ProjectivePlane (t-1))) :
    rhoStar t ≤ piLink t := by
  obtain ⟨P⟩ := h
  apply le_of_tendsto_of_tendsto' (tendsto_goldwasser P)
    ((tendsto_link_ordered t).comp (tendsto_pow_atTop_atTop_of_one_lt (order_gt_one P)))
  intro j
  rw [dbar_eq_ordered_density, Fintype.card_fin]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (edgeCount_le_exLink (goldwasser_hasPartiteLinks P j))) (by norm_num)) (by positivity)

theorem plane_imp_piDaisy_ge_rhoStar (ht : 3 ≤ t) (h : Nonempty (ProjectivePlane (t-1))) :
    rhoStar t ≤ piDaisy 3 t :=
  (plane_imp_piLink_ge_rhoStar ht h).trans (piLink_le_piDaisy3 (by omega))

end Goldwasser

/-! ## Ordered edges and balanced independent blow-ups in any uniformity -/

section Ordered

variable {V : Type*} [Fintype V] [DecidableEq V] {r t : ℕ}

private def tuples (H : RGraph r V) : Finset (Fin r → V) :=
  univ.filter fun f => univ.image f ∈ H.edges

omit [Fintype V] in
private theorem full_image_injective {f : Fin r → V} (h : (univ.image f).card = r) :
    Function.Injective f := by
  exact fun _ _ hxy => card_image_iff.mp (h.trans (card_fin r).symm)
    (mem_univ _) (mem_univ _) hxy

/-- The fiber above an edge consists of all bijections from Fin r to that edge. -/
private theorem tuples_card (H : RGraph r V) :
    (tuples H).card = r.factorial * H.edges.card := by
  classical
  unfold tuples
  rw [← sum_card_fiberwise_eq_card_filter, mul_comm]
  apply sum_const_nat
  intro e he
  have heq := (equivFinOfCardEq (H.uniform e he)).symm
  have hec : (univ : Finset (Fin r ≃ ↥e)).card = r.factorial := by
    rw [card_univ, Fintype.card_equiv heq, Fintype.card_fin]
  rw [← hec]
  symm
  refine card_bij (fun (a : Fin r ≃ ↥e) _ i => (a i).val) ?_ ?_ ?_
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext x
    exact ⟨fun h => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (a i).property, fun hx => mem_image.mpr
        ⟨a.symm ⟨x,hx⟩, mem_univ _, by simp⟩⟩
  · intro a _ b _ h
    exact Equiv.ext fun i => Subtype.ext (congrFun h i)
  · intro f hf
    have h := (mem_filter.mp hf).2
    let g : Fin r → ↥e := fun i => ⟨f i, by rw [← h]; exact mem_image_of_mem _ (mem_univ i)⟩
    have hg : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_, Fintype.card_congr heq⟩
      exact fun i j hij => full_image_injective (f := f) ((congrArg Finset.card h).trans (H.uniform e he))
        (congrArg Subtype.val hij)
    exact ⟨Equiv.ofBijective _ hg, mem_univ _, rfl⟩

private def blowEquiv (V : Type*) [Fintype V] (b : ℕ) :
    Fin (Fintype.card V * b) ≃ V × Fin b :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (V × Fin b) = Fintype.card V * b)).symm

/-- Each position of an ordered edge chooses its clone independently. -/
private theorem tuples_blowup (H : RGraph r V) (b : ℕ) :
    (tuples (pullGraph H (fun x => (blowEquiv V b x).1))).card = (tuples H).card * b^r := by
  let e := blowEquiv V b
  let p := fun x => (e x).1
  have h (f : Fin r → Fin (Fintype.card V * b)) :
      f ∈ tuples (pullGraph H p) ↔ (p ∘ f) ∈ tuples H := by
    simp only [tuples, mem_filter, mem_univ, true_and, mem_pullGraph, image_image]
    refine ⟨And.right, fun hf => ⟨?_, hf⟩⟩
    have hi := full_image_injective (H.uniform _ hf)
    rw [card_image_of_injective _ (Function.Injective.of_comp hi), card_fin]
  have hb : (univ : Finset (Fin r → Fin b)).card = b^r := by simp
  rw [← hb, ← card_product]
  refine card_bij' (fun f _ => (p ∘ f, fun i => (e (f i)).2))
    (fun a _ i => e.symm (a.1 i, a.2 i)) ?_ ?_ ?_ ?_
  · exact fun f hf => mem_product.mpr ⟨(h f).mp hf, mem_univ _⟩
  · intro a ha
    apply (h _).mpr
    simpa [p, Function.comp_def] using (mem_product.mp ha).1
  · intro f _
    funext i
    simp [p]
  · intro a _
    simp [p, Function.comp_def]

theorem ordered_density_le_piDaisy [Nonempty V] (H : RGraph r V) (ht : 2 ≤ t)
    (h : IsDaisyFree r t H) :
    (r.factorial : ℝ) * H.edges.card / (Fintype.card V : ℝ)^r ≤ piDaisy r t := by
  have hl : Tendsto (fun b : ℕ => Fintype.card V * b) atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_mul_of_pos_left b Fintype.card_pos) tendsto_id
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_ordered_extremal r ht).comp hl)
  filter_upwards [eventually_gt_atTop 0] with b hb
  let G := pullGraph H (fun x => (blowEquiv V b x).1)
  have hc : r.factorial * G.edges.card = r.factorial * H.edges.card * b^r := by
    rw [← tuples_card, tuples_blowup, tuples_card]
  calc
    _ = ((r.factorial * G.edges.card : ℕ) : ℝ) / ((Fintype.card V * b : ℕ) : ℝ)^r := by
      rw [hc]
      push_cast
      rw [mul_pow]
      field_simp
    _ ≤ _ := by
      rw [Nat.cast_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (edgeCount_le_exDaisy (pullGraph_daisyFree ht h _))) (by positivity))
          (by positivity)

end Ordered

/-! ## Ellis–Ivan–Leader basis graphs -/

section Bases

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] {r t : ℕ}

open scoped Classical in
def basisGraph (r : ℕ) : RGraph r (Fin r → F) where
  edges := (univ.powersetCard r).filter fun e => LinearIndepOn F id (e : Set (Fin r → F))
  uniform _ h := (mem_powersetCard.mp (mem_filter.mp h).1).2

theorem mem_basisGraph {e : Finset (Fin r → F)} :
    e ∈ (basisGraph F r).edges ↔ e.card = r ∧ LinearIndepOn F id (e : Set (Fin r → F)) := by
  simp [basisGraph]

private theorem link_independence {S : Finset (Fin r → F)} {x y}
    (h : linkGraph (basisGraph F r) S x y) :
    LinearIndepOn F id (S : Set (Fin r → F)) ∧
    y ∉ Submodule.span F (S : Set (Fin r → F)) ∧
    x ∉ Submodule.span F (insert y (S : Set (Fin r → F))) := by
  obtain ⟨hxy, hx, hy, he⟩ := h
  have hi := ((mem_basisGraph F).mp he).2
  rw [coe_insert, coe_insert, linearIndepOn_insert (by simp [hxy, hx]),
    linearIndepOn_insert (by simpa using hy)] at hi
  rw [Set.image_id, Set.image_id] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

/-- A dependent center has empty link. At an independent center the colors
are projective points of the two-dimensional quotient. Vectors that map
to zero are isolated and can be assigned color zero. -/
theorem basisGraph_link_coloring (hr : 2 ≤ r) (ht : Fintype.card F + 1 = t)
    (S : Finset (Fin r → F)) (hs : S.card = r - 2) :
    ∃ c, IsProperColoring t (linkGraph (basisGraph F r) S) c := by
  classical
  let zero : Fin t := ⟨0, by omega⟩
  by_cases hi : LinearIndepOn F id (S : Set (Fin r → F))
  · let U := Submodule.span F (S : Set (Fin r → F))
    have hd : Module.finrank F U = r - 2 := by
      have hli : LinearIndependent F (fun v : ↥S => v.val) := hi
      have h := finrank_span_eq_card hli
      have he : Set.range (fun v : ↥S => v.val) = (S : Set (Fin r → F)) := by
        ext v
        simp
      rw [he, Fintype.card_coe, hs] at h
      exact h
    have hq : Module.finrank F ((Fin r → F) ⧸ U) = 2 := by
      have h := U.finrank_quotient_add_finrank
      rw [hd, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      omega
    let Q := ℙ F ((Fin r → F) ⧸ U)
    let _ : Fintype Q := Fintype.ofFinite _
    have hcard : Fintype.card Q = t := by
      rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank_two F _ hq,
        Nat.card_eq_fintype_card, ht]
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨fun x => if hx : U.mkQ x = 0 then zero else
      e (Projectivization.mk F (U.mkQ x) hx), ?_⟩
    intro x y h
    obtain ⟨_, hy, hx⟩ := link_independence F h
    have hx' : U.mkQ x ≠ 0 := fun he => hx <|
      Submodule.span_mono (Set.subset_insert _ _) ((Submodule.Quotient.mk_eq_zero U).mp he)
    have hy' : U.mkQ y ≠ 0 := fun he => hy ((Submodule.Quotient.mk_eq_zero U).mp he)
    simp only [dite_eq_right hx', dite_eq_right hy', ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro he
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ hx' hy').mp he
    apply hx
    refine Submodule.mem_span_insert.mpr ⟨a, x - a • y, ?_, by abel⟩
    apply (Submodule.Quotient.eq U).mp
    change U.mkQ x = U.mkQ (a • y)
    rw [map_smul, ha]
  · exact ⟨fun _ => zero, fun _ _ h => (hi (link_independence F h).1).elim⟩

theorem basisGraph_isDaisyFree (hr : 2 ≤ r) (ht : Fintype.card F + 1 = t) :
    IsDaisyFree r t (basisGraph F r) := by
  rintro S hs ⟨K, hk, hK⟩
  obtain ⟨c, hc⟩ := basisGraph_link_coloring F hr ht S hs
  have h := card_le_card_of_injOn (s := K) (t := univ) c (fun _ _ => mem_univ _)
    (fun x hx y hy he => by
      by_contra h
      exact hc x y (hK x hx y hy h) he)
  simp [hk] at h

theorem basisGraph_ordered_count (r : ℕ) :
    r.factorial * (basisGraph F r).edges.card =
    ∏ i : Fin r, (Fintype.card F ^ r - Fintype.card F ^ i.val) := by
  classical
  have heq : tuples (basisGraph F r) =
      univ.filter (fun f : Fin r → Fin r → F => LinearIndependent F f) := by
    ext f
    simp only [tuples, mem_filter, mem_univ, true_and, mem_basisGraph, coe_image,
      coe_univ, Set.image_univ]
    constructor
    · rintro ⟨hc,hi⟩
      exact (linearIndepOn_range_iff (full_image_injective hc) id).mp hi
    · intro h
      exact ⟨(card_image_of_injective _ h.injective).trans (card_fin r),
        (linearIndepOn_range_iff h.injective id).mpr h⟩
  rw [← tuples_card, heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_linearIndependent (by simp [Module.finrank_fintype_fun_eq_card]),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end Bases

private theorem count_ratio {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ((∏ i : Fin r, (q^r - q^i.val) : ℕ) : ℝ) / ((q : ℝ)^r)^r =
      ∏ i ∈ range r, (1 - (1 / (q : ℝ))^(i+1)) := by
  rw [← Finset.prod_range (fun i => q^r - q^i), Nat.cast_prod,
    ← prod_range_reflect (fun i => (1 - (1 / (q : ℝ))^(i+1))) r]
  have hd : ((q : ℝ)^r)^r = ∏ _i ∈ range r, (q : ℝ)^r := by simp
  rw [hd, ← prod_div_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hil := mem_range.mp hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq hil.le), Nat.cast_pow, Nat.cast_pow,
    sub_div, div_self (by positivity : (q : ℝ)^r ≠ 0), div_pow, one_pow]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul,
    show i + (r - 1 - i + 1) = r by omega]

theorem basisGraph_ordered_density (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :
    (r.factorial : ℝ) * (basisGraph F r).edges.card / ((Fintype.card F : ℝ)^r)^r =
      ∏ i ∈ range r, (1 - (1 / (Fintype.card F : ℝ))^(i+1)) := by
  rw [← Nat.cast_mul, basisGraph_ordered_count, count_ratio Fintype.card_pos]

theorem prime_power_product_lower {t r : ℕ} (ht : 3 ≤ t) (hr : 2 ≤ r)
    (hp : IsPrimePow (t-1)) :
    (∏ i ∈ range r, (1 - (1 / ((t-1 : ℕ) : ℝ))^(i+1))) ≤ piDaisy r t := by
  classical
  obtain ⟨F, _, _, hF⟩ := field_of_primePower hp
  have h := ordered_density_le_piDaisy (basisGraph F r) (by omega : 2 ≤ t)
    (basisGraph_isDaisyFree F hr (by omega))
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, basisGraph_ordered_density, hF] at h
  exact h

/-! ## The geometric tail and the upper bound on the gap -/

private theorem geometric_tail {x : ℝ} (hx : 0 < x) (hx' : x < 1) (k j : ℕ) :
    1 - x^j / (1-x) ≤ ∏ i ∈ range k, (1 - x^(i+j)) := by
  have hd := sub_pos.mpr hx'
  induction k generalizing j with
  | zero =>
    simp only [range_zero, prod_empty]
    exact sub_le_self _ (by positivity)
  | succ k ih =>
    rw [prod_range_succ', zero_add]
    simp_rw [show ∀ i : ℕ, i+1+j = i+(j+1) from fun _ => by omega]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (j+1))
      (sub_nonneg.mpr (pow_le_one₀ hx.le hx'.le)))
    rw [pow_succ]
    field_simp
    nlinarith [show 0 ≤ (x^j)^2 * x by positivity]

theorem product_tail_identity {x : ℝ} (hx : x ≤ 1/2) :
    (1-x) * (1-x^2) * (1 - x^3/(1-x)) = 1-x-x^2+x^5 := by
  have : 0 < 1-x := by linarith
  field_simp
  ring

theorem product_tail_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) {r : ℕ} (hr : 2 ≤ r) :
    1-x-x^2+x^5 ≤ ∏ i ∈ range r, (1 - x^(i+1)) := by
  have h : x < 1 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [prod_range_add, ← product_tail_identity hx']
  have hp : (∏ i ∈ range 2, (1 - x^(i+1))) = (1-x)*(1-x^2) := by
    norm_num [prod_range_succ]
  rw [hp]
  simp_rw [show ∀ i : ℕ, 2+i+1 = i+3 from fun _ => by omega]
  exact mul_le_mul_of_nonneg_left (geometric_tail hx h k 3)
    (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (pow_le_one₀ hx.le h.le)))

theorem rhoStar_tail_gap {t : ℕ} (ht : 3 ≤ t) :
    let x := 1 / ((t-1 : ℕ) : ℝ)
    rhoStar t - (1-x-x^2+x^5) < 3*x^3 := by
  intro x
  have hq : 0 < ((t-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t-1)
  have hx : 0 < x := by unfold x; positivity
  have hρ : rhoStar t = 1/(1+x+2*x^2) := by
    unfold rhoStar sParam x
    push_cast
    field_simp
    ring
  rw [hρ, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  nlinarith only [show 0 < x^4 by positivity, show 0 < x^5 by positivity,
    show 0 < x^6 by positivity, show 0 < x^7 by positivity]

theorem prime_power_separation_upper {t r : ℕ} (ht : 3 ≤ t) (hr : 4 ≤ r)
    (hp : IsPrimePow (t-1)) :
    rhoStar t - piDaisy r t < 3 / ((t-1 : ℕ) : ℝ)^3 := by
  have hq : (2 : ℝ) ≤ ((t-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ t-1)
  have hx : 0 < 1 / ((t-1 : ℕ) : ℝ) := by positivity
  have hb := product_tail_lower hx (one_div_le_one_div_of_le (by norm_num) hq) (by omega : 2 ≤ r)
  have h := hb.trans (prime_power_product_lower ht (by omega) hp)
  refine lt_of_le_of_lt (sub_le_sub_left h (rhoStar t)) ?_
  simpa only [div_pow, one_pow, ← mul_div_assoc, mul_one] using rhoStar_tail_gap ht

/-! ## Bruck–Ryser over the rationals -/

namespace ProjectivePlane

open Matrix

variable {q : ℕ} (P : ProjectivePlane q)

local notation "V" => Fin (q^2 + q + 1)

/-- Rows are lines and columns are points. -/
def incidence : Matrix V V ℚ :=
  Matrix.of fun i j => if j ∈ ((equivFinOfCardEq P.lines_card).symm i).val then 1 else 0

theorem incidence_gram :
    P.incidence * P.incidenceᵀ = (q : ℚ) • (1 : Matrix V V ℚ) +
      Matrix.of (fun _ _ => (1 : ℚ)) := by
  let L := (equivFinOfCardEq P.lines_card).symm
  ext i j
  have h : ∑ k : V, P.incidence i k * P.incidence j k =
      (((L i).val ∩ (L j).val).card : ℚ) := by
    have he (k : V) : P.incidence i k * P.incidence j k =
        if k ∈ (L i).val ∩ (L j).val then (1 : ℚ) else 0 := by
      change (if k ∈ (L i).val then (1 : ℚ) else 0) * (if k ∈ (L j).val then 1 else 0) = _
      by_cases hi : k ∈ (L i).val <;> simp [hi]
    simp only [he, sum_boole, filter_mem_eq_inter, univ_inter]
  rw [Matrix.mul_apply]
  simp only [transpose_apply, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.of_apply]
  by_cases he : i = j
  · subst j
    simp [P.line_card _ (L i).property]
  · have hn : (L i).val ≠ (L j).val := fun h => he (L.injective (Subtype.ext h))
    simp [he, P.inter_card _ (L i).property _ (L j).property hn]

/-- Apply the transpose to variables indexed by the lines. -/
theorem incidence_squares (x : V → ℚ) :
    (∑ i, (P.incidenceᵀ *ᵥ x) i ^ 2) =
      (q : ℚ) * ∑ i, x i ^ 2 + (∑ i, x i)^2 := by
  let J : Matrix V V ℚ := Matrix.of (fun _ _ => 1)
  have hJ : J *ᵥ x = fun _ => ∑ i, x i := by
    ext i
    simp [J, mulVec, dotProduct]
  have he : (P.incidenceᵀ *ᵥ x) ⬝ᵥ (P.incidenceᵀ *ᵥ x) =
      x ⬝ᵥ ((P.incidence * P.incidenceᵀ) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose]
  rw [P.incidence_gram, add_mulVec, smul_mulVec, one_mulVec, hJ,
    dotProduct_add, dotProduct_smul] at he
  simpa only [dotProduct, smul_eq_mul, ← sum_mul, sq] using he

end ProjectivePlane

namespace BruckRyser

/-- A block of the four-square transformation, expressed in coordinate forms. -/
private def block (a b c d : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  let p : Fin 4 → (Fin 4 → ℚ) →ₗ[ℚ] ℚ := fun i => LinearMap.proj i
  LinearMap.pi ![a • p 0 - b • p 1 - c • p 2 - d • p 3,
    a • p 1 + b • p 0 + c • p 3 - d • p 2,
    a • p 2 - b • p 3 + c • p 0 + d • p 1,
    a • p 3 + b • p 2 - c • p 1 + d • p 0]

private theorem block_norm (a b c d : ℚ) (x : Fin 4 → ℚ) :
    (∑ i, (block a b c d x i)^2) = (a^2 + b^2 + c^2 + d^2) * ∑ i, (x i)^2 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  exact euler_four_squares a b c d (x 0) (x 1) (x 2) (x 3)

/-- Group the coordinates into blocks of four. Positive definiteness gives
injectivity, and finite dimension then gives a rational inverse. -/
private theorem four_square_equiv (I : Type) [Fintype I] (hI : 4 ∣ Fintype.card I)
    {q : ℕ} (hq : 0 < q) :
    ∃ B : (I → ℚ) ≃ₗ[ℚ] (I → ℚ), ∀ x, (∑ i, (B x i)^2) = (q : ℚ) * ∑ i, (x i)^2 := by
  classical
  obtain ⟨k, hk⟩ := hI
  let e : Fin k × Fin 4 ≃ I := Fintype.equivOfCardEq (by simp [hk, mul_comm])
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares q
  have he' : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 = q := by exact_mod_cast he
  let f (j : Fin k) : (I → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    LinearMap.pi fun i => LinearMap.proj (e (j,i))
  let T (j : Fin k) := (block a b c d).comp (f j)
  let B : (I → ℚ) →ₗ[ℚ] (I → ℚ) := LinearMap.pi fun i =>
    (LinearMap.proj (e.symm i).2).comp (T (e.symm i).1)
  have hnorm (x : I → ℚ) : (∑ i, (B x i)^2) = (q : ℚ) * ∑ i, (x i)^2 := by
    rw [← e.sum_comp (fun i => (B x i)^2), ← e.sum_comp (fun i => (x i)^2),
      Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h (i : Fin 4) : B x (e (j,i)) = block a b c d (f j x) i := by
      simp [B, T]
    simp_rw [h]
    rw [block_norm, he']
    rfl
  have hi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz := hnorm x
    rw [hx] at hz
    have hs : ∑ i, (x i)^2 = 0 := by
      apply (mul_eq_zero.mp (show (q : ℚ) * ∑ i, (x i)^2 = 0 by simpa using hz.symm)).resolve_left
      positivity
    funext i
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i
      (mem_univ i))
  exact ⟨LinearEquiv.ofBijective B ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, hnorm⟩

/-- In the transformed coordinates, solve one equation Yᵢ = ±zᵢ
at a time. Only coordinate i changes under the substitution. The extra
coordinate (none) therefore stays equal to one. -/
private theorem eliminate {I : Type} (s : Finset I)
    (Y : I → (Option I → ℚ) →ₗ[ℚ] ℚ) :
    ∃ z : Option I → ℚ, z none = 1 ∧ ∀ i ∈ s, (Y i z)^2 = (z (some i))^2 := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty => exact ⟨fun _ => 1, rfl, by simp⟩
  | @insert i s hi ih =>
    let v : Option I → ℚ := fun j => if j = some i then 1 else 0
    have hv : v (some i) = 1 := by simp [v]
    obtain ⟨a, ha, hne⟩ : ∃ a : ℚ, a^2 = 1 ∧ Y i v - a ≠ 0 := by
      by_cases h : Y i v = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr h⟩
    let p : (Option I → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj (some i)
    let l := Y i - a • p
    have hl : l v ≠ 0 := by simpa [l, p, hv] using hne
    let R : (Option I → ℚ) →ₗ[ℚ] (Option I → ℚ) :=
      LinearMap.id - ((l v)⁻¹ • l).smulRight v
    have fix (z : Option I → ℚ) (j : Option I) (hj : j ≠ some i) : R z j = z j := by
      simp [R, v, hj]
    have killed (z : Option I → ℚ) : l (R z) = 0 := by
      change l (z - ((l v)⁻¹ * l z) • v) = 0
      rw [map_sub, map_smul, smul_eq_mul]
      field_simp
      ring
    obtain ⟨z, hz, h⟩ := ih (fun j => (Y j).comp R)
    refine ⟨R z, (fix z none (by simp)).trans hz, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have he : Y j (R z) = a * (R z (some j)) := sub_eq_zero.mp (killed z)
      rw [he, mul_pow, ha, one_mul]
    · rw [fix z (some j) (by rintro he; exact hi (Option.some.inj he ▸ hj))]
      exact h j hj

/-- After cancellation the extra original coordinate cannot vanish,
since the extra transformed coordinate is one. -/
private theorem rational_squares {q : ℕ} (hq : 2 ≤ q) (P : ProjectivePlane q)
    (hm : q % 4 = 1 ∨ q % 4 = 2) :
    ∃ u v : ℚ, (q : ℚ) = u^2 + v^2 := by
  let I := Fin (q^2 + q + 1)
  have hI : 4 ∣ Fintype.card (Option I) := by
    rw [Fintype.card_option, Fintype.card_fin, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod, Nat.add_mod (q^2 + q), Nat.add_mod (q^2), Nat.pow_mod]
    rcases hm with h | h <;> rw [h]
  obtain ⟨B, hB⟩ := four_square_equiv (Option I) hI (by omega : 0 < q)
  let rest : (Option I → ℚ) →ₗ[ℚ] (I → ℚ) := LinearMap.pi fun i => LinearMap.proj (some i)
  let Y := P.incidence.transpose.mulVecLin.comp (rest.comp B.symm.toLinearMap)
  obtain ⟨z, hz, hy⟩ := eliminate (univ : Finset I) (fun i => (LinearMap.proj i).comp Y)
  let x := B.symm z
  let w := ∑ i, rest x i
  have h1 : (∑ i, (Y z i)^2) = ∑ i, (z (some i))^2 := sum_congr rfl hy
  have h2 : (∑ i, (Y z i)^2) = (q : ℚ) * ∑ i, (rest x i)^2 + w^2 :=
    P.incidence_squares (rest x)
  have h3 := hB (B.symm z)
  rw [B.apply_symm_apply, Fintype.sum_option, Fintype.sum_option, hz] at h3
  change 1^2 + (∑ i, (z (some i))^2) =
    (q : ℚ) * ((x none)^2 + ∑ i, (rest x i)^2) at h3
  have he : (q : ℚ) * (x none)^2 = 1 + w^2 := by linarith only [h1,h2,h3]
  have hx : x none ≠ 0 := by
    intro h
    rw [h] at he
    nlinarith [sq_nonneg w]
  refine ⟨1 / x none, w / x none, ?_⟩
  rw [div_pow, div_pow, ← add_div, one_pow, eq_div_iff (by positivity), he]

/-- Clear both rational denominators, then remove their square using the
two-square criterion at primes congruent to three modulo four. -/
private theorem integral_squares {q : ℕ} (hq : 0 < q) (u v : ℚ)
    (h : (q : ℚ) = u^2 + v^2) : ∃ a b : ℕ, q = a^2 + b^2 := by
  let c := u.den * v.den
  let a := u.num * (v.den : ℤ)
  let b := v.num * (u.den : ℤ)
  have hu : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have hv : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have hrat : (q : ℚ) * (c : ℚ)^2 = (a : ℚ)^2 + (b : ℚ)^2 := by
    unfold c a b
    push_cast
    rw [← u.num_div_den, ← v.num_div_den] at h
    rw [h]
    field_simp
  have hi : (q : ℤ) * (c : ℤ)^2 = a^2 + b^2 := by exact_mod_cast hrat
  rw [← Int.natAbs_sq a, ← Int.natAbs_sq b] at hi
  have hn : q * c^2 = a.natAbs^2 + b.natAbs^2 := by exact_mod_cast hi
  have hc : c ≠ 0 := Nat.mul_ne_zero u.den_nz v.den_nz
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hp4
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hmem := Nat.primeFactors_mono (dvd_mul_right q (c^2)) (by positivity) hp
  have he := Nat.eq_sq_add_sq_iff.mp ⟨_, _, hn⟩ p hmem hp4
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hq.ne' (by positivity), Nat.multiplicity_pow,
    Nat.even_add] at he
  rw [Nat.padicValNat_def]
  exact he.mpr (even_two_mul _)

end BruckRyser

/-- Bruck–Ryser for projective planes of order one or two modulo four. -/
theorem bruck_ryser {q : ℕ} (hq : 2 ≤ q) (h : Nonempty (ProjectivePlane q))
    (hm : q % 4 = 1 ∨ q % 4 = 2) : ∃ a b : ℕ, q = a^2 + b^2 := by
  obtain ⟨P⟩ := h
  obtain ⟨u,v,he⟩ := BruckRyser.rational_squares hq P hm
  exact BruckRyser.integral_squares (by omega) u v he

/-- A sum of two squares never has residue six modulo nine. -/
private theorem sq_sum_mod_nine (a b : ℕ) : (a^2 + b^2) % 9 ≠ 6 := by
  have h : ∀ i j : Fin 9, (i.val^2 % 9 + j.val^2 % 9) % 9 ≠ 6 := by decide
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b]
  exact h ⟨a % 9, Nat.mod_lt _ (by decide)⟩ ⟨b % 9, Nat.mod_lt _ (by decide)⟩

theorem no_plane_six : ¬ Nonempty (ProjectivePlane 6) := by
  intro h
  obtain ⟨a, b, he⟩ := bruck_ryser (by decide) h (by decide)
  exact sq_sum_mod_nine a b (by rw [← he])

theorem no_plane_mod36 (q : ℕ) (hq : q % 36 = 33) : ¬ Nonempty (ProjectivePlane q) := by
  intro h
  obtain ⟨a, b, he⟩ := bruck_ryser (by omega) h (by omega)
  exact sq_sum_mod_nine a b (by omega)

theorem no_plane_33 : ¬ Nonempty (ProjectivePlane 33) := no_plane_mod36 33 (by decide)

end Daisies
end
end
