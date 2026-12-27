module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# Uniform Turán densities of stars

Definitions and common lemmas from Sections 1–3 of *Uniform Turán densities of stars*.
The coordinates of a palette triple are the colors of the pairs ij, il, jl, in that order.
-/

@[expose] public section

open Finset
noncomputable section

namespace UniformStars

noncomputable def rho (k : ℕ) : ℝ := 1 - 3 / ((k - 1 : ℕ) : ℝ) + 3 / ((k - 1 : ℕ) : ℝ) ^ 2

theorem rho_eq {k : ℕ} (hk : 2 ≤ k) :
    rho k = ((k : ℝ)^2 - 5 * k + 7) / ((k : ℝ) - 1)^2 := by
  have h : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  rw [rho, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hne := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem rho_three : rho 3 = 1 / 4 := by norm_num [rho]
theorem rho_four : rho 4 = 1 / 3 := by norm_num [rho]
theorem rho_five : rho 5 = 7 / 16 := by norm_num [rho]

/-! ## Hypergraphs and uniformity -/

/-- The two adjacent transpositions generate all permutations of the three arguments. -/
structure Hypergraph3 (V : Type*) where
  I : V → V → V → Prop
  decI : ∀ x y z, Decidable (I x y z) := by classical exact fun _ _ _ => inferInstance
  swap12 : ∀ {x y z}, I x y z → I y x z
  swap23 : ∀ {x y z}, I x y z → I x z y
  ne12 : ∀ {x y z}, I x y z → x ≠ y

attribute [instance] Hypergraph3.decI

variable {V : Type*} {n k : ℕ}

theorem Hypergraph3.distinct {H : Hypergraph3 V} {x y z : V} (h : H.I x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨H.ne12 h, H.ne12 (H.swap23 h), H.ne12 (H.swap23 (H.swap12 h))⟩

def IsStarFree (k : ℕ) (H : Hypergraph3 V) : Prop :=
  ¬ ∃ (c : V) (f : Fin k ↪ V), (∀ i, f i ≠ c) ∧ ∀ i j, i ≠ j → H.I c (f i) (f j)

def SatisfiesDotDash (H : Hypergraph3 (Fin n)) (d μ : ℝ) : Prop :=
  ∀ (X : Finset (Fin n)) (W : Finset (Fin n × Fin n)),
    (∑ x ∈ X, ∑ p ∈ W, if H.I x p.1 p.2 then (1 : ℝ) else 0) ≥
      d * X.card * W.card - μ * (n : ℝ)^3

def SatisfiesTherefore (H : Hypergraph3 (Fin n)) (d μ : ℝ) : Prop :=
  ∀ X Y Z : Finset (Fin n),
    (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if H.I x y z then (1 : ℝ) else 0) ≥
      d * X.card * Y.card * Z.card - μ * (n : ℝ)^3

theorem dotDash_imp_therefore {H : Hypergraph3 (Fin n)} {d μ : ℝ}
    (h : SatisfiesDotDash H d μ) : SatisfiesTherefore H d μ := by
  intro X Y Z
  simpa only [sum_product, card_product, Nat.cast_mul, mul_assoc] using h X (Y ×ˢ Z)

/-- Admissible densities for a family of uniformity tests. -/
def admissible (k : ℕ) (test : ∀ {n : ℕ}, Hypergraph3 (Fin n) → ℝ → ℝ → Prop) : Set ℝ :=
  {d ∈ Set.Icc (0 : ℝ) 1 | ∀ μ > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ H : Hypergraph3 (Fin n),
    IsStarFree k H ∧ test H d μ}

def piDotDash (k : ℕ) : ℝ := sSup (admissible k SatisfiesDotDash)
def piTherefore (k : ℕ) : ℝ := sSup (admissible k SatisfiesTherefore)

theorem piDotDash_le_piTherefore (k : ℕ) : piDotDash k ≤ piTherefore k := by
  unfold piDotDash piTherefore
  rcases (admissible k SatisfiesDotDash).eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ hd => hd.1.1
  refine csSup_le_csSup ⟨1, fun _ hd => hd.1.2⟩ h ?_
  rintro d ⟨hd, htest⟩
  refine ⟨hd, fun μ hμ N => ?_⟩
  obtain ⟨n, hn, H, hfree, hH⟩ := htest μ hμ N
  exact ⟨n, hn, H, hfree, dotDash_imp_therefore hH⟩

/-! ## Palettes -/

structure Palette (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  nonempty : Nonempty Ω
  allowed : Ω → Ω → Ω → Prop
  decAllowed : ∀ i j l, Decidable (allowed i j l) := by classical exact fun _ _ _ => inferInstance

attribute [instance] Palette.decAllowed

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Positions in the order encode the vertices, with the center at position c.
Diagonal colors are immaterial. -/
def IsStarGood (k : ℕ) (P : Palette Ω) : Prop :=
  ∃ (c : Fin (k + 1)) (φ : Fin (k + 1) → Fin (k + 1) → Ω),
    (∀ u v, φ u v = φ v u) ∧
    ∀ i j l, i < j → j < l → c ∈ ({i, j, l} : Finset _) →
      P.allowed (φ i j) (φ i l) (φ j l)

def IsStarBad (k : ℕ) (P : Palette Ω) : Prop := ¬ IsStarGood k P

structure WeightedPalette (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  P : Palette Ω
  w : Ω → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1

def IsPosWeight (w : Ω → ℝ) : Prop := ∀ i, 0 < w i

def density (P : Palette Ω) (w : Ω → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, if P.allowed i j l then w i * w j * w l else 0

def uniformDensity (P : Palette Ω) : ℝ :=
  density P (fun _ => (1 : ℝ) / Fintype.card Ω)

def allowedTriples (P : Palette Ω) : Finset (Ω × Ω × Ω) :=
  univ.filter fun t => P.allowed t.1 t.2.1 t.2.2

theorem uniformDensity_eq (P : Palette Ω) :
    uniformDensity P = (allowedTriples P).card / (Fintype.card Ω : ℝ)^3 := by
  have h : ((1 : ℝ) / Fintype.card Ω) * (1 / Fintype.card Ω) * (1 / Fintype.card Ω) =
      1 / (Fintype.card Ω : ℝ)^3 := by ring
  simp only [uniformDensity, density, allowedTriples, ← sum_boole, Fintype.sum_prod_type,
    h]
  simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]

/-! ## Pair projections and the two-layer digraph -/

def Arel (P : Palette Ω) (i j : Ω) : Prop := ∃ l, P.allowed i j l
def Brel (P : Palette Ω) (j l : Ω) : Prop := ∃ i, P.allowed i j l
def Crel (P : Palette Ω) (i l : Ω) : Prop := ∃ j, P.allowed i j l

instance (P : Palette Ω) : DecidableRel (Arel P) := fun i j => by unfold Arel; infer_instance
instance (P : Palette Ω) : DecidableRel (Brel P) := fun i j => by unfold Brel; infer_instance
instance (P : Palette Ω) : DecidableRel (Crel P) := fun i j => by unfold Crel; infer_instance

def TwoLayerAdj (P : Palette Ω) : Ω ⊕ Ω → Ω ⊕ Ω → Prop
  | .inl i, .inl j => Brel P i j
  | .inl i, .inr j => Crel P i j
  | .inr i, .inl j => Crel P j i
  | .inr i, .inr j => Arel P i j

def HasTransitiveClique (m : ℕ) (E : V → V → Prop) : Prop :=
  ∃ f : Fin m ↪ V, ∀ a b : Fin m, a < b → E (f a) (f b)

variable {P : Palette Ω}

/-- Once the center-pair colors have been fixed, each leaf pair can be completed
independently. The three cases correspond to the three possible center positions. -/
private theorem good_of_projections (c : Fin (k + 1)) (g : Fin (k + 1) → Ω)
    (h : ∀ i j, i < j → i ≠ c → j ≠ c →
      (j < c → Brel P (g i) (g j)) ∧ (c < i → Arel P (g i) (g j)) ∧
      (i < c → c < j → Crel P (g i) (g j))) : IsStarGood k P := by
  have fill : ∀ i j, ∃ v, i < j →
      (j < c → P.allowed v (g i) (g j)) ∧ (c < i → P.allowed (g i) (g j) v) ∧
      (i < c → c < j → P.allowed (g i) v (g j)) := by
    intro i j
    by_cases hij : i < j
    · by_cases hj : j < c
      · obtain ⟨v, hv⟩ := (h i j hij (hij.trans hj).ne hj.ne).1 hj
        exact ⟨v, fun _ => ⟨fun _ => hv, by omega, by intro _ h'; omega⟩⟩
      by_cases hi : c < i
      · obtain ⟨v, hv⟩ := (h i j hij hi.ne' (hi.trans hij).ne').2.1 hi
        exact ⟨v, fun _ => ⟨by omega, fun _ => hv, by intro h'; omega⟩⟩
      by_cases hc : i < c ∧ c < j
      · obtain ⟨v, hv⟩ := (h i j hij hc.1.ne hc.2.ne').2.2 hc.1 hc.2
        exact ⟨v, fun _ => ⟨by omega, by omega, fun _ _ => hv⟩⟩
      exact ⟨g i, fun _ => ⟨by omega, by omega, by intro _ _; omega⟩⟩
    exact ⟨g i, fun h' => (hij h').elim⟩
  choose pair hp using fill
  let color := fun i j => if i = c then g j else if j = c then g i else pair i j
  refine ⟨c, fun i j => color (min i j) (max i j), ?_, ?_⟩
  · intro i j
    simp only [min_comm i j, max_comm i j]
  intro i j l hij hjl hc
  have hil := hij.trans hjl
  simp only [min_eq_left hij.le, max_eq_right hij.le, min_eq_left hjl.le, max_eq_right hjl.le,
    min_eq_left hil.le, max_eq_right hil.le]
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · simpa [color, hij.ne', hil.ne'] using (hp j l hjl).2.1 hij
  · simpa [color, hij.ne, hjl.ne'] using (hp i l hil).2.2 hij hjl
  · simpa [color, hil.ne, hjl.ne] using (hp i j hij).1 hjl

/-- Sort the list by layer and then by its original index, inserting the center
between layers. No injectivity is needed here, so a constant list handles loops. -/
theorem starGood_of_twoLayer (f : Fin k → Ω ⊕ Ω)
    (hf : ∀ a b, a < b → TwoLayerAdj P (f a) (f b)) : IsStarGood k P := by
  let key : Fin (k + 1) → ℕ := Fin.cases k fun a =>
    Sum.elim (fun _ => a.val) (fun _ => k + 1 + a.val) (f a)
  let σ := Tuple.sort key
  let c := σ.symm 0
  let col : Fin (k + 1) → Ω := Fin.cases (Classical.choice P.nonempty) fun a =>
    Sum.elim id id (f a)
  have mono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  have hc : σ c = 0 := σ.apply_symm_apply _
  have leaf (i) (hi : i ≠ c) : ∃ a : Fin k, a.succ = σ i :=
    Fin.exists_succ_eq_of_ne_zero (fun he => hi (σ.injective (he.trans hc.symm)))
  apply good_of_projections c (col ∘ σ)
  intro i j hij hi hj
  obtain ⟨a, ha⟩ := leaf i hi
  obtain ⟨b, hb⟩ := leaf j hj
  have hab : a ≠ b := fun he => hij.ne (σ.injective (by rw [← ha, ← hb, he]))
  have horder := mono hij.le
  have hleft : j < c → (key ∘ σ) j ≤ (key ∘ σ) c := fun hjc => mono hjc.le
  have hright : c < i → (key ∘ σ) c ≤ (key ∘ σ) i := fun hci => mono hci.le
  have hmid : i < c → c < j → (key ∘ σ) i ≤ (key ∘ σ) c ∧ (key ∘ σ) c ≤ (key ∘ σ) j :=
    fun hic hcj => ⟨mono hic.le, mono hcj.le⟩
  cases ea : f a <;> cases eb : f b <;>
    simp only [Function.comp_apply, ← ha, ← hb, hc, key, col, Fin.cases_zero,
      Fin.cases_succ, ea, eb, Sum.elim_inl, Sum.elim_inr, id_eq] at horder hleft hright hmid ⊢
  · refine ⟨fun _ => ?_, by intro h'; specialize hright h'; omega,
      by intro h₁ h₂; specialize hmid h₁ h₂; omega⟩
    simpa only [ea, eb, TwoLayerAdj] using hf a b (by omega)
  · refine ⟨by intro h'; specialize hleft h'; omega, by intro h'; specialize hright h'; omega,
      fun _ _ => ?_⟩
    rcases lt_or_gt_of_ne hab with h | h
    · simpa only [ea, eb, TwoLayerAdj] using hf a b h
    · simpa only [ea, eb, TwoLayerAdj] using hf b a h
  · omega
  · refine ⟨by intro h'; specialize hleft h'; omega, fun _ => ?_,
      by intro h₁ h₂; specialize hmid h₁ h₂; omega⟩
    simpa only [ea, eb, TwoLayerAdj] using hf a b (by omega)

theorem twoLayer_loopless (h : IsStarBad k P) (_hk : 2 ≤ k) :
    ∀ v, ¬ TwoLayerAdj P v v :=
  fun v hv => h (starGood_of_twoLayer (fun _ => v) fun _ _ _ => hv)

theorem twoLayer_no_Tk (h : IsStarBad k P) (_hk : 2 ≤ k) :
    ¬ HasTransitiveClique k (TwoLayerAdj P) :=
  fun ⟨f, hf⟩ => h (starGood_of_twoLayer f hf)

theorem Arel_no_Tk (h : IsStarBad k P) (hk : 2 ≤ k) : ¬ HasTransitiveClique k (Arel P) :=
  fun ⟨f, hf⟩ => twoLayer_no_Tk h hk ⟨f.trans .inr, hf⟩

theorem Brel_no_Tk (h : IsStarBad k P) (hk : 2 ≤ k) : ¬ HasTransitiveClique k (Brel P) :=
  fun ⟨f, hf⟩ => twoLayer_no_Tk h hk ⟨f.trans .inl, hf⟩

variable {w : Ω → ℝ}

theorem density_le_proj (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) :
    density P w ≤ ∑ i, ∑ j, ∑ l,
      if Arel P i j ∧ Brel P j l ∧ Crel P i l then w i * w j * w l else 0 := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  by_cases h : P.allowed i j l
  · rw [ite_eq_left h, ite_eq_left (show Arel P i j ∧ Brel P j l ∧ Crel P i l from
      ⟨⟨l, h⟩, ⟨i, h⟩, ⟨j, h⟩⟩)]
  · rw [ite_eq_right h]
    split
    · exact mul_nonneg (mul_nonneg (hw i) (hw j)) (hw l)
    · exact le_rfl

def reversePalette (P : Palette Ω) : Palette Ω where
  nonempty := P.nonempty
  allowed i j l := P.allowed l j i
  decAllowed i j l := P.decAllowed l j i

@[simp] theorem reverse_Arel (P : Palette Ω) (i j : Ω) :
    Arel (reversePalette P) i j ↔ Brel P j i := Iff.rfl

@[simp] theorem reverse_Brel (P : Palette Ω) (i j : Ω) :
    Brel (reversePalette P) i j ↔ Arel P j i := Iff.rfl

@[simp] theorem reverse_Crel (P : Palette Ω) (i j : Ω) :
    Crel (reversePalette P) i j ↔ Crel P j i := Iff.rfl

theorem reverse_isStarBad (h : IsStarBad k P) : IsStarBad k (reversePalette P) := by
  rintro ⟨c, φ, hsymm, hφ⟩
  apply h
  refine ⟨c.rev, fun i j => φ j.rev i.rev, fun i j => hsymm _ _, ?_⟩
  intro i j l hij hjl hc
  apply hφ l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
  simp only [mem_insert, mem_singleton] at hc ⊢
  rcases hc with he | he | he <;> rw [← he, Fin.rev_rev] <;> simp

omit [DecidableEq Ω] in
/-- Exchange the outer two indices of a triple sum. -/
private theorem sum_reverse (f : Ω → Ω → Ω → ℝ) :
    ∑ i, ∑ j, ∑ l, f i j l = ∑ l, ∑ j, ∑ i, f i j l := by
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun l j => ∑ i, f i j l)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem reverse_density (P : Palette Ω) (w : Ω → ℝ) :
    density (reversePalette P) w = density P w := by
  unfold density
  rw [sum_reverse]
  simp only [reversePalette, mul_comm, mul_left_comm]

/-! ## Links and missing degrees -/

def L1 (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ :=
  ∑ j, ∑ l, if P.allowed i j l then w j * w l else 0

def L2 (P : Palette Ω) (w : Ω → ℝ) (j : Ω) : ℝ :=
  ∑ i, ∑ l, if P.allowed i j l then w i * w l else 0

def L3 (P : Palette Ω) (w : Ω → ℝ) (l : Ω) : ℝ :=
  ∑ i, ∑ j, if P.allowed i j l then w i * w j else 0

def Aout (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := ∑ j, if Arel P i j then w j else 0
def Ain (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := ∑ j, if Arel P j i then w j else 0
def Bout (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := ∑ j, if Brel P i j then w j else 0
def Bin (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := ∑ j, if Brel P j i then w j else 0

def uDeg (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := 1 - Aout P w i
def vDeg (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := 1 - Ain P w i
def pDeg (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := 1 - Bout P w i
def zDeg (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := 1 - Bin P w i
def xDeg (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := min (uDeg P w i) (vDeg P w i)
def yDeg (P : Palette Ω) (w : Ω → ℝ) (i : Ω) : ℝ := min (pDeg P w i) (zDeg P w i)

private theorem expand_L1 (P : Palette Ω) (w d : Ω → ℝ) :
    ∑ i, d i * L1 P w i =
      ∑ i, ∑ j, ∑ l, if P.allowed i j l then d i * w j * w l else 0 := by
  simp only [L1, mul_sum, mul_ite, mul_zero, mul_assoc]

private theorem expand_L2 (P : Palette Ω) (w d : Ω → ℝ) :
    ∑ j, d j * L2 P w j =
      ∑ i, ∑ j, ∑ l, if P.allowed i j l then w i * d j * w l else 0 := by
  simp only [L2, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [mul_left_comm, mul_comm]

private theorem expand_L3 (P : Palette Ω) (w d : Ω → ℝ) :
    ∑ l, d l * L3 P w l =
      ∑ i, ∑ j, ∑ l, if P.allowed i j l then w i * w j * d l else 0 := by
  simp only [L3, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_left_comm, mul_comm]

theorem sum_w_L1 (P : Palette Ω) (w : Ω → ℝ) : ∑ i, w i * L1 P w i = density P w :=
  expand_L1 P w w

theorem sum_w_L2 (P : Palette Ω) (w : Ω → ℝ) : ∑ i, w i * L2 P w i = density P w :=
  expand_L2 P w w

theorem sum_w_L3 (P : Palette Ω) (w : Ω → ℝ) : ∑ i, w i * L3 P w i = density P w :=
  expand_L3 P w w

omit [DecidableEq Ω] in
/-- Bounding a link by the product of the masses of sets containing its projections. -/
private theorem link_le_product (hw : ∀ i, 0 ≤ w i)
    (R : Ω → Ω → Prop) [DecidableRel R] (U W : Ω → Prop) [DecidablePred U] [DecidablePred W]
    (h : ∀ a b, R a b → U a ∧ W b) :
    (∑ a, ∑ b, if R a b then w a * w b else 0) ≤
      (∑ a, if U a then w a else 0) * ∑ b, if W b then w b else 0 := by
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hab : R a b
  · rw [ite_eq_left hab, ite_eq_left (h a b hab).1, ite_eq_left (h a b hab).2]
  rw [ite_eq_right hab]
  exact mul_nonneg (ite_nonneg (hw a) le_rfl) (ite_nonneg (hw b) le_rfl)

theorem L2_le (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) (i : Ω) :
    L2 P w i ≤ (1 - vDeg P w i) * (1 - pDeg P w i) := by
  rw [vDeg, pDeg, sub_sub_cancel, sub_sub_cancel]
  exact link_le_product hw (fun j l => P.allowed j i l) (fun j => Arel P j i) (Brel P i)
    fun j l h => ⟨⟨l, h⟩, ⟨j, h⟩⟩

theorem L1_le_one_sub_u (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (i : Ω) :
    L1 P w i ≤ 1 - uDeg P w i := by
  simpa [uDeg, Aout, L1, hs] using
    link_le_product hw (P.allowed i) (Arel P i) (fun _ => True) fun _ l h => ⟨⟨l, h⟩, trivial⟩

theorem L3_le_one_sub_z (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (i : Ω) :
    L3 P w i ≤ 1 - zDeg P w i := by
  simpa [zDeg, Bin, L3, hs] using
    link_le_product hw (fun j l => P.allowed j l i) (fun _ => True) (fun l => Brel P l i)
      fun j _ h => ⟨trivial, ⟨j, h⟩⟩

omit [DecidableEq Ω] in
private theorem missing_pos (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {i : Ω} (hi : 0 < w i)
    (U : Ω → Prop) [DecidablePred U] (hu : ¬ U i) :
    0 < 1 - ∑ j, if U j then w j else 0 := by
  rw [sub_pos, ← hs]
  exact sum_lt_sum (fun j _ => by split; exact le_rfl; exact hw j)
    ⟨i, mem_univ _, by simpa [hu] using hi⟩

theorem xDeg_pos (h : ∀ v, ¬ TwoLayerAdj P v v) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {i : Ω} (hi : 0 < w i) : 0 < xDeg P w i :=
  lt_min (missing_pos hw hs hi (Arel P i) (h (.inr i)))
    (missing_pos hw hs hi (fun j => Arel P j i) (h (.inr i)))

theorem yDeg_pos (h : ∀ v, ¬ TwoLayerAdj P v v) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {i : Ω} (hi : 0 < w i) : 0 < yDeg P w i :=
  lt_min (missing_pos hw hs hi (Brel P i) (h (.inl i)))
    (missing_pos hw hs hi (fun j => Brel P j i) (h (.inl i)))

/-! ## Optimization on the probability simplex -/

open Filter Topology Convexity

/-- The closed simplex in ordinary function coordinates. -/
def probabilitySimplex (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_probabilitySimplex (Ω : Type*) [Fintype Ω] :
    IsCompact (probabilitySimplex Ω) := by
  have h := isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ Ω).continuous
  rw [StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext w
  simp [probabilitySimplex]

theorem continuous_density (P : Palette Ω) : Continuous (density P) := by
  unfold density
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun l _ => ?_
  by_cases h : P.allowed i j l
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    exact continuous_const

/-- Each occurrence in an allowed triple contributes a separate product-rule term. -/
theorem hasDerivAt_density (P : Palette Ω) (w d : Ω → ℝ) :
    HasDerivAt (fun t : ℝ => density P (fun i => w i + t * d i))
      (∑ i, d i * (L1 P w i + L2 P w i + L3 P w i)) 0 := by
  have hd (i : Ω) : HasDerivAt (fun t : ℝ => w i + t * d i) (d i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (w i))
  simp only [mul_add, sum_add_distrib, expand_L1, expand_L2, expand_L3]
  simp only [density, ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun l _ => ?_
  by_cases h : P.allowed i j l
  · simpa only [ite_eq_left h, zero_mul, add_zero, add_mul] using
      ((hd i).fun_mul (hd j)).fun_mul (hd l)
  · simp only [ite_eq_right h, add_zero]
    exact hasDerivAt_const _ _

/-- On an open face, both signs of a small transfer between two colors are feasible. -/
theorem link_eq_of_isMaxOn (hpos : IsPosWeight w) (hs : ∑ i, w i = 1)
    (hmax : IsMaxOn (density P) (probabilitySimplex Ω) w) (a : Ω) :
    L1 P w a + L2 P w a + L3 P w a = 3 * density P w := by
  let L := fun i => L1 P w i + L2 P w i + L3 P w i
  have he (b : Ω) : L a = L b := by
    let d := fun i => (if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)
    have hd : ∑ i, d i = 0 := by simp [d, sum_sub_distrib]
    let path := fun (t : ℝ) i => w i + t * d i
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < path t i := by
      refine eventually_all.mpr fun i => ?_
      have hc : ContinuousAt (fun t => path t i) 0 := by unfold path; fun_prop
      exact continuousAt_const.eventually_lt hc (by simpa [path] using hpos i)
    have hlocal : IsLocalMax (fun t => density P (path t)) 0 := by
      filter_upwards [hnear] with t ht
      have ht' : path t ∈ probabilitySimplex Ω := by
        refine ⟨fun i => (ht i).le, ?_⟩
        simp only [path, sum_add_distrib, ← mul_sum, hs, hd, mul_zero, add_zero]
      simpa [path] using isMaxOn_iff.mp hmax _ ht'
    have hzero : ∑ i, d i * L i = 0 := hlocal.hasDerivAt_eq_zero (hasDerivAt_density P w d)
    simpa [d, sub_mul, sum_sub_distrib, ite_mul, sub_eq_zero] using hzero
  calc
    L a = ∑ i, w i * L a := by rw [← sum_mul, hs, one_mul]
    _ = ∑ i, w i * L i := sum_congr rfl fun i _ => congrArg (w i * ·) (he i)
    _ = 3 * density P w := by
      simp only [L, mul_add, sum_add_distrib, sum_w_L1, sum_w_L2, sum_w_L3]
      ring

/-- Restriction is on triples, so a projection witness must also lie in the new color set. -/
def Palette.restrict (P : Palette Ω) (S : Finset Ω) (hS : S.Nonempty) : Palette S where
  nonempty := hS.to_subtype
  allowed i j l := P.allowed i j l
  decAllowed i j l := P.decAllowed i j l

theorem IsStarBad.restrict (h : IsStarBad k P) (S : Finset Ω) (hS : S.Nonempty) :
    IsStarBad k (P.restrict S hS) := by
  rintro ⟨c, φ, hsymm, hφ⟩
  exact h ⟨c, fun i j => (φ i j).val, fun i j => congrArg Subtype.val (hsymm i j), hφ⟩

omit [DecidableEq Ω] in
private theorem sum_on_support (S : Finset Ω) (f : Ω → ℝ) (hz : ∀ i ∉ S, f i = 0) :
    ∑ i : S, f ↑i = ∑ i, f i := by
  rw [univ_eq_attach, sum_attach]
  exact sum_subset (subset_univ S) fun i _ => hz i

theorem density_restrict (P : Palette Ω) (S : Finset Ω) (hS : S.Nonempty)
    (hz : ∀ i ∉ S, w i = 0) :
    density (P.restrict S hS) (fun i => w i) = density P w := by
  unfold density
  conv_rhs => rw [← sum_on_support S _ (fun i hi => by simp [hz i hi])]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← sum_on_support S _ (fun j hj => by simp [hz j hj])]
  refine sum_congr rfl fun j _ => ?_
  exact sum_on_support S (fun l => if P.allowed i j l then w i * w j * w l else 0)
    (fun l hl => by simp [hz l hl])

/-- Extending a competitor by zero identifies the restricted simplex with a face. -/
theorem isMaxOn_restrict (S : Finset Ω) (hS : S.Nonempty) (hz : ∀ i ∉ S, w i = 0)
    (hmax : IsMaxOn (density P) (probabilitySimplex Ω) w) :
    IsMaxOn (density (P.restrict S hS)) (probabilitySimplex S) (fun i => w i) := by
  refine isMaxOn_iff.mpr ?_
  intro v hv
  let u := fun i => if hi : i ∈ S then v ⟨i, hi⟩ else 0
  have hu : ∀ i ∉ S, u i = 0 := fun i hi => by simp [u, hi]
  have huv : (fun i : S => u i) = v := by ext i; simp [u]
  have hus : u ∈ probabilitySimplex Ω := by
    constructor
    · intro i
      unfold u
      split
      · exact hv.1 _
      · exact le_rfl
    · rw [← sum_on_support S u hu]
      simpa [u] using hv.2
  rw [density_restrict P S hS hz, ← huv, density_restrict P S hS hu]
  exact isMaxOn_iff.mp hmax u hus

/-- Maximize on the closed simplex, then keep exactly the positive coordinates.
The palette returned on the support is the induced palette of the original one. -/
theorem exists_pos_support_maximizer (_hk : 2 ≤ k) (hbad : IsStarBad k P)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ (S : Finset Ω) (hS : S.Nonempty) (w' : S → ℝ),
      let P' := P.restrict S hS
      IsPosWeight w' ∧ (∑ i, w' i = 1) ∧ IsStarBad k P' ∧ density P w ≤ density P' w' ∧
        ∀ i, L1 P' w' i + L2 P' w' i + L3 P' w' i = 3 * density P' w' := by
  have hmem : w ∈ probabilitySimplex Ω := ⟨hw, hs⟩
  obtain ⟨v, hv, hmax⟩ := (isCompact_probabilitySimplex Ω).exists_isMaxOn
    ⟨w, hmem⟩ (continuous_density P).continuousOn
  let S := univ.filter fun i => 0 < v i
  have hz (i) (hi : i ∉ S) : v i = 0 :=
    le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hv.1 i)
  have hS : S.Nonempty := by
    by_contra he
    have hall (i) : v i = 0 := hz i (fun hi => he ⟨i, hi⟩)
    have hsum := hv.2
    simp [hall] at hsum
  have hpos : IsPosWeight (fun i : S => v i) := fun i => (mem_filter.mp i.property).2
  have hsum : ∑ i : S, v i = 1 := (sum_on_support S v hz).trans hv.2
  refine ⟨S, hS, fun i => v i, hpos, hsum, hbad.restrict S hS, ?_, ?_⟩
  · rw [density_restrict P S hS hz]
    exact isMaxOn_iff.mp hmax _ hmem
  · exact link_eq_of_isMaxOn hpos hsum (isMaxOn_restrict S hS hz hmax)

/-! ## Weighted Turán inequality -/

section Turan

variable [Fintype V] {r : ℕ} {E : V → V → Prop} [DecidableRel E]

private def neighborMass (E : V → V → Prop) [DecidableRel E] (w : V → ℝ) (a : V) : ℝ :=
  ∑ b, if E a b then w b else 0

private def edgeMass (E : V → V → Prop) [DecidableRel E] (w : V → ℝ) : ℝ :=
  ∑ a, w a * neighborMass E w a

private theorem mass_symm (hsym : ∀ ⦃a b⦄, E a b → E b a) (v w : V → ℝ) :
    ∑ i, v i * neighborMass E w i = ∑ i, w i * neighborMass E v i := by
  simp only [neighborMass, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : E j i ↔ E i j := ⟨fun he => hsym he, fun he => hsym he⟩
  simp only [h, mul_comm]

/-- Move all weight at a to its nonneighbor b. The degrees of a and b stay fixed,
so the change in the ordered edge sum is twice the change in either coordinate. -/
private theorem merge_nonadjacent (hsym : ∀ ⦃a b⦄, E a b → E b a)
    (hirr : ∀ a, ¬ E a a) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S : Finset V} (hz : ∀ i ∉ S, w i = 0) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (hab : ¬ E a b) (hle : neighborMass E w a ≤ neighborMass E w b) :
    ∃ (T : Finset V) (v : V → ℝ), T ⊂ S ∧ (∀ i, 0 ≤ v i) ∧ (∀ i ∉ T, v i = 0) ∧
      ∑ i, v i = ∑ i, w i ∧ edgeMass E w ≤ edgeMass E v := by
  classical
  let v := fun i => w i + (if i = b then w a else 0) - (if i = a then w a else 0)
  have va : v a = 0 := by simp [v, hne]
  have hd (x : V) (hxa : ¬ E x a) (hxb : ¬ E x b) :
      neighborMass E v x = neighborMass E w x := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : E x i
    · have hia : i ≠ a := by rintro rfl; contradiction
      have hib : i ≠ b := by rintro rfl; contradiction
      simp [v, hia, hib]
    · simp [h]
  have hda := hd a (hirr a) hab
  have hdb := hd b (fun h => hab (hsym h)) (hirr b)
  have move (g : V → ℝ) : ∑ i, v i * g i =
      (∑ i, w i * g i) + w a * g b - w a * g a := by
    simp [v, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib]
  refine ⟨S.erase a, v, erase_ssubset ha, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases he : i = a
    · rw [he, va]
    simp only [v, ite_eq_right he, sub_zero]
    exact add_nonneg (hw i) (ite_nonneg (hw a) le_rfl)
  · intro i hi
    by_cases he : i = a
    · rwa [he]
    have hiS : i ∉ S := fun h => hi (mem_erase.mpr ⟨he, h⟩)
    have hib : i ≠ b := fun h => hiS (h ▸ hb)
    simp [v, hz i hiS, he, hib]
  · simp [v, sum_add_distrib, sum_sub_distrib]
  · unfold edgeMass
    rw [move, hda, hdb, mass_symm hsym w v, move]
    linarith only [mul_le_mul_of_nonneg_left hle (hw a)]

private theorem mass_le_of_small_support (hr : 1 ≤ r) (hirr : ∀ a, ¬ E a a)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Finset V} (hz : ∀ i ∉ S, w i = 0)
    (hS : S.card ≤ r) :
    edgeMass E w ≤ (1 - 1 / (r : ℝ)) * (∑ i, w i)^2 := by
  classical
  have hdeg (i : V) : neighborMass E w i ≤ (∑ j, w j) - w i := by
    calc
      _ ≤ ∑ j, (w j - if j = i then w i else 0) := by
        refine sum_le_sum fun j _ => ?_
        by_cases h : j = i
        · simp [h, hirr i]
        simp only [ite_eq_right h, sub_zero]
        split
        · exact le_rfl
        · exact hw j
      _ = _ := by simp [sum_sub_distrib]
  have cs : (∑ i, w i)^2 ≤ (r : ℝ) * ∑ i, w i ^ 2 := by
    have h₁ : ∑ i ∈ S, w i = ∑ i, w i :=
      sum_subset (subset_univ S) fun i _ => hz i
    have h₂ : ∑ i ∈ S, w i ^ 2 = ∑ i, w i ^ 2 :=
      sum_subset (subset_univ S) fun i _ hi => by simp [hz i hi]
    have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, h₁, h₂] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hS)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hsq : (∑ i, w i)^2 / r ≤ ∑ i, w i ^ 2 :=
    (div_le_iff₀ hr').mpr (by rw [mul_comm]; exact cs)
  calc
    edgeMass E w ≤ ∑ i, w i * ((∑ j, w j) - w i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdeg i) (hw i)
    _ = (∑ i, w i)^2 - ∑ i, w i ^ 2 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq]
    _ ≤ (∑ i, w i)^2 - (∑ i, w i)^2 / r := sub_le_sub_left hsq _
    _ = _ := by ring

/-- Motzkin–Straus symmetrization by strong induction on a finite set supporting w.
The sum counts both orientations of every edge and requires no normalization. -/
theorem weighted_turan (hr : 1 ≤ r) (hsym : ∀ ⦃a b⦄, E a b → E b a)
    (hirr : ∀ a, ¬ E a a)
    (hfree : ¬ ∃ f : Fin (r + 1) ↪ V, ∀ a b, a ≠ b → E (f a) (f b))
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, if E i j then w i * w j else 0) ≤ (1 - 1 / (r : ℝ)) * (∑ i, w i)^2 := by
  suffices bound : ∀ S : Finset V, ∀ v : V → ℝ, (∀ i, 0 ≤ v i) → (∀ i ∉ S, v i = 0) →
      edgeMass E v ≤ (1 - 1 / (r : ℝ)) * (∑ i, v i)^2 by
    simpa only [edgeMass, neighborMass, mul_sum, mul_ite, mul_zero] using
      bound univ w hw (fun i hi => (hi (mem_univ i)).elim)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v hv hz
    by_cases hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b
    · apply mass_le_of_small_support hr hirr hv hz
      by_contra! hcard
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (r + 1)) ≤ Fintype.card S by simpa using hcard)
      apply hfree
      refine ⟨f.trans (Function.Embedding.subtype _), fun a b hab =>
        hcl (f a) (f a).property (f b) (f b).property ?_⟩
      exact fun he => hab (f.injective (Subtype.ext he))
    push Not at hcl
    obtain ⟨a, ha, b, hb, hne, hab⟩ := hcl
    obtain ⟨T, u, hT, hu, huT, hsum, hmass⟩ :=
      (le_total (neighborMass E v a) (neighborMass E v b)).elim
        (merge_nonadjacent hsym hirr hv hz ha hb hne hab)
        (merge_nonadjacent hsym hirr hv hz hb ha hne.symm (fun h => hab (hsym h)))
    exact hmass.trans (by rw [← hsum]; exact ih T hT u hu huT)

end Turan

end UniformStars

