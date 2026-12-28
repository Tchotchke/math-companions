import Cubic
import Model

/-!
A finite rank dual for two rooted tree obstructions and its exact weighted
maximum. The final application to a hypergraph explicitly assumes the two
colorability conditions. No hypergraph realization theorem is used here.
-/
namespace Jewel.Cubic

noncomputable section
open Finset

variable {C V : Type} {T : Rel C} {F : Rel V}

/-- The natural-number presentation has only the four active colors 0,1,2,3. -/
def P : Rel ℕ := fun a b c =>
  a < 4 ∧ b < 4 ∧ c < 4 ∧ a < b ∧ (a = 1 → b = 2 → c = 0)

def rev (T : Rel C) : Rel C := fun a b c => T c b a

def L0 (_ : Rel C) (_ : C) : Prop := True
def L1 (T : Rel C) (b : C) : Prop := ∃ a c, T a b c
def L2 (T : Rel C) (b : C) : Prop := ∃ a c, T a b c ∧ L1 T a
def L3 (T : Rel C) (b : C) : Prop :=
  ∃ a c, T a b c ∧ (L2 T a ∨ (L1 T a ∧ L1 T c))
def L4 (T : Rel C) (b : C) : Prop := ∃ a c, T a b c ∧ L3 T a

private theorem down2 {b : C} (h : L2 T b) : L1 T b := by
  obtain ⟨a,c,h,_⟩ := h
  exact ⟨a,c,h⟩

private theorem down3 {b : C} (h : L3 T b) : L2 T b := by
  obtain ⟨a,c,h,h'⟩ := h
  exact ⟨a,c,h,h'.elim down2 And.left⟩

open Classical in
def rank (T : Rel C) (b : C) : ℕ :=
  if L3 T b then 3 else if L2 T b then 2 else if L1 T b then 1 else 0

theorem rank_lt_four (T : Rel C) (b : C) : rank T b < 4 := by
  unfold rank
  split_ifs <;> decide

theorem rank_thresholds (T : Rel C) (b : C) :
    (1 ≤ rank T b ↔ L1 T b) ∧ (2 ≤ rank T b ↔ L2 T b) ∧ (3 ≤ rank T b ↔ L3 T b) := by
  by_cases h3 : L3 T b
  · simp [rank, h3, down3 h3, down2 (down3 h3)]
  by_cases h2 : L2 T b
  · simp [rank, h3, h2, down2 h2]
  by_cases h1 : L1 T b <;> simp [rank, h3, h2, h1]

theorem rank_hom (h : ¬ ∃ b, L4 T b) (a b c : C) (e : T a b c) :
    P (rank T a) (rank T b) (rank T c) := by
  obtain ⟨a1,a2,a3⟩ := rank_thresholds T a
  obtain ⟨b1,b2,b3⟩ := rank_thresholds T b
  have h1 : 1 ≤ rank T b := b1.mpr ⟨a,c,e⟩
  have h2 : 1 ≤ rank T a → 2 ≤ rank T b := fun ha => b2.mpr ⟨a,c,e,a1.mp ha⟩
  have h3 : 2 ≤ rank T a → 3 ≤ rank T b := fun ha => b3.mpr ⟨a,c,e,.inl (a2.mp ha)⟩
  have h4 : ¬ 3 ≤ rank T a := fun ha => h ⟨b,a,c,e,a3.mp ha⟩
  have h5 : 1 ≤ rank T a → 1 ≤ rank T c → 3 ≤ rank T b :=
    fun ha hc => b3.mpr ⟨a,c,e,.inr ⟨a1.mp ha,(rank_thresholds T c).1.mp hc⟩⟩
  exact ⟨rank_lt_four _ _, rank_lt_four _ _, rank_lt_four _ _, by omega, by omega⟩

/-- The rank criterion is also necessary, even for arbitrary ambient color sets. -/
theorem rank_duality (T : Rel C) :
    (¬ ∃ b, L4 T b) ↔ ∃ f : C → ℕ, ∀ a b c, T a b c → P (f a) (f b) (f c) := by
  refine ⟨fun h => ⟨rank T, rank_hom h⟩, ?_⟩
  rintro ⟨f,hf⟩
  have h1 (b) (h : L1 T b) : 1 ≤ f b := by
    obtain ⟨a,c,e⟩ := h
    obtain ⟨_,_,_,hlt,_⟩ := hf a b c e
    omega
  have h2 (b) (h : L2 T b) : 2 ≤ f b := by
    obtain ⟨a,c,e,ha⟩ := h
    obtain ⟨_,_,_,hlt,_⟩ := hf a b c e
    have := h1 a ha
    omega
  have h3 (b) (h : L3 T b) : 3 ≤ f b := by
    obtain ⟨a,c,e,h'⟩ := h
    obtain ⟨_,_,_,hlt,hc⟩ := hf a b c e
    rcases h' with ha | ⟨ha,ha'⟩
    · have := h2 a ha
      omega
    · have hA := h1 a ha
      have hC := h1 c ha'
      omega
  rintro ⟨b,a,c,e,ha⟩
  obtain ⟨_,hb,_,hlt,_⟩ := hf a b c e
  have := h3 a ha
  omega

section Weights
variable [Fintype C]

def probability (w : C → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

open Classical in
def weighted (T : Rel C) (w : C → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if T a b c then w a * w b * w c else 0

theorem weighted_rev (T : Rel C) (w : C → ℝ) : weighted (rev T) w = weighted T w := by
  classical
  unfold weighted rev
  rw [sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  split <;> ring

def pull (f : C → ℕ) : Rel C := fun a b c => P (f a) (f b) (f c)

def atom (f : C → ℕ) (w : C → ℝ) (i : ℕ) (a : C) : ℝ :=
  if f a = i then w a else 0

def mass (f : C → ℕ) (w : C → ℝ) (i : ℕ) : ℝ := ∑ a, atom f w i a

private theorem four_cases {n : ℕ} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  omega

private theorem mass_total {f : C → ℕ} (hf : ∀ a, f a < 4) (w : C → ℝ) :
    mass f w 0 + mass f w 1 + mass f w 2 + mass f w 3 = ∑ a, w a := by
  unfold mass
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases four_cases (hf a) with h|h|h|h <;> norm_num [atom,h]

theorem masses_simplex {f : C → ℕ} (hf : ∀ a, f a < 4) {w : C → ℝ} (hw : probability w) :
    simplex (mass f w 0) (mass f w 1) (mass f w 2) (mass f w 3) := by
  have hn (i) : 0 ≤ mass f w i := by
    refine sum_nonneg fun a _ => ?_
    unfold atom
    split
    · exact hw.1 a
    · exact le_rfl
  exact ⟨hn _, hn _, hn _, hn _, (mass_total hf w).trans hw.2⟩

private theorem box (x y z : C → ℝ) :
    (∑ a, ∑ b, ∑ c, x a * y b * z c) = (∑ a, x a)*(∑ b, y b)*(∑ c, z c) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

set_option maxHeartbeats 800000 in
/-- Group the ordered triples into the three disjoint terms of the objective. -/
theorem weighted_pull {f : C → ℕ} (hf : ∀ a, f a < 4) (w : C → ℝ) :
    weighted (pull f) w = objective (mass f w 0) (mass f w 1) (mass f w 2) (mass f w 3) := by
  classical
  have point (a b c : C) :
      (if pull f a b c then w a * w b * w c else 0) =
      atom f w 0 a * (atom f w 1 b + atom f w 2 b + atom f w 3 b) * w c +
      atom f w 1 a * atom f w 2 b * atom f w 0 c +
      (atom f w 1 a + atom f w 2 a) * atom f w 3 b * w c := by
    rcases four_cases (hf a) with ha|ha|ha|ha <;>
      rcases four_cases (hf b) with hb|hb|hb|hb <;>
      rcases four_cases (hf c) with hc|hc|hc|hc <;>
      norm_num [pull, P, atom, ha, hb, hc]
  unfold weighted objective
  rw [mass_total hf]
  simp only [point, sum_add_distrib]
  rw [box (atom f w 0) (fun b => atom f w 1 b + atom f w 2 b + atom f w 3 b) w,
      box (atom f w 1) (atom f w 2) (atom f w 0),
      box (fun a => atom f w 1 a + atom f w 2 a) (atom f w 3) w]
  simp only [sum_add_distrib, mass]

theorem weighted_bound {t : ℝ} (ht : 0 ≤ t) (he : critical t = 0)
    (h : ¬ ∃ b, L4 T b) {w : C → ℝ} (hw : probability w) :
    weighted T w ≤ scalar t := by
  classical
  have hle : weighted T w ≤ weighted (pull (rank T)) w := by
    unfold weighted
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
    by_cases e : T a b c
    · have hp : pull (rank T) a b c := rank_hom h a b c e
      simp [e, hp]
    simp only [e, ↓reduceIte]
    split
    · exact mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (hw.1 _)
    · exact le_rfl
  rw [weighted_pull (rank_lt_four T)] at hle
  have hs := masses_simplex (rank_lt_four T) hw
  apply hle.trans ((simplex_bound hs).trans _)
  obtain ⟨_, hb, hc, hd, _⟩ := hs
  exact scalar_max ht he (by positivity)

end Weights

/-- All weighted densities of finite palettes failing to color F. -/
def weightedSpectrum (F : Rel V) : Set ℝ :=
  {x | ∃ (D : Type) (_ : Fintype D) (T : Rel D) (w : D → ℝ),
      probability w ∧ ¬ Good F T ∧ weighted T w = x}

/-- The two-sided coloring assumption required for the upper bound. -/
def bothTrees (F : Rel V) : Prop :=
  ∀ (D : Type) [Fintype D] (T : Rel D),
    (∃ b, L4 T b) → (∃ b, L4 (rev T) b) → Good F T

theorem spectrum_bound (hF : bothTrees F) {t : ℝ} (ht : 0 ≤ t) (he : critical t = 0)
    {x : ℝ} (hx : x ∈ weightedSpectrum F) : x ≤ scalar t := by
  obtain ⟨D, inst, T, w, hw, hno, rfl⟩ := hx
  by_cases h : ∃ b, L4 T b
  · have hr : ¬ ∃ b, L4 (rev T) b := fun h' => hno (hF D T h h')
    rw [← weighted_rev T w]
    exact weighted_bound ht he hr hw
  exact weighted_bound ht he h hw

def four : Rel (Fin 4) := pull Fin.val

theorem four_avoids : ¬ ∃ b, L4 four b :=
  (rank_duality four).mpr ⟨Fin.val,fun _ _ _ e => e⟩

theorem four_attains {a b c d : ℝ} (h : simplex a b c d) :
    ∃ w : Fin 4 → ℝ, probability w ∧ weighted four w = objective a b c d := by
  let w : Fin 4 → ℝ := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  obtain ⟨ha,hb,hc,hd,hs⟩ := h
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    unfold w
    split_ifs <;> assumption
  · norm_num [Fin.sum_univ_succ, w]
    linarith only [hs]
  · unfold four
    rw [weighted_pull (f := Fin.val) (fun i : Fin 4 => i.isLt)]
    norm_num [mass, atom, Fin.sum_univ_succ, w]

theorem spectrum_mem (hF : ¬ Good F P) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    scalar t ∈ weightedSpectrum F := by
  obtain ⟨a,b,c,d,hs,_,he⟩ := simplex_attains ht hu
  obtain ⟨w,hw,hv⟩ := four_attains hs
  exact ⟨Fin 4, inferInstance, four, w, hw,
    fun g => hF (transfer g Fin.val (fun _ _ _ e => e)), hv.trans he⟩

theorem spectrum_max (hP : ¬ Good F P) (hF : bothTrees F)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : critical t = 0) :
    IsGreatest (weightedSpectrum F) (scalar t) :=
  ⟨spectrum_mem hP ht hu, fun _ hx => spectrum_bound hF ht he hx⟩

/-- Under the stated coloring hypotheses even the supremum is attained,
    and its rational minimal polynomial has degree exactly three. -/
theorem weighted_spectrum_cubic (hP : ¬ Good F P) (hF : bothTrees F) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ critical t = 0 ∧
      IsGreatest (weightedSpectrum F) (scalar t) ∧ sSup (weightedSpectrum F) = scalar t) ∧
    minpoly ℚ (sSup (weightedSpectrum F)) = valuePoly ∧
    (minpoly ℚ (sSup (weightedSpectrum F))).natDegree = 3 := by
  obtain ⟨t,ht,hu,he⟩ := critical_exists
  have hm := spectrum_max hP hF ht.le hu.le he
  refine ⟨⟨t,ht,hu,he,hm,hm.csSup_eq⟩, ?_⟩
  rw [hm.csSup_eq]
  exact ⟨(minpoly.eq_of_irreducible_of_monic valuePoly_irreducible
    (valuePoly_aeval ht.le he) valuePoly_monic).symm, degree_three ht.le he⟩

/- The coloring assumptions can be checked on five finite palettes. -/

/-- The final word extends the left path for false, and the right child for true. -/
def tree (s : Bool) : Rel (Fin 9) := fun x y z =>
  (x = 1 ∧ y = 0 ∧ z = 2) ∨ (x = 3 ∧ y = 1 ∧ z = 4) ∨
  (x = 5 ∧ y = 3 ∧ z = 6) ∨ (x = 7 ∧ y = (if s then 4 else 5) ∧ z = 8)

/-- The two copies have disjoint colors. The second is reversed. -/
def treePair (s t : Bool) : Rel (Fin 9 ⊕ Fin 9) := fun a b c =>
  match a, b, c with
  | .inl i, .inl j, .inl k => tree s i j k
  | .inr i, .inr j, .inr k => tree t k j i
  | _, _, _ => False

theorem tree_criterion (T : Rel C) :
    (∃ b, L4 T b) ↔ ∃ (s : Bool) (f : Fin 9 → C),
      ∀ i j k, tree s i j k → T (f i) (f j) (f k) := by
  constructor
  · rintro ⟨v0,v1,v2,h0,v3,v4,h1,h⟩
    obtain ⟨s,v5,v6,v7,v8,h2,h3⟩ :
        ∃ (s : Bool) (v5 v6 v7 v8 : C), T v5 v3 v6 ∧ T v7 (if s then v4 else v5) v8 := by
      rcases h with ⟨v5,v6,h2,v7,v8,h3⟩ | ⟨⟨v5,v6,h2⟩,v7,v8,h3⟩
      · exact ⟨false,v5,v6,v7,v8,h2,h3⟩
      · exact ⟨true,v5,v6,v7,v8,h2,h3⟩
    let f : Fin 9 → C := fun i => match i.val with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
      | 5 => v5 | 6 => v6 | 7 => v7 | _ => v8
    refine ⟨s,f,?_⟩
    rintro i j k (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact h0
    · exact h1
    · exact h2
    · cases s <;> exact h3
  · rintro ⟨s,f,h⟩
    refine ⟨f 0,f 1,f 2,h 1 0 2 (.inl ⟨rfl,rfl,rfl⟩),
      f 3,f 4,h 3 1 4 (.inr (.inl ⟨rfl,rfl,rfl⟩)),?_⟩
    have h2 := h 5 3 6 (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
    have h3 := h 7 (if s then 4 else 5) 8 (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))
    cases s
    · exact .inl ⟨f 5,f 6,h2,f 7,f 8,h3⟩
    · exact .inr ⟨⟨f 5,f 6,h2⟩,f 7,f 8,h3⟩

theorem bothTrees_iff (F : Rel V) :
    bothTrees F ↔ ∀ s t : Bool, Good F (treePair s t) := by
  constructor
  · intro h s t
    apply h _ (treePair s t)
    · exact (tree_criterion _).mpr ⟨s,Sum.inl,fun _ _ _ e => e⟩
    · exact (tree_criterion _).mpr ⟨t,Sum.inr,fun _ _ _ e => e⟩
  · intro h D _ T hl hr
    obtain ⟨s,f,hf⟩ := (tree_criterion T).mp hl
    obtain ⟨t,g,hg⟩ := (tree_criterion (rev T)).mp hr
    apply transfer (h s t) (Sum.elim f g)
    rintro (i|i) (j|j) (k|k) e
    · exact hf _ _ _ e
    · exact False.elim e
    · exact False.elim e
    · exact False.elim e
    · exact False.elim e
    · exact False.elim e
    · exact False.elim e
    · exact hg k j i e

theorem good_four_iff (F : Rel V) : Good F four ↔ Good F P := by
  refine ⟨fun h => transfer h Fin.val (fun _ _ _ e => e), fun h => ?_⟩
  apply transfer h (fun i => (⟨i % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4))
  intro a b c e
  change P (a % 4) (b % 4) (c % 4)
  rwa [Nat.mod_eq_of_lt e.1, Nat.mod_eq_of_lt e.2.1, Nat.mod_eq_of_lt e.2.2.1]

/-- A four-color failure and four eighteen-color successes suffice. -/
theorem finite_tests_cubic (hn : ¬ Good F four) (hy : ∀ s t, Good F (treePair s t)) :
    (minpoly ℚ (sSup (weightedSpectrum F))).natDegree = 3 :=
  (weighted_spectrum_cubic (hn ∘ (good_four_iff F).mpr) ((bothTrees_iff F).mpr hy)).2.2

/-- All six orders of a word, tagging a pair true when its order is reversed. -/
def sym (T : Rel C) : Rel (C × Bool) := fun x y z =>
  ∃ a b c, T a b c ∧ (
    (x = (a,false) ∧ y = (b,false) ∧ z = (c,false)) ∨
    (x = (b,false) ∧ y = (a,false) ∧ z = (c,true)) ∨
    (x = (a,true) ∧ y = (c,false) ∧ z = (b,false)) ∨
    (x = (c,false) ∧ y = (a,true) ∧ z = (b,true)) ∨
    (x = (b,true) ∧ y = (c,true) ∧ z = (a,false)) ∨
    (x = (c,true) ∧ y = (b,true) ∧ z = (a,true)))

def HomExists {D : Type} (T : Rel C) (U : Rel D) : Prop :=
  ∃ f : C → D, ∀ a b c, T a b c → U (f a) (f b) (f c)

private theorem tree_hom (s : Bool) {a b c d e : C}
    (h0 : T a b c) (h1 : T b a d) (h2 : T e d a) : HomExists (tree s) T := by
  let f : Fin 9 → C := fun i => match i.val with
    | 0 => b | 1 => a | 2 => c | 3 => b | 4 => d
    | 5 => a | 6 => c | 7 => if s then e else b | _ => if s then a else d
  refine ⟨f,?_⟩
  rintro i j k (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
  · exact h0
  · exact h1
  · exact h0
  · cases s
    · exact h1
    · exact h2

/-- These five orders support every pair of the two tree gadgets. -/
theorem pair_into_sym (s t : Bool) {a b c : C} (h : T a b c) :
    HomExists (treePair s t) (sym T) := by
  have h0 : sym T (a,false) (b,false) (c,false) :=
    ⟨a,b,c,h,.inl ⟨rfl,rfl,rfl⟩⟩
  have h1 : sym T (b,false) (a,false) (c,true) :=
    ⟨a,b,c,h,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
  have h2 : sym T (a,true) (c,false) (b,false) :=
    ⟨a,b,c,h,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))⟩
  have h3 : sym T (c,false) (a,true) (b,true) :=
    ⟨a,b,c,h,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))⟩
  have h4 : sym T (b,true) (c,true) (a,false) :=
    ⟨a,b,c,h,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))))⟩
  obtain ⟨f,hf⟩ := tree_hom s h0 h1 h4
  obtain ⟨g,hg⟩ := tree_hom t (T := rev (sym T))
    (a := (c,false)) (b := (b,false)) (c := (a,false))
    (d := (a,true)) (e := (b,true)) h0 h2 h3
  refine ⟨Sum.elim f g,?_⟩
  rintro (i|i) (j|j) (k|k) e
  · exact hf _ _ _ e
  · exact False.elim e
  · exact False.elim e
  · exact False.elim e
  · exact False.elim e
  · exact False.elim e
  · exact False.elim e
  · exact hg k j i e

theorem E1 (s t u v : Bool) : HomExists (treePair s t) (sym (treePair u v)) :=
  pair_into_sym s t (a := Sum.inl 1) (b := Sum.inl 0) (c := Sum.inl 2)
    (show tree u 1 0 2 from .inl ⟨rfl,rfl,rfl⟩)

theorem pair_no_four (s t : Bool) :
    ¬ HomExists (treePair s t) four ∧ ¬ HomExists (treePair s t) (rev four) := by
  constructor
  · rintro ⟨f,hf⟩
    exact four_avoids ((tree_criterion _).mpr ⟨s, fun i => f (.inl i),
      fun i j k h => hf (.inl i) (.inl j) (.inl k) h⟩)
  · rintro ⟨f,hf⟩
    exact four_avoids ((tree_criterion _).mpr ⟨t, fun i => f (.inr i),
      fun i j k h => hf (.inr k) (.inr j) (.inr i) h⟩)

end
end Jewel.Cubic
