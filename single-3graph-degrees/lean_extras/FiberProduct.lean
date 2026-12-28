import Density81

/-! Independent pair choices on a finite set of keys. We only need a three-coordinate
marginal for a single edge. The union bound allows arbitrary dependence across edges. -/

open Finset
noncomputable section
namespace Gate.Fiber

section Product
variable {K C : Type} [Fintype K] [DecidableEq K] [Fintype C]
    (w : K → C → ℝ) (total : ∀ i, ∑ x, w i x = 1)

def weight (v : K → C) := ∏ i, w i (v i)

include total in
theorem weight_sum : ∑ v, weight w v = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => C) w]
  simp [total]

include total in
/-- Three different keys give a product law even if the three distributions coincide. -/
theorem moment {i j k : K} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a b c : C → ℝ) :
    ∑ v, weight w v * a (v i) * b (v j) * c (v k) =
      (∑ x, w i x * a x) * (∑ y, w j y * b y) * (∑ z, w k z * c z) := by
  let d (t : K) (x : C) := w t x * (if t = i then a x else 1) *
    (if t = j then b x else 1) * (if t = k then c x else 1)
  have hd (t : K) : (∑ x, d t x) =
      (if t = i then ∑ x, w i x * a x else 1) *
      (if t = j then ∑ x, w j x * b x else 1) *
      (if t = k then ∑ x, w k x * c x else 1) := by
    by_cases hi : t = i
    · subst t; simp [d, ij, ik]
    by_cases hj : t = j
    · subst t; simp [d, hi, jk]
    by_cases hk : t = k
    · subst t; simp [d, hi, hj]
    simp [d, hi, hj, hk, total]
  have e := Fintype.prod_sum (κ := fun _ => C) d
  simp only [hd, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at e
  simpa only [d, weight, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] using e.symm

include total in
theorem marginal {i j k : K} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (X : C → C → C → ℝ) :
    ∑ v, weight w v * X (v i) (v j) (v k) =
      ∑ x, ∑ y, ∑ z, w i x * w j y * w k z * X x y z := by
  classical
  let δ (x u : C) : ℝ := if u = x then 1 else 0
  have atom (x y z : C) :
      (∑ v, weight w v * δ x (v i) * δ y (v j) * δ z (v k)) =
        w i x * w j y * w k z := by
    rw [moment w total ij ik jk]
    simp [δ, mul_ite]
  simp_rw [← atom, sum_mul]
  conv_rhs =>
    enter [2, x, 2, y]
    rw [sum_comm]
  conv_rhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm (f := fun x v => ∑ y, ∑ z,
    weight w v * δ x (v i) * δ y (v j) * δ z (v k) * X x y z)]
  simp [δ, mul_ite, ite_mul]

end Product

/-- Count an edge only in the order induced by the fixed coloring. -/
def ordered (r : ℕ → ℤ) (e : Triple) : Finset Triple :=
  (perms e).toFinset.filter fun t => r t.1 < r t.2.1 ∧ r t.2.1 < r t.2.2

theorem ordered_card (r : ℕ → ℤ) (e : Triple) : (ordered r e).card ≤ 1 := by
  obtain ⟨a,b,c⟩ := e
  rw [card_le_one]
  rintro ⟨i,j,k⟩ h ⟨x,y,z⟩ g
  simp only [ordered, mem_filter, List.mem_toFinset, perms, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h g
  grind

def edges (H : List Triple) (r : ℕ → ℤ) := H.toFinset.biUnion (ordered r)

theorem edges_card (H : List Triple) (r : ℕ → ℤ) : (edges H r).card ≤ H.length := by
  calc
    _ ≤ ∑ e ∈ H.toFinset, (ordered r e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ H.toFinset, 1 := sum_le_sum fun e _ => ordered_card r e
    _ ≤ H.length := by simpa using H.toFinset_card_le

theorem mem_edges {H : List Triple} {r : ℕ → ℤ} {i j k : ℕ} :
    (i,j,k) ∈ edges H r ↔ Edge H i j k ∧ r i < r j ∧ r j < r k := by
  simp only [edges, mem_biUnion, ordered, mem_filter, List.mem_toFinset, Edge, List.mem_flatMap]
  constructor
  · rintro ⟨e,he,p,h⟩
    exact ⟨⟨e,he,p⟩,h⟩
  · rintro ⟨⟨e,he,p⟩,h⟩
    exact ⟨e,he,p,h⟩

def key (i j : ℕ) := (min i j, max i j)

def keys (s : Finset Triple) : Finset (ℕ × ℕ) :=
  s.biUnion fun ⟨i,j,k⟩ => {key i j, key i k, key j k}

theorem different {i j k : ℕ} {r : ℕ → ℤ} (l : r i < r j) (m : r j < r k) :
    key i j ≠ key i k ∧ key i j ≠ key j k ∧ key i k ≠ key j k := by
  have ij : i ≠ j := ne_of_apply_ne r l.ne
  have ik : i ≠ k := ne_of_apply_ne r (l.trans m).ne
  have jk : j ≠ k := ne_of_apply_ne r m.ne
  simp only [key, ne_eq, Prod.mk.injEq]
  omega

section Counting
variable {K C : Type} [Fintype K] [DecidableEq K] [Fintype C]
    (φ : C → Fin 3) (p : K → Fin 3)

/-- The lifts of the fixed assignment p to the pair keys. -/
def lifts := (univ : Finset (K → C)).filter (fun v => ∀ i, φ (v i) = p i)

def multiplicity {D : Type} [Fintype D] (f : D → Fin 3) (i : Fin 3) :=
  (univ.filter fun x => f x = i).card

theorem lift_card : (lifts φ p).card =
    multiplicity φ 0 ^ multiplicity p 0 *
    multiplicity φ 1 ^ multiplicity p 1 *
    multiplicity φ 2 ^ multiplicity p 2 := by
  have h : (lifts φ p).card = ∏ i, multiplicity φ (p i) := by
    have eq := Fintype.prod_sum (κ := fun _ : K => C)
      (fun i x => if φ x = p i then (1 : ℕ) else 0)
    simp only [prod_boole, mem_univ, forall_const, sum_boole, Nat.cast_id] at eq
    exact eq.symm
  rw [h, ← prod_fiberwise' univ p (multiplicity φ), Fin.prod_univ_three]
  simp only [prod_const, multiplicity]

/-- Each successful lift has the same weight. In particular, even a
repeated palette color contributes one factor for every distinct pair. -/
theorem equal_weights [DecidableEq C] (W : Fin 3 → C → ℝ) (d : Fin 3 → ℝ)
    (form : ∀ i x, W i x = (if φ x = i then 1 else 0) / d i)
    (v : K → C) :
    weight (fun i => W (p i)) v =
      if v ∈ lifts φ p then 1 / (∏ i, d (p i)) else 0 := by
  simp only [weight, form, prod_div_distrib]
  simp only [prod_boole, mem_univ, forall_const,
    lifts, mem_filter, true_and, ite_div, zero_div]

end Counting

/-- Double count failing (lift, edge) pairs. The union may overlap. -/
theorem union_bound {Ω E : Type} [Fintype Ω] [DecidableEq Ω] (s : Finset E)
    (A : Finset Ω) (p : Ω → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hp : ∀ v, p v = if v ∈ A then a else 0) (one : ∑ v, p v = 1)
    (X : E → Ω → ℝ) (hx : ∀ e v, 0 ≤ X e v) (cover : ∀ v, ∃ e ∈ s, X e v = 1)
    {q Δ : ℝ} (hq : 0 ≤ q) (localBound : ∀ e ∈ s, q * (∑ v, p v * X e v) ≤ Δ) :
    q ≤ (s.card : ℝ) * Δ := by
  classical
  let B (e : E) := A.filter (fun v => X e v = 1)
  have sub : A ⊆ s.biUnion B := by
    intro v hv
    obtain ⟨e,he,h⟩ := cover v
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hv,h⟩⟩
  have count : A.card ≤ ∑ e ∈ s, (B e).card :=
    (card_le_card sub).trans card_biUnion_le
  have norm : (A.card : ℝ) * a = 1 := by
    simpa only [hp, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul] using one
  have each (e : E) : ((B e).card : ℝ) * a ≤ ∑ v, p v * X e v := by
    calc
      _ = ∑ _v ∈ B e, a := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ v ∈ B e, p v * X e v := by
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨h,h'⟩ := mem_filter.mp hv
        rw [h',mul_one,hp,ite_eq_left h]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
        mul_nonneg (by rw [hp]; split <;> simp [ha]) (hx e v)
  have h : (1 : ℝ) ≤ ∑ e ∈ s, ∑ v, p v * X e v := by
    rw [← norm]
    apply le_trans _ (sum_le_sum (s := s) fun e _ => each e)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) ha
  calc
    q ≤ q * (∑ e ∈ s, ∑ v, p v * X e v) := le_mul_of_one_le_right hq h
    _ ≤ _ := by
      rw [mul_sum]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul s
        (fun e => q * (∑ v, p v * X e v)) Δ localBound

variable {C : Type}

open Classical in
def miss (T : Rel C) (x y z : C) : ℝ := if T x y z then 0 else 1

theorem miss_nonneg (T : Rel C) (x y z : C) : 0 ≤ miss T x y z := by
  unfold miss
  split <;> norm_num

/-- Extend the sampled colors to a total pair coloring. Values outside the edge
support are irrelevant to every test. -/
def extend (s : Finset Triple) (d : C) (v : ↥(keys s) → C) (i j : ℕ) :=
  if h : (i,j) ∈ keys s then v ⟨(i,j),h⟩ else d

theorem read_pair {s : Finset Triple} (d : C) (v : ↥(keys s) → C)
    {i j : ℕ} (h : key i j ∈ keys s) :
    pair (extend s d v) i j = v ⟨key i j, h⟩ := by
  unfold key at h
  simp [pair, extend, h, key]

variable [Fintype C]

/-- Independently lift a P-coloring using uniform distributions W.
The premise bounds the chance of missing T on each of the three allowed words. -/
theorem lift_union {H : List Triple} {T : Rel C} (g : Good H P) (bad : ¬ Good H T)
    (d : C) (W : Fin 3 → C → ℝ) (φ : C → Fin 3) (D : Fin 3 → ℝ)
    (pos : ∀ i, 0 < D i) (form : ∀ i x, W i x = (if φ x = i then 1 else 0) / D i)
    (total : ∀ i, ∑ x, W i x = 1) {q Δ : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ Δ)
    (loss : ∀ i j k, P i j k →
      q * (∑ x, ∑ y, ∑ z, W i x * W j y * W k z * miss T x y z) ≤ Δ) :
    q ≤ (H.length : ℝ) * Δ := by
  classical
  obtain ⟨r,p,inj,test⟩ := g
  let s := edges H r
  let w (t : ↥(keys s)) := W (p t.val.1 t.val.2)
  have norm (t : ↥(keys s)) : ∑ x, w t x = 1 := total _
  let X (e : Triple) (v : ↥(keys s) → C) :=
    let c := pair (extend s d v)
    miss T (c e.1 e.2.1) (c e.1 e.2.2) (c e.2.1 e.2.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (s.card : ℝ) ≤ H.length by exact_mod_cast edges_card H r) hd)
  let labels (t : ↥(keys s)) := p t.val.1 t.val.2
  refine union_bound s (lifts φ labels) (weight w) (1 / (∏ i, D (labels i)))
    (div_nonneg zero_le_one (prod_nonneg fun i _ => (pos (labels i)).le))
    (equal_weights φ labels W D form) (weight_sum w norm) X
    (fun _ _ => miss_nonneg _ _ _ _) ?_ hq ?_
  swap
  · rintro ⟨i,j,k⟩ h
    obtain ⟨e,l,m⟩ := mem_edges.mp h
    have a : key i j ∈ keys s := mem_biUnion.mpr ⟨(i,j,k),h,by simp⟩
    have b : key i k ∈ keys s := mem_biUnion.mpr ⟨(i,j,k),h,by simp⟩
    have c : key j k ∈ keys s := mem_biUnion.mpr ⟨(i,j,k),h,by simp⟩
    obtain ⟨ab,ac,bc⟩ := different l m
    have law := marginal w norm (i := ⟨_,a⟩) (j := ⟨_,b⟩) (k := ⟨_,c⟩)
      (fun u => ab (congrArg Subtype.val u)) (fun u => ac (congrArg Subtype.val u))
      (fun u => bc (congrArg Subtype.val u)) (miss T)
    simp only [X, read_pair d _ a, read_pair d _ b, read_pair d _ c, law]
    exact loss _ _ _ (test i j k e l m)
  · intro v
    by_contra! none
    apply bad
    refine ⟨r,extend s d v,inj,?_⟩
    intro i j k e l m
    by_contra no
    have he : (i,j,k) ∈ s := mem_edges.mpr ⟨e,l,m⟩
    exact none _ he (by simp [X, miss, no])

end Gate.Fiber
