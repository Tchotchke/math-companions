module

public import UniformStars.Defs
public import UniformStars.ThreeLeaves
public import UniformStars.FourLeaves
public import UniformStars.FivePlus

/-!
# Equality for positive weights

Section 5. A singleton against a full transversal in Hall's lemma already
forces a whole missing class in each row. Inclusion–exclusion works even
before the missing classes have been identified with the second labels.
-/

@[expose] public section
open Finset
noncomputable section
namespace UniformStars

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Palette Ω} {w : Ω → ℝ} {k r : ℕ}

def SuppArc (α β : Ω → Fin r) (a b : Fin r) : Prop :=
  ∃ i, α i = a ∧ β i = b

def IsExtremalLabeling (k : ℕ) (P : Palette Ω) (w : Ω → ℝ)
    (α β : Ω → Fin (k - 1)) : Prop :=
  (∀ a, (∑ i, if α i = a then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ)) ∧
  (∀ b, (∑ i, if β i = b then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ)) ∧
  (∀ a, ¬ SuppArc α β a a) ∧
  ¬ HasTransitiveClique 3 (SuppArc α β) ∧
  ∀ i j l, P.allowed i j l ↔ α i ≠ α j ∧ β j ≠ β l ∧ β i ≠ α l

/-! ## Support and inclusion–exclusion -/

omit [Fintype Ω] [DecidableEq Ω] in
private theorem support_iff (α β : Ω → Fin r) :
    ((∀ a, ¬ SuppArc α β a a) ∧ ¬ HasTransitiveClique 3 (SuppArc α β)) ↔
    ∀ i j l, ¬ (α i = α j ∧ β j = β l ∧ β i = α l) := by
  constructor
  · rintro ⟨hl, ht⟩ i j l ⟨h₁, h₂, h₃⟩
    let f : Fin 3 → Fin r := ![α i, β i, β j]
    have h01 : SuppArc α β (f 0) (f 1) := ⟨i, rfl, rfl⟩
    have h02 : SuppArc α β (f 0) (f 2) := ⟨j, h₁.symm, rfl⟩
    have h12 : SuppArc α β (f 1) (f 2) := ⟨l, h₃.symm, h₂.symm⟩
    have hf : ∀ a b, a < b → SuppArc α β (f a) (f b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact h01 | exact h02 | exact h12 | contradiction
    apply ht
    refine ⟨⟨f, ?_⟩, hf⟩
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact (hl _ (he ▸ hf a b h : SuppArc α β (f b) (f b))).elim
    · exact h
    · exact (hl _ (he ▸ hf b a h : SuppArc α β (f b) (f b))).elim
  intro hn
  constructor
  · rintro a ⟨i, ha, hb⟩
    exact hn i i i ⟨rfl, rfl, hb.trans ha.symm⟩
  · rintro ⟨f, hf⟩
    obtain ⟨i, hi, hi'⟩ := hf 0 1 (by decide)
    obtain ⟨j, hj, hj'⟩ := hf 0 2 (by decide)
    obtain ⟨l, hl, hl'⟩ := hf 1 2 (by decide)
    exact hn i j l ⟨hi.trans hj.symm, hj'.trans hl'.symm, hi'.trans hl.symm⟩

private def massTest (w : Ω → ℝ) (α β f : Ω → Fin r) (i j l : Ω) : ℝ :=
  (if α i ≠ α j ∧ β j ≠ β l ∧ f i ≠ α l then w i * w j * w l else 0) +
  (if α i = α j ∧ β j = β l ∧ f i = α l then w i * w j * w l else 0)

omit [DecidableEq Ω] in
private theorem complement_mass {γ : Ω → Fin r} {q : ℝ} (hs : ∑ i, w i = 1)
    (hm : ∀ a, (∑ i, if γ i = a then w i else 0) = q) (a : Fin r) :
    (∑ i, if γ i ≠ a then w i else 0) = 1 - q := by
  rw [eq_sub_iff_add_eq, ← hm a, ← sum_add_distrib, ← hs]
  exact sum_congr rfl fun i _ => by by_cases h : γ i = a <;> simp [h]

omit [DecidableEq Ω] in
/-- Count success and simultaneous failure together. The third comparison
can use any function of the first color, since the other two marginals
already give all three pairwise intersections mass q². -/
private theorem massTest_sum {α β : Ω → Fin (k - 1)} (f : Ω → Fin (k - 1))
    (hs : ∑ i, w i = 1)
    (ha : ∀ a, (∑ i, if α i = a then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ))
    (hb : ∀ b, (∑ i, if β i = b then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ)) :
    ∑ i, ∑ j, ∑ l, massTest w α β f i j l = rho k := by
  let q := 1 / ((k - 1 : ℕ) : ℝ)
  have split_mass (i j l) : massTest w α β f i j l =
      (if α i ≠ α j then w i else 0) * w j * (if β l ≠ β j then w l else 0) -
      w i * (w j - (if α j = α i then w j else 0) - (if β j = β l then w j else 0)) *
        (if α l = f i then w l else 0) := by
    by_cases a : α i = α j <;> by_cases b : β j = β l <;> by_cases c : f i = α l <;>
      simp [massTest, a, b, c, Ne.symm]
  have left : (∑ i, ∑ j, ∑ l,
      (if α i ≠ α j then w i else 0) * w j * (if β l ≠ β j then w l else 0)) =
      (1-q)^2 := by
    rw [sum_comm]
    simp only [← mul_sum, complement_mass hs hb, ← sum_mul, complement_mass hs ha]
    rw [hs]
    dsimp [q]
    ring
  have right : (∑ i, ∑ j, ∑ l,
      w i * (w j - (if α j = α i then w j else 0) - (if β j = β l then w j else 0)) *
        (if α l = f i then w l else 0)) = q * (1-q-q) := by
    conv_lhs => arg 2; ext i; rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, sum_sub_distrib, hs, ha, hb]
    dsimp [q]
    ring
  simp only [split_mass, sum_sub_distrib]
  rw [left, right, rho_as_q]
  dsimp [q]
  ring

private theorem labeled_bad (hk : 3 ≤ k) {α β : Ω → Fin (k - 1)}
    (h : ∀ i j l, P.allowed i j l → α i ≠ α j ∧ β j ≠ β l ∧ β i ≠ α l) :
    IsStarBad k P := by
  rintro ⟨c, φ, _, hg⟩
  let label (i) := if i < c then β (φ i c) else α (φ c i)
  have sep (i j) (hij : i < j) (hi : i ≠ c) (hj : j ≠ c) : label i ≠ label j := by
    by_cases hjc : j < c
    · simpa [label, hjc, hij.trans hjc] using (h _ _ _ (hg i j c hij hjc (by simp))).2.1
    have hcj : c < j := by omega
    by_cases hic : i < c
    · simpa [label, hic, hjc] using (h _ _ _ (hg i c j hic hcj (by simp))).2.2
    simpa [label, hic, hjc] using (h _ _ _ (hg c i j (by omega) hij (by simp))).1
  have hinj : Function.Injective (label ∘ c.succAbove) := by
    intro i j he
    apply c.succAbove_right_injective
    by_contra hne
    have hi := c.succAbove_ne i
    have hj := c.succAbove_ne j
    exact (lt_or_gt_of_ne hne).elim (fun hl => sep _ _ hl hi hj he)
      (fun hl => sep _ _ hl hj hi he.symm)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

private theorem of_labeling (hk : 3 ≤ k) (hs : ∑ i, w i = 1)
    {α β : Ω → Fin (k - 1)} (h : IsExtremalLabeling k P w α β) :
    IsStarBad k P ∧ density P w = rho k := by
  obtain ⟨ha, hb, hl, ht, hp⟩ := h
  have hn := (support_iff α β).mp ⟨hl, ht⟩
  refine ⟨labeled_bad hk (fun i j l => (hp i j l).mp), ?_⟩
  rw [← massTest_sum β hs ha hb]
  simp only [density, massTest, hp, hn, ↓reduceIte, add_zero]

/-- Positive weights make the inclusion–exclusion bound rigid. -/
private theorem tight_tests {α β f : Ω → Fin (k - 1)}
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) (he : density P w = rho k)
    (ha : ∀ a, (∑ i, if α i = a then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ))
    (hb : ∀ b, (∑ i, if β i = b then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ))
    (hp : ∀ i j l, P.allowed i j l → α i ≠ α j ∧ β j ≠ β l ∧ f i ≠ α l) :
    (∀ i j l, P.allowed i j l ↔ α i ≠ α j ∧ β j ≠ β l ∧ f i ≠ α l) ∧
    ∀ i j l, ¬ (α i = α j ∧ β j = β l ∧ f i = α l) := by
  let m (i j l) := if P.allowed i j l then w i * w j * w l else 0
  have pos (i j l) := mul_pos (mul_pos (hw i) (hw j)) (hw l)
  have le (i j l) : m i j l ≤ massTest w α β f i j l := by
    by_cases h : P.allowed i j l
    · simp only [m, massTest, ite_eq_left h, ite_eq_left (hp i j l h), le_add_iff_nonneg_right]
      exact ite_nonneg (pos i j l).le le_rfl
    simp only [m, massTest, ite_eq_right h]
    exact add_nonneg (ite_nonneg (pos i j l).le le_rfl) (ite_nonneg (pos i j l).le le_rfl)
  have eq (i j l) : m i j l = massTest w α β f i j l := by
    have sum := he.trans (massTest_sum f hs ha hb).symm
    have ei := (sum_eq_sum_iff_of_le (fun a _ => sum_le_sum fun b _ =>
      sum_le_sum fun c _ => le a b c)).mp sum i (mem_univ i)
    have ej := (sum_eq_sum_iff_of_le (fun b _ => sum_le_sum fun c _ =>
      le i b c)).mp ei j (mem_univ j)
    exact (sum_eq_sum_iff_of_le (fun c _ => le i j c)).mp ej l (mem_univ l)
  constructor
  · intro i j l
    refine ⟨hp i j l, fun h => ?_⟩
    by_contra hn
    have e := eq i j l
    simp only [m, massTest, ite_eq_right hn, ite_eq_left h,
      ite_eq_right (show ¬ (α i = α j ∧ β j = β l ∧ f i = α l) from fun he => h.1 he.1),
      add_zero] at e
    exact (pos i j l).ne e
  · intro i j l h
    have hn : ¬ P.allowed i j l := fun hh => (hp i j l hh).1 h.1
    have e := eq i j l
    simp only [m, massTest, ite_eq_right hn, ite_eq_left h,
      ite_eq_right (show ¬ (α i ≠ α j ∧ β j ≠ β l ∧ f i ≠ α l) from fun he => he.1 h.1),
      zero_add] at e
    exact (pos i j l).ne e

/-! ## Rigidity of the clock experiment at equality -/

section ClockRigidity

variable (E : Ω → Ω → Prop) [DecidableRel E]

private theorem clock_full (hirr : ∀ i, ¬ E i i) (hfree : ¬ HasTransitiveClique k E)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (hd : ∀ i, outMiss E w i = 1 / ((k - 1 : ℕ) : ℝ) ∧
      inMiss E w i = 1 / ((k - 1 : ℕ) : ℝ)) :
    ∀ π ∈ perms univ, (selected E w π).length = k - 1 := by
  have len (π) := selected_length_le E w hirr hfree π
  have slot (π) : slotSum (k - 1) (selected E w π) (fun _ => 1) =
      ((selected E w π).length : ℝ) := by
    have hn := (selected_is_transitive_clique E w hirr π).1
    have e : univ.filter (fun i => i ∈ selected E w π) = (selected E w π).toFinset := by
      ext
      simp
    rw [slotSum_eq hn (len π), sum_boole, e, List.toFinset_card_of_nodup hn]
  have exp := clockAvg_slotSum E hirr hfree hw hs (fun _ => 1)
  simp only [clockAvg, slot, minMissMass, fun i => (hd i).1, fun i => (hd i).2,
    min_self, mul_one, div_eq_mul_inv, one_mul, inv_inv, ← sum_mul, hs] at exp
  have eq : ∑ π ∈ perms univ, permProb w π * ((selected E w π).length : ℝ) =
      ∑ π ∈ perms univ, permProb w π * ((k - 1 : ℕ) : ℝ) := by
    rw [← sum_mul, sum_permProb hw, one_mul]
    exact exp
  intro π hπ
  have he := (sum_eq_sum_iff_of_le (s := perms univ) (fun τ _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (len τ) : ((selected E w τ).length : ℝ) ≤ _)
      (permProb_nonneg hw τ))).mp eq π hπ
  exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (permProb_pos hw π).ne' he)

/-- The contribution of the suffix depends only on the set seen in the prefix. -/
private theorem clock_suffix (s : Finset Ω) (acc π τ : List Ω) :
    (selectAux E w s acc (π ++ τ)).length =
      (selectAux E w s acc π).length + (selectAux E w (s ∪ π.toFinset) [] τ).length := by
  induction π generalizing s acc with
  | nil =>
    simp only [List.nil_append, selectAux, List.toFinset_nil, union_empty]
    induction τ generalizing s acc with
    | nil => simp [selectAux]
    | cons a τ ih =>
      simp only [selectAux]
      split_ifs <;> (conv_lhs => rw [ih]) <;> (conv_rhs => rhs; rw [ih]) <;>
        simp [Nat.add_assoc]
  | cons a π ih =>
    simp only [List.cons_append, selectAux, ih, List.toFinset_cons, insert_union, union_insert]

private theorem clock_prefix
    (hfull : ∀ π ∈ perms univ, (selected E w π).length = r)
    (π τ : List Ω) (hp : π.Nodup) (ht : τ.Nodup) (he : π.toFinset = τ.toFinset) :
    (selected E w π).length = (selected E w τ).length := by
  let l := (univ \ π.toFinset).toList
  have eq (p : List Ω) (hn : p.Nodup) (hs : p.toFinset = π.toFinset) :
      (selected E w p).length + (selectAux E w π.toFinset [] l).length = r := by
    have hm : p ++ l ∈ perms univ := by
      refine mem_perms.mpr ⟨hn.append (nodup_toList _) ?_, ?_⟩
      · apply List.disjoint_left.mpr
        intro a ha
        simp [l, ← hs, ha]
      rw [List.toFinset_append, hs, toList_toFinset, union_sdiff_of_subset (subset_univ _)]
    simpa only [selected, clock_suffix, hs, empty_union] using hfull _ hm
  exact Nat.add_right_cancel ((eq π hp rfl).trans (eq τ ht he.symm).symm)

private theorem clock_equiv (hirr : ∀ i, ¬ E i i)
    (htie : ∀ i, outMiss E w i ≤ inMiss E w i)
    (hfull : ∀ π ∈ perms univ, (selected E w π).length = r) :
    Equivalence (fun i j => ¬ E i j) := by
  have sym (i j) (hij : ¬ E i j) : ¬ E j i := by
    intro hji
    have hne : i ≠ j := fun e => hirr j (by rwa [e] at hji)
    have eq := clock_prefix E hfull [i, j] [j, i] (by simp [hne]) (by simp [hne.symm])
      (by ext; simp [or_comm])
    simp [selected, selectAux, htie, missN, hij, hji] at eq
  refine ⟨hirr, fun {i j} => sym i j, ?_⟩
  intro i j l (hij : ¬ E i j) (hjl : ¬ E j l) (hil : E i l)
  have hji := sym _ _ hij
  have hlj := sym _ _ hjl
  have hli : E l i := by_contra fun h => sym _ _ h hil
  have ine : i ≠ j := fun e => hjl (by rwa [e] at hil)
  have jne : j ≠ l := fun e => hij (by rwa [← e] at hil)
  have il : i ≠ l := fun e => hirr l (by rwa [e] at hil)
  -- A rejected vertex remains in the seen set. Put both adjacent vertices first.
  have eq := clock_prefix E hfull [j, i, l] [i, l, j]
    (by simp [ine.symm, jne, il]) (by simp [ine, il, jne.symm])
    (by ext; simp [or_comm, or_left_comm])
  simp [selected, selectAux, htie, missN, hij, hlj, hji, hjl, hli] at eq

end ClockRigidity

private theorem layer_partition (hk : 2 ≤ k) (E : Ω → Ω → Prop) [DecidableRel E]
    (hirr : ∀ i, ¬ E i i) (hfree : ¬ HasTransitiveClique k E)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (hd : ∀ i, outMiss E w i = 1 / ((k - 1 : ℕ) : ℝ) ∧
      inMiss E w i = 1 / ((k - 1 : ℕ) : ℝ)) :
    ∃ α : Ω → Fin (k - 1),
      (∀ a, (∑ i, if α i = a then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ)) ∧
      (∀ i j, E i j ↔ α i ≠ α j) := by
  classical
  have htie (i) : outMiss E w i ≤ inMiss E w i := by rw [(hd i).1, (hd i).2]
  have hfull := clock_full E hirr hfree hw hs hd
  let s : Setoid Ω := ⟨_, clock_equiv E hirr htie hfull⟩
  let f : Ω → Quotient s := Quotient.mk s
  let _ : Fintype (Quotient s) := Fintype.ofSurjective f Quotient.mk_surjective
  have feq (i j) : f i = f j ↔ ¬ E i j :=
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have mass (a : Quotient s) :
      (∑ i, if f i = a then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ) := by
    obtain ⟨j, rfl⟩ : ∃ j, f j = a := Quotient.mk_surjective a
    have e := missN_mass E w hs j
    rw [missN, ite_eq_left (htie j), sum_filter, minMissMass, min_eq_left (htie j), (hd j).1] at e
    simpa only [← feq, eq_comm (a := f j)] using e
  have card : Fintype.card (Quotient s) = k - 1 := by
    have sum : (∑ a : Quotient s, 1 / ((k - 1 : ℕ) : ℝ)) = 1 := by
      trans ∑ a : Quotient s, ∑ i, if f i = a then w i else 0
      · exact sum_congr rfl fun a _ => (mass a).symm
      rw [sum_comm]
      simp [hs]
    have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k - 1 by omega)
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
      div_eq_iff hpos.ne', one_mul] at sum
    exact_mod_cast sum
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun i => e (f i), ?_, ?_⟩
  · intro a
    simpa only [← e.eq_symm_apply] using mass (e.symm a)
  intro i j
  simp only [ne_eq, e.apply_eq_iff_eq, feq, not_not]

/-! ## Matching rigidity -/

/-- Apply Hall to one row and a full set of representatives. If every part
had a neighbor we could choose all the representatives to be neighbors. -/
private theorem missing_row (hk : 2 ≤ k) (h : IsStarBad k P) {α : Ω → Fin (k - 1)}
    (hA : ∀ i j, Arel P i j ↔ α i ≠ α j) (i : Ω) :
    ∃ a, ∀ l, α l = a → ¬ Crel P i l := by
  by_contra! hn
  choose t ht hc using hn
  have hp : (List.ofFn t).Pairwise (Arel P) := List.pairwise_ofFn.mpr fun a b hab =>
    (hA _ _).mpr (by rw [ht, ht]; exact hab.ne)
  obtain ⟨σ, hσ⟩ := exists_match hk h (L := [i]) (by simp) hp
  let z : Fin (k - 1) := ⟨0, by omega⟩
  exact hσ z ⟨i, t (σ z), by simp [pad, z], by simp [pad], hc _⟩

private theorem missing_column (hk : 2 ≤ k) (h : IsStarBad k P) {β : Ω → Fin (k - 1)}
    (hB : ∀ i j, Brel P i j ↔ β i ≠ β j) (l : Ω) :
    ∃ b, ∀ i, β i = b → ¬ Crel P i l := by
  have hA (i j) : Arel (reversePalette P) i j ↔ β i ≠ β j := by
    rw [reverse_Arel, hB, ne_comm]
  simpa only [reverse_Crel] using missing_row hk (reverse_isStarBad h) hA l

omit [DecidableEq Ω] in
private theorem marginal_onto {α : Ω → Fin r} {q : ℝ} (hq : 0 < q)
    (ha : ∀ a, (∑ i, if α i = a then w i else 0) = q) : Function.Surjective α := by
  intro a
  by_contra! hn
  have hm := ha a
  simp [hn] at hm
  exact hq.ne hm

/-- For r ≥ 4, any pair outside the forced missing class has a middle
color. Indeed the common neighborhood has mass at least 1 - 2q. -/
private theorem cross_exact (hk : 5 ≤ k) {α β f : Ω → Fin (k - 1)}
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (hd : ∀ i, uDeg P w i = 1 / ((k - 1 : ℕ) : ℝ) ∧ zDeg P w i = 1 / ((k - 1 : ℕ) : ℝ))
    (hA : ∀ i j, Arel P i j ↔ α i ≠ α j)
    (hB : ∀ j l, Brel P j l ↔ β j ≠ β l)
    (hp : ∀ i j l, P.allowed i j l ↔ α i ≠ α j ∧ β j ≠ β l ∧ f i ≠ α l)
    (i l : Ω) : Crel P i l ↔ f i ≠ α l := by
  constructor
  · rintro ⟨j, hj⟩
    exact ((hp i j l).mp hj).2.2
  intro hne
  by_contra hc
  have hz : crossLoss P w i l = 0 := by
    apply sum_eq_zero
    intro j _
    exact ite_eq_right fun h => hc ⟨j, (hp _ _ _).mpr
      ⟨(hA _ _).mp h.1, (hB _ _).mp h.2.1, hne⟩⟩
  have hl := crossLoss_ge hw hs hc
  rw [hz, (hd i).1, (hd l).2] at hl
  linarith only [hl, (q_range hk).2]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Once each first label owns a whole second-label class, these classes
are distinct and exhaust the label set. -/
private theorem identify_labels {β f : Ω → Fin r} (hb : Function.Surjective β)
    (h : ∀ a, ∃ b, ∀ i, β i = b → f i = a) :
    ∃ e : Equiv.Perm (Fin r), ∀ i, e (f i) = β i := by
  choose g hg using h
  have inj : Function.Injective g := by
    intro a b he
    obtain ⟨i, hi⟩ := hb (g a)
    exact (hg a i hi).symm.trans (hg b i (hi.trans he))
  have surj := Finite.injective_iff_surjective.mp inj
  refine ⟨Equiv.ofBijective g ⟨inj, surj⟩, fun i => ?_⟩
  obtain ⟨a, ha⟩ := surj (β i)
  rw [hg a i ha.symm]
  exact ha

/-- At r = 2, all of the opposite first class is forced into a single
second class. In particular the joint support cannot be full. -/
private theorem cross_two (h : IsStarBad 3 P) (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (he : density P w = rho 3) {α β f : Ω → Fin 2} (ha : Function.Surjective α)
    (hA : ∀ i j, Arel P i j ↔ α i ≠ α j)
    (hB : ∀ j l, Brel P j l ↔ β j ≠ β l)
    (hp : ∀ i j l, P.allowed i j l ↔ α i ≠ α j ∧ β j ≠ β l ∧ f i ≠ α l)
    (hn : ∀ i j l, ¬ (α i = α j ∧ β j = β l ∧ f i = α l))
    (i l : Ω) : Crel P i l ↔ f i ≠ α l := by
  constructor
  · rintro ⟨j, hj⟩
    exact ((hp _ _ _).mp hj).2.2
  intro hil
  obtain ⟨j, hj⟩ := ha (f i)
  have hi : f i ≠ α i := fun e => hn i i i ⟨rfl, rfl, e⟩
  have hj' : f j ≠ f i := fun e => hn j j j ⟨rfl, rfl, e.trans hj.symm⟩
  have ej : f j = α l :=
    (show ∀ a b c : Fin 2, b ≠ a → a ≠ c → b = c by decide) _ _ _ hj' hil
  refine ⟨j, (three_leaves_allowed_iff h hw hs (he.trans rho_three) i j l).mpr ?_⟩
  exact ⟨(hA _ _).mpr (hj.symm ▸ hi.symm), (hB _ _).mpr (fun e => hn j j l ⟨rfl, e, ej⟩)⟩

private theorem of_degrees (hk : 3 ≤ k) (hk' : k ≠ 4) (h : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) (he : density P w = rho k)
    (hd : ∀ i, let q := 1 / ((k - 1 : ℕ) : ℝ)
      uDeg P w i = q ∧ vDeg P w i = q ∧ pDeg P w i = q ∧ zDeg P w i = q) :
    ∃ α β : Ω → Fin (k - 1), IsExtremalLabeling k P w α β := by
  have hk₂ : 2 ≤ k := by omega
  have hl := twoLayer_loopless h hk₂
  obtain ⟨α, ha, hA⟩ := layer_partition hk₂ (Arel P) (fun i => hl (.inr i))
    (Arel_no_Tk h hk₂) hw hs (fun i => ⟨(hd i).1, (hd i).2.1⟩)
  obtain ⟨β, hb, hB⟩ := layer_partition hk₂ (Brel P) (fun i => hl (.inl i))
    (Brel_no_Tk h hk₂) hw hs (fun i => (hd i).2.2)
  have hq : 0 < 1 / ((k - 1 : ℕ) : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have onto := marginal_onto hq ha
  choose f hf using missing_row hk₂ h hA
  obtain ⟨hp, hn⟩ := tight_tests (f := f) hw hs he ha hb (fun i j l hh =>
    ⟨(hA _ _).mp ⟨l, hh⟩, (hB _ _).mp ⟨i, hh⟩, fun e => hf i l e.symm ⟨j, hh⟩⟩)
  have hc : ∀ i l, Crel P i l ↔ f i ≠ α l := by
    by_cases h₃ : k = 3
    · subst k
      exact cross_two h hw hs he onto hA hB hp hn
    exact cross_exact (by omega : 5 ≤ k) hw hs (fun i => ⟨(hd i).1, (hd i).2.2.2⟩) hA hB hp
  have classes (a) : ∃ b, ∀ i, β i = b → f i = a := by
    obtain ⟨l, rfl⟩ := onto a
    obtain ⟨b, hmiss⟩ := missing_column hk₂ h hB l
    exact ⟨b, fun i hi => by_contra fun hne => hmiss i hi ((hc i l).mpr hne)⟩
  obtain ⟨e, heq⟩ := identify_labels (marginal_onto hq hb) classes
  have same (i j) : β i = β j ↔ f i = f j := by rw [← heq i, ← heq j, e.apply_eq_iff_eq]
  have hm (a) : (∑ i, if f i = a then w i else 0) = 1 / ((k - 1 : ℕ) : ℝ) := by
    simpa only [← heq, e.apply_eq_iff_eq] using hb (e a)
  have supp := (support_iff α f).mpr fun i j l ht =>
    hn i j l ⟨ht.1, (same j l).mpr ht.2.1, ht.2.2⟩
  refine ⟨α, f, ha, hm, supp.1, supp.2, fun i j l => ?_⟩
  simpa only [ne_eq, same] using hp i j l

private theorem of_four (h : IsStarBad 4 P) (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (he : density P w = rho 4) :
    ∃ α β : Ω → Fin (4 - 1), IsExtremalLabeling 4 P w α β := by
  obtain ⟨s, hb, hp⟩ := four_leaves_equality h hw hs (he.trans rho_four)
  let e := (ZMod.finEquiv 3).symm.toEquiv
  let α (i) := e (s i)
  let β (i) := e (s i + 1)
  have supp : (∀ a, ¬ SuppArc α β a a) ∧ ¬ HasTransitiveClique 3 (SuppArc α β) := by
    apply (support_iff α β).mpr
    intro i j l
    simp only [α, β, e.apply_eq_iff_eq, add_left_inj]
    rintro ⟨h₁, h₂, h₃⟩
    have heq : s i + 1 = s i := h₃.trans (h₁.trans h₂).symm
    exact one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))
  refine ⟨α, β, ?_, ?_, supp.1, supp.2, fun i j l => ?_⟩
  · intro a
    change Fin 3 at a
    change (∑ i, if e (s i) = a then w i else 0) = 1 / ((3 : ℕ) : ℝ)
    simp only [← e.eq_symm_apply, hb, Nat.cast_ofNat]
  · intro b
    change Fin 3 at b
    change (∑ i, if e (s i + 1) = b then w i else 0) = 1 / ((3 : ℕ) : ℝ)
    simp only [← e.eq_symm_apply, ← eq_sub_iff_add_eq, hb, Nat.cast_ofNat]
  · simpa only [α, β, ne_eq, e.apply_eq_iff_eq, add_left_inj,
      eq_comm (a := s i + 1)] using hp i j l

/-- Theorem 3. Zero-weight colors must be discarded for the forward direction. -/
theorem palette_equality_iff (hk : 3 ≤ k) (hw : IsPosWeight w) (hs : ∑ i, w i = 1) :
    (IsStarBad k P ∧ density P w = rho k) ↔
      ∃ α β : Ω → Fin (k - 1), IsExtremalLabeling k P w α β := by
  constructor
  · rintro ⟨h, he⟩
    by_cases h₄ : k = 4
    · subst k
      exact of_four h hw hs he
    apply of_degrees hk h₄ h hw hs he
    by_cases h₃ : k = 3
    · subst k
      norm_num
      exact (three_leaves_equality_degrees h hw hs (he.trans rho_three)).1
    exact five_plus_equality_degrees (by omega) h hw hs he
  · rintro ⟨α, β, h⟩
    exact of_labeling hk hs h

/-! ## Bipartite examples for even r -/

/-- A color consists of the source half, the source index and the target index.
The target always lies in the opposite half. -/
abbrev CrossingPair (r : ℕ) := (Bool × Fin (r / 2)) × Fin (r / 2)

/-- Identify the two equal halves with the label set. -/
def crossingEquiv (r : ℕ) (he : Even r) : Bool × Fin (r / 2) ≃ Fin r :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      Nat.two_mul_div_two_of_even he])

def crossingFirst (r : ℕ) (he : Even r) (i : CrossingPair r) : Fin r :=
  crossingEquiv r he i.1

def crossingSecond (r : ℕ) (he : Even r) (i : CrossingPair r) : Fin r :=
  crossingEquiv r he (!i.1.1, i.2)

def crossingPalette (r : ℕ) (hr : 4 ≤ r) (he : Even r) : Palette (CrossingPair r) where
  nonempty := ⟨(false, ⟨0, by omega⟩), ⟨0, by omega⟩⟩
  allowed i j l := crossingFirst r he i ≠ crossingFirst r he j ∧
    crossingSecond r he j ≠ crossingSecond r he l ∧ crossingSecond r he i ≠ crossingFirst r he l
  decAllowed _ _ _ := inferInstance

/-- The uniform construction of Section 5. Its support consists of all crossing
arcs in both directions. Neither coordinate determines the other. -/
theorem even_r_bipartite_extremal (r : ℕ) (hr : 4 ≤ r) (he : Even r) :
    let P := crossingPalette r hr he
    let α := crossingFirst r he
    let β := crossingSecond r he
    let side := fun a => ((crossingEquiv r he).symm a).1
    Function.Injective (fun i => (α i, β i)) ∧
    (∀ a b, SuppArc α β a b ↔ side a ≠ side b) ∧
    IsExtremalLabeling (r + 1) P (fun _ => 1 / (Fintype.card (CrossingPair r) : ℝ)) α β ∧
    IsStarBad (r + 1) P ∧ uniformDensity P = rho (r + 1) ∧
    (∃ i j, α i = α j ∧ β i ≠ β j) ∧ (∃ i j, β i = β j ∧ α i ≠ α j) := by
  intro P α β side
  let e := crossingEquiv r he
  let w := fun _ : CrossingPair r => 1 / (Fintype.card (CrossingPair r) : ℝ)
  have hc : Fintype.card (CrossingPair r) = r * (r / 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.two_mul_div_two_of_even he]
  have hn : 0 < ((r / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (Fintype.card (CrossingPair r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr P.nonempty)
  have hw : IsPosWeight w := fun _ => one_div_pos.mpr hp
  have hs : ∑ i, w i = 1 := by
    unfold w
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_self hp.ne']
  have ha (a : Fin r) : (∑ i, if α i = a then w i else 0) = 1 / (r : ℝ) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [α, crossingFirst, ← Equiv.eq_symm_apply, w, Fintype.sum_ite_eq',
      sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, hc, Nat.cast_mul]
    field_simp
  have hb (b : Fin r) : (∑ i, if β i = b then w i else 0) = 1 / (r : ℝ) := by
    let flip : CrossingPair r ≃ CrossingPair r :=
      { toFun i := ((!i.1.1, i.2), i.1.2)
        invFun i := ((!i.1.1, i.2), i.1.2)
        left_inv := fun i => by simp
        right_inv := fun i => by simp }
    exact (Equiv.sum_comp flip (fun i => if α i = b then w i else 0)).trans (ha b)
  have hinj : Function.Injective (fun i => (α i, β i)) := by
    intro i j h
    exact Prod.ext (e.injective (congrArg Prod.fst h))
      (Prod.mk.inj (e.injective (congrArg Prod.snd h))).2
  have support (a b : Fin r) : SuppArc α β a b ↔ side a ≠ side b := by
    constructor
    · rintro ⟨i, rfl, rfl⟩
      simp [side, α, β, crossingFirst, crossingSecond]
    · intro h
      refine ⟨(e.symm a, (e.symm b).2), e.apply_symm_apply a, ?_⟩
      apply e.eq_symm_apply.mp
      exact Prod.ext (Bool.eq_not_of_ne (Ne.symm h)).symm rfl
  have hex : IsExtremalLabeling (r + 1) P w α β := by
    refine ⟨ha, hb, fun a h => (support a a).mp h rfl, ?_, fun _ _ _ => Iff.rfl⟩
    rintro ⟨f, hf⟩
    have h01 := (support _ _).mp (hf 0 1 (by decide))
    have h02 := (support _ _).mp (hf 0 2 (by decide))
    have h12 := (support _ _).mp (hf 1 2 (by decide))
    exact h12 ((Bool.eq_not_of_ne h01.symm).trans (Bool.eq_not_of_ne h02.symm).symm)
  obtain ⟨bad, hd⟩ :=
    (palette_equality_iff (P := P) (k := r + 1) (by omega) hw hs).mpr ⟨α, β, hex⟩
  let x : Fin (r / 2) := ⟨0, by omega⟩
  let y : Fin (r / 2) := ⟨1, by omega⟩
  have hxy : x ≠ y := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact ⟨hinj, support, hex, bad, hd,
    ⟨((false, x), x), ((false, x), y), rfl, fun h => hxy (congrArg Prod.snd (e.injective h))⟩,
    ⟨((false, x), x), ((false, y), x), rfl, fun h => hxy (congrArg Prod.snd (e.injective h))⟩⟩

end UniformStars
