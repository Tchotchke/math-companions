module

public import UniformStars.Defs
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Tactic.Positivity

/-!
# The matching bound for five or more leaves

All expectations in the proof are finite sums. Within a layer the random order
is sampled by successive draws without replacement, proportional to weight.
-/

@[expose] public section

open Finset
noncomputable section

namespace UniformStars

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Palette Ω} {w : Ω → ℝ} {k r : ℕ}

/-! ## Outer links -/

private def forward (P : Palette Ω) (d : Ω → ℝ) (key : Ω → ℕ) (a b : Ω) :=
  if key a < key b ∧ Brel P a b then d a * d b else 0

private theorem forward_bound (hk : 2 ≤ k) (hb : IsStarBad k P)
    {d : Ω → ℝ} (hd : ∀ j, 0 ≤ d j) (key : Ω → ℕ) :
    2 * (∑ a, ∑ b, forward P d key a b) ≤
      (1 - 1 / ((k - 1 : ℕ) : ℝ)) * (∑ j, d j)^2 := by
  let D := fun a b => key a < key b ∧ Brel P a b
  let E := fun a b => D a b ∨ D b a
  have sym : ∀ ⦃a b⦄, E a b → E b a := fun _ _ h => h.symm
  have irr : ∀ a, ¬ E a a := by simp [E, D]
  have free : ¬ ∃ f : Fin (k - 1 + 1) ↪ Ω, ∀ a b, a ≠ b → E (f a) (f b) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rintro ⟨f, hf⟩
    let σ := Tuple.sort (key ∘ f)
    apply Brel_no_Tk hb hk
    refine ⟨σ.toEmbedding.trans f, fun a b hab => ?_⟩
    rcases hf (σ a) (σ b) (σ.injective.ne hab.ne) with h | h
    · exact h.2
    exact (not_lt_of_ge (Tuple.monotone_sort (key ∘ f) hab.le) h.1).elim
  have h := weighted_turan (r := k - 1) (by omega) sym irr free hd
  have e (a b : Ω) : (if E a b then d a * d b else 0) =
      forward P d key a b + forward P d key b a := by
    by_cases ha : D a b
    · have hn : ¬ D b a := fun h => ha.1.asymm h.1
      unfold E forward
      unfold D at *
      simp [ha, hn]
    by_cases hb' : D b a
    · unfold E forward
      unfold D at *
      simp [ha, hb', mul_comm]
    unfold E forward
    unfold D at *
    simp [ha, hb']
  simp only [e, sum_add_distrib] at h
  rw [sum_comm (f := fun a b => forward P d key b a), ← two_mul] at h
  exact h

/-- The two opposite orders within each block give exactly the required average. -/
theorem outer_link_L1_bound (hk : 2 ≤ k) (hb : IsStarBad k P)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (i : Ω) :
    L1 P w i ≤ (1 - 1 / ((k - 1 : ℕ) : ℝ)) * (1 - uDeg P w i / 2)^2 := by
  let d := fun j => if Arel P i j then w j else w j / 2
  have hd (j) : 0 ≤ d j := ite_nonneg (hw _) (div_nonneg (hw _) (by norm_num))
  have total : ∑ j, d j = 1 - uDeg P w i / 2 := by
    have e (j) : d j = (w j + if Arel P i j then w j else 0) / 2 := by
      unfold d
      split <;> ring
    simp only [e, div_eq_mul_inv, ← sum_mul, sum_add_distrib, hs, uDeg, Aout]
    ring
  let n := Fintype.card Ω
  let f := Fintype.equivFin Ω
  let key := fun j => if Arel P i j then (f j).val else n
  let rev := fun j => if Arel P i j then n - 1 - (f j).val else n
  have fn (a b) (t : Ω → ℕ) : 0 ≤ forward P d t a b :=
    ite_nonneg (mul_nonneg (hd _) (hd _)) le_rfl
  have h : L1 P w i ≤ ∑ a, ∑ b, (forward P d key a b + forward P d rev a b) := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split
    next h =>
      have ha : Arel P i a := ⟨b, h⟩
      have hab : Brel P a b := ⟨i, h⟩
      have ne : (f a).val ≠ (f b).val := by
        intro he
        have he' := f.injective (Fin.ext he)
        subst b
        exact twoLayer_loopless hb hk (.inl a) hab
      have ea : (f a).val < n := (f a).isLt
      have eb : (f b).val < n := (f b).isLt
      by_cases hb' : Arel P i b
      · rcases lt_or_gt_of_ne ne with he | he
        · apply le_add_of_le_of_nonneg _ (fn _ _ _)
          simp [forward, key, d, ha, hb', hab, he]
        · apply le_add_of_nonneg_of_le (fn _ _ _) _
          have hr : n - 1 - (f a).val < n - 1 - (f b).val := by omega
          simp [forward, rev, d, ha, hb', hab, hr]
      have hr : n - 1 - (f a).val < n := by omega
      simp only [forward, key, rev, d, ite_eq_left ha, ite_eq_right hb', ea, hr, hab, and_self, ite_true]
      linarith
    exact add_nonneg (fn _ _ _) (fn _ _ _)
  simp only [sum_add_distrib] at h
  rw [← total]
  linarith only [h, forward_bound hk hb hd key, forward_bound hk hb hd rev]

theorem outer_link_L3_bound (hk : 2 ≤ k) (hb : IsStarBad k P)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (i : Ω) :
    L3 P w i ≤ (1 - 1 / ((k - 1 : ℕ) : ℝ)) * (1 - zDeg P w i / 2)^2 := by
  have h := outer_link_L1_bound hk (reverse_isStarBad hb) hw hs i
  unfold L1 at h
  rw [sum_comm] at h
  simp only [uDeg, Aout, reverse_Arel] at h
  simpa only [L3, zDeg, Bin, reversePalette, mul_comm] using h

/-! ## Sampling without replacement -/

section Sampling

omit [Fintype Ω]

def perms (s : Finset Ω) := s.toList.permutations.toFinset

theorem mem_perms {s : Finset Ω} {l : List Ω} :
    l ∈ perms s ↔ l.Nodup ∧ l.toFinset = s := by
  rw [perms, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, by ext; simp [h.mem_iff]⟩
  rintro ⟨h, rfl⟩
  exact (List.perm_ext_iff_of_nodup h (nodup_toList _)).mpr fun _ => by simp

theorem cons_mem_perms {s : Finset Ω} {a : Ω} {l : List Ω} :
    a :: l ∈ perms s ↔ a ∈ s ∧ l ∈ perms (s.erase a) := by
  simp only [mem_perms, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨ha, hl⟩, rfl⟩
    exact ⟨mem_insert_self .., hl, (erase_insert (by simpa using ha)).symm⟩
  rintro ⟨ha, hl, he⟩
  exact ⟨⟨by simp [← List.mem_toFinset, he], hl⟩,
    by rw [he, insert_erase ha]⟩

private theorem sum_perms_cons {s : Finset Ω} (hne : s.Nonempty) (f : List Ω → ℝ) :
    ∑ π ∈ perms s, f π = ∑ a ∈ s, ∑ l ∈ perms (s.erase a), f (a :: l) := by
  let T := fun a => (perms (s.erase a)).image (List.cons a)
  have eq : perms s = s.biUnion T := by
    ext l
    cases l with
    | nil =>
      simp [mem_perms, T, Ne.symm hne.ne_empty]
    | cons a l => simp [cons_mem_perms, T]
  rw [eq, sum_biUnion]
  · refine sum_congr rfl fun a _ => sum_image ?_
    exact fun l _ m _ h => (List.cons.inj h).2
  intro a _ b _ hab
  refine disjoint_left.mpr ?_
  rintro _ ha hb
  obtain ⟨l, _, rfl⟩ := mem_image.mp ha
  obtain ⟨m, _, h⟩ := mem_image.mp hb
  exact hab (List.cons.inj h).1.symm

/-- Probability of a given order under successive weighted draws.
On a permutation, the remaining set at each step is exactly the current suffix. -/
def permProb (w : Ω → ℝ) : List Ω → ℝ
  | [] => 1
  | a :: l => w a / (∑ j ∈ (a :: l).toFinset, w j) * permProb w l

theorem permProb_pos (hw : ∀ i, 0 < w i) (l : List Ω) : 0 < permProb w l := by
  induction l with
  | nil => exact one_pos
  | cons a l ih =>
    exact mul_pos (div_pos (hw a) (sum_pos (fun j _ => hw j) ⟨a, by simp⟩)) ih

theorem permProb_nonneg (hw : ∀ i, 0 < w i) (l : List Ω) : 0 ≤ permProb w l :=
  (permProb_pos hw l).le

private theorem sum_draw {s : Finset Ω} (hne : s.Nonempty) (f : List Ω → ℝ) :
    ∑ π ∈ perms s, permProb w π * f π =
    ∑ a ∈ s, (w a / (∑ j ∈ s, w j)) *
      ∑ l ∈ perms (s.erase a), permProb w l * f (a :: l) := by
  rw [sum_perms_cons hne]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [permProb, (mem_perms.mp (cons_mem_perms.mpr ⟨ha, hl⟩)).2, mul_assoc]

theorem sum_permProb (hw : ∀ i, 0 < w i) (s : Finset Ω) :
    ∑ π ∈ perms s, permProb w π = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · have he : perms (∅ : Finset Ω) = {[]} := by ext l; cases l <;> simp [mem_perms]
      simp [h, he, permProb]
    have e := sum_draw (w := w) h (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    calc
      _ = ∑ a ∈ s, w a / (∑ j ∈ s, w j) := by
        refine sum_congr rfl fun a ha => ?_
        rw [ih _ (erase_ssubset ha), mul_one]
      _ = 1 := by
        simp only [div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ (sum_pos (fun j _ => hw j) h).ne'

/-- The first entry of the list in N is i (used with i ∈ N). -/
def firstIn (i : Ω) (N : Finset Ω) : List Ω → Prop
  | [] => False
  | a :: l => a = i ∨ (a ∉ N ∧ firstIn i N l)

open scoped Classical in
theorem prob_first_in_subset (hw : ∀ i, 0 < w i) {s N : Finset Ω}
    {i : Ω} (hi : i ∈ N) (hn : N ⊆ s) :
    (∑ π ∈ perms s, if firstIn i N π then permProb w π else 0) =
      w i / ∑ j ∈ N, w j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : s.Nonempty := ⟨i, hn hi⟩
    have e := sum_draw (w := w) h (fun π => if firstIn i N π then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e]
    let W := ∑ j ∈ s, w j
    let V := ∑ j ∈ N, w j
    have hW : 0 < W := sum_pos (fun j _ => hw j) h
    have hV : 0 < V := sum_pos (fun j _ => hw j) ⟨i, hi⟩
    calc
      _ = ∑ a ∈ s, ((if a = i then w i / W else 0) +
          (w a - if a ∈ N then w a else 0) * (W⁻¹ * (w i / V))) := by
        refine sum_congr rfl fun a ha => ?_
        by_cases ai : a = i
        · subst a
          simp [firstIn, sum_permProb hw, hi, W]
        by_cases an : a ∈ N
        · simp [firstIn, ai, an]
        have hn' : N ⊆ s.erase a :=
          fun j hj => mem_erase.mpr ⟨fun hj' => an (hj' ▸ hj), hn hj⟩
        simp only [firstIn, ai, an, not_false_eq_true, true_and, false_or,
          ite_false, ih _ (erase_ssubset ha) hn', sub_zero, zero_add]
        simp only [W, V, div_eq_mul_inv, mul_assoc]
      _ = w i / V := by
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (hn hi), ← sum_mul, sum_sub_distrib,
          ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hn]
        change w i / W + (W - V) * (W⁻¹ * (w i / V)) = w i / V
        field_simp
        ring

end Sampling

section Selection

variable (E : Ω → Ω → Prop) [DecidableRel E] (w : Ω → ℝ)

def outMiss (i : Ω) := 1 - ∑ j, if E i j then w j else 0
def inMiss (i : Ω) := 1 - ∑ j, if E j i then w j else 0
def minMissMass (i : Ω) := min (outMiss E w i) (inMiss E w i)

/-- The choice is fixed before sampling, with outgoing preferred on ties. -/
def missN (i : Ω) : Finset Ω :=
  if outMiss E w i ≤ inMiss E w i then univ.filter fun j => ¬ E i j
  else univ.filter fun j => ¬ E j i

omit [DecidableEq Ω] in
theorem missN_mass (hs : ∑ i, w i = 1) (i : Ω) :
    ∑ j ∈ missN E w i, w j = minMissMass E w i := by
  have e (D : Ω → Prop) [DecidablePred D] :
      ∑ j ∈ univ.filter (fun j => ¬ D j), w j =
        1 - ∑ j, if D j then w j else 0 := by
    rw [← sum_filter, eq_sub_iff_add_eq, add_comm, sum_filter_add_sum_filter_not, hs]
  unfold missN minMissMass
  split
  next h => rw [min_eq_left h]; exact e (E i)
  next h => rw [min_eq_right (le_of_not_ge h)]; exact e (fun j => E j i)

omit [DecidableEq Ω] in
theorem mem_missN_self (hirr : ∀ i, ¬ E i i) (i : Ω) : i ∈ missN E w i := by
  unfold missN
  split <;> simp [hirr i]

/-- Keep the entire prefix in seen, including vertices that were rejected. -/
def selectAux (seen : Finset Ω) (acc : List Ω) : List Ω → List Ω
  | [] => acc
  | a :: l =>
    let next := if Disjoint seen (missN E w a) then
        if outMiss E w a ≤ inMiss E w a then a :: acc else acc ++ [a]
      else acc
    selectAux (insert a seen) next l

/-- Prepend each outgoing winner and append each incoming winner. -/
def selected (π : List Ω) : List Ω := selectAux E w ∅ [] π

theorem mem_selectAux (i : Ω) (seen : Finset Ω) (acc π : List Ω) :
    i ∈ selectAux E w seen acc π ↔ i ∈ acc ∨
      (Disjoint seen (missN E w i) ∧ firstIn i (missN E w i) π) := by
  induction π generalizing seen acc with
  | nil => simp [selectAux, firstIn]
  | cons a l ih =>
    rw [selectAux, ih, firstIn, disjoint_insert_left]
    by_cases hai : a = i
    · subst a
      split_ifs <;> simp_all only [List.mem_cons, List.mem_append] <;> tauto
    split_ifs <;> simp [hai, Ne.symm hai] <;> tauto

theorem mem_selected (i : Ω) (π : List Ω) :
    i ∈ selected E w π ↔ firstIn i (missN E w i) π := by
  simp [selected, mem_selectAux]

private theorem aux_clique (seen : Finset Ω) (acc π : List Ω)
    (hsub : ∀ j ∈ acc, j ∈ seen) (hacc : acc.Pairwise E) :
    (selectAux E w seen acc π).Pairwise E := by
  induction π generalizing seen acc with
  | nil => exact hacc
  | cons a l ih =>
    rw [selectAux]
    split
    next hd =>
      have outside (b) (hb : b ∈ acc) := disjoint_left.mp hd (hsub b hb)
      split
      next h =>
        apply ih
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact mem_insert_self ..
          exact mem_insert_of_mem (hsub j hj)
        exact List.pairwise_cons.mpr ⟨fun b hb => by
          simpa [missN, h] using outside b hb, hacc⟩
      next h =>
        apply ih
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact mem_insert_of_mem (hsub j hj)
          exact mem_insert.mpr (Or.inl (List.mem_singleton.mp hj))
        refine List.pairwise_append.mpr ⟨hacc, by simp, ?_⟩
        intro b hb c hc
        obtain rfl := List.mem_singleton.mp hc
        simpa [missN, h] using outside b hb
    exact ih _ _ (fun j hj => mem_insert_of_mem (hsub j hj)) hacc

theorem selected_is_transitive_clique (hirr : ∀ i, ¬ E i i) (π : List Ω) :
    (selected E w π).Nodup ∧ (selected E w π).Pairwise E := by
  have h := aux_clique E w ∅ [] π (by simp) (by simp)
  exact ⟨h.imp fun {i j} (hij : E i j) (he : i = j) => hirr i (by rwa [← he] at hij), h⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem clique_length_le {α : Type*} {D : α → α → Prop} {l : List α}
    (hirr : ∀ a, ¬ D a a) (hfree : ¬ HasTransitiveClique k D) (hc : l.Pairwise D) :
    l.length ≤ k - 1 := by
  by_contra! h
  have hk : k ≤ l.length := by omega
  have hn : l.Nodup := hc.imp fun {i j} (hij : D i j) (he : i = j) => hirr i (by rwa [← he] at hij)
  apply hfree
  exact ⟨⟨fun a => l.get (Fin.castLE hk a), fun _ _ e =>
    Fin.ext (congrArg (@Fin.val l.length) ((List.nodup_iff_injective_get.mp hn) e))⟩,
    fun _ _ hab => List.pairwise_iff_get.mp hc _ _ hab⟩

theorem selected_length_le (hirr : ∀ i, ¬ E i i) (hfree : ¬ HasTransitiveClique k E)
    (π : List Ω) : (selected E w π).length ≤ k - 1 :=
  clique_length_le hirr hfree (selected_is_transitive_clique E w hirr π).2

theorem selected_prob (hirr : ∀ i, ¬ E i i) (hw : IsPosWeight w)
    (hs : ∑ i, w i = 1) (i : Ω) :
    (∑ π ∈ perms univ, if i ∈ selected E w π then permProb w π else 0) =
      w i / minMissMass E w i := by
  classical
  simp only [mem_selected, prob_first_in_subset hw (mem_missN_self E w hirr i)
    (subset_univ _), missN_mass E w hs]

end Selection

/-! ## Hall matching of the two orders -/

def pad {α : Type*} (l : List α) (a : Fin r) := l[a.val]?

def missingCross (P : Palette Ω) (L R : List Ω) (a b : Fin r) : Prop :=
  ¬ ∃ i j, pad L a = some i ∧ pad R b = some j ∧ Crel P i j

private theorem real_sublist {α : Type*} {D : α → α → Prop}
    {l : List α} (hl : l.Pairwise D) (S : Finset (Fin r))
    (h : ∀ a ∈ S, ∃ i, pad l a = some i) :
    ∃ f : Fin S.card → α, (List.ofFn f).Pairwise D ∧
      ∀ i, pad l (S.orderEmbOfFin rfl i) = some (f i) := by
  choose f hf using fun i => h _ (S.orderEmbOfFin_mem rfl i)
  refine ⟨f, List.pairwise_ofFn.mpr ?_, hf⟩
  intro i j hij
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp (hf i)
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp (hf j)
  rw [← ei, ← ej]
  exact List.pairwise_iff_get.mp hl ⟨_, hi⟩ ⟨_, hj⟩
    ((S.orderEmbOfFin rfl).strictMono hij)

theorem exists_match (hk : 2 ≤ k) (hb : IsStarBad k P)
    {L R : List Ω} (hl : L.Pairwise (Brel P)) (hr : R.Pairwise (Arel P)) :
    ∃ σ : Equiv.Perm (Fin (k - 1)), ∀ a, missingCross P L R a (σ a) := by
  classical
  let N := fun a : Fin (k - 1) => univ.filter (missingCross P L R a)
  suffices hall : ∀ S : Finset (Fin (k - 1)), S.card ≤ (S.biUnion N).card by
    obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
    exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩,
      fun a => (mem_filter.mp (h a)).2⟩
  intro S
  by_contra! h
  let T := (S.biUnion N)ᶜ
  have ht : T.card = k - 1 - (S.biUnion N).card := by simp [T, card_compl]
  have hs : S.card ≤ k - 1 := by simpa using card_le_univ S
  obtain ⟨a₀, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b₀, hb'⟩ := card_pos.mp (show 0 < T.card by omega)
  have cross (a) (ha : a ∈ S) (b) (hb : b ∈ T) :
      ∃ i j, pad L a = some i ∧ pad R b = some j ∧ Crel P i j := by
    by_contra hn
    exact mem_compl.mp hb (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
  obtain ⟨f, hf, ef⟩ := real_sublist hl S fun a h' => by
    obtain ⟨i, _, hi, _⟩ := cross a h' b₀ hb'
    exact ⟨i, hi⟩
  obtain ⟨g, hg, eg⟩ := real_sublist hr T fun b h' => by
    obtain ⟨_, j, _, hj, _⟩ := cross a₀ ha b h'
    exact ⟨j, hj⟩
  have hc : ((List.ofFn f).map Sum.inl ++ (List.ofFn g).map Sum.inr).Pairwise
      (TwoLayerAdj P) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr hf, List.pairwise_map.mpr hg, ?_⟩
    intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy'
    obtain ⟨a, b, ea, eb, hab⟩ :=
      cross _ (S.orderEmbOfFin_mem rfl i) _ (T.orderEmbOfFin_mem rfl j)
    rw [ef, Option.some.injEq] at ea
    rw [eg, Option.some.injEq] at eb
    exact show Crel P (f i) (g j) by rwa [ea, eb]
  have bad := clique_length_le (twoLayer_loopless hb hk) (twoLayer_no_Tk hb hk) hc
  simp only [List.length_append, List.length_map, List.length_ofFn] at bad
  omega

open scoped Classical in
def matchFun (P : Palette Ω) (L R : List Ω) (r : ℕ) : Equiv.Perm (Fin r) :=
  if h : ∃ σ : Equiv.Perm (Fin r), ∀ a, missingCross P L R a (σ a) then
    h.choose
  else Equiv.refl _

theorem matchFun_spec (hk : 2 ≤ k) (hb : IsStarBad k P)
    {L R : List Ω} (hl : L.Pairwise (Brel P)) (hr : R.Pairwise (Arel P)) :
    ∀ a, missingCross P L R a (matchFun P L R (k - 1) a) := by
  have h := exists_match hk hb hl hr
  rw [matchFun, dite_eq_left h]
  exact h.choose_spec

/-- Sum over the real slots of a padded list. -/
def slotSum (r : ℕ) (l : List Ω) (f : Ω → ℝ) : ℝ :=
  ∑ a : Fin r, (pad l a).elim 0 f

theorem slotSum_eq {l : List Ω} (hn : l.Nodup) (hl : l.length ≤ r) (f : Ω → ℝ) :
    slotSum r l f = ∑ i, if i ∈ l then f i else 0 := by
  let S := univ.filter fun a : Fin r => a.val < l.length
  have lt (a) (ha : a ∈ S) : a.val < l.length := (mem_filter.mp ha).2
  rw [slotSum, ← sum_filter]
  have e : (univ.filter fun i => i ∈ l) = l.toFinset := by ext; simp
  rw [e]
  trans ∑ a ∈ S, (pad l a).elim 0 f
  · symm
    refine sum_subset (subset_univ _) fun a ha hnS => ?_
    have h : l.length ≤ a.val := le_of_not_gt fun h => hnS (mem_filter.mpr ⟨ha, h⟩)
    simp [pad, List.getElem?_eq_none h]
  refine sum_bij (fun a ha => l.get ⟨a.val, lt a ha⟩) ?_ ?_ ?_ ?_
  · intro a ha
    exact List.mem_toFinset.mpr (List.get_mem ..)
  · intro a ha b hb h
    exact Fin.ext (congrArg (@Fin.val l.length) (hn.get_inj_iff.mp h))
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb)
    exact ⟨⟨i.val, i.isLt.trans_le hl⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩
  intro a ha
  simp [pad, lt a ha]

def clockAvg (w : Ω → ℝ) (f : List Ω → ℝ) :=
  ∑ π ∈ perms univ, permProb w π * f π

theorem clockAvg_mono (hw : IsPosWeight w) {f g : List Ω → ℝ} (h : ∀ π, f π ≤ g π) :
    clockAvg w f ≤ clockAvg w g :=
  sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (h π) (permProb_nonneg hw π)

theorem clockAvg_slotSum (E : Ω → Ω → Prop) [DecidableRel E] (hirr : ∀ i, ¬ E i i)
    (hfree : ¬ HasTransitiveClique k E) (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (f : Ω → ℝ) :
    clockAvg w (fun π => slotSum (k - 1) (selected E w π) f) =
      ∑ i, w i / minMissMass E w i * f i := by
  have e (π) := slotSum_eq (selected_is_transitive_clique E w hirr π).1
    (selected_length_le E w hirr hfree π) f
  simp only [clockAvg, e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← selected_prob E w hirr hw hs i, sum_mul]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]

/-! ## The loss from missing cross pairs -/

def crossLoss (P : Palette Ω) (w : Ω → ℝ) (i l : Ω) :=
  ∑ j, if Arel P i j ∧ Brel P j l ∧ ¬ Crel P i l then w j else 0

def middleMass (P : Palette Ω) (w : Ω → ℝ) :=
  ∑ j, w j * (1 - vDeg P w j) * (1 - pDeg P w j)

theorem proj_loss_bound (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) :
    density P w + (∑ i, ∑ l, w i * w l * crossLoss P w i l) ≤ middleMass P w := by
  apply le_trans (add_le_add_left (density_le_proj P hw) _)
  unfold middleMass
  simp only [vDeg, pDeg, sub_sub_cancel, Ain, Bout, crossLoss, mul_sum]
  simp only [sum_mul]
  conv_rhs => arg 2; ext j; rw [sum_comm]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  by_cases a : Arel P i j <;> by_cases b : Brel P j l <;> by_cases c : Crel P i l <;>
    simp [a, b, c, mul_comm, mul_left_comm]

theorem crossLoss_nonneg (P : Palette Ω) (hw : IsPosWeight w) (i l : Ω) :
    0 ≤ crossLoss P w i l :=
  sum_nonneg fun j _ => ite_nonneg (hw j).le le_rfl

theorem crossLoss_ge (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    {i l : Ω} (hc : ¬ Crel P i l) :
    1 - uDeg P w i - zDeg P w l ≤ crossLoss P w i l := by
  rw [uDeg, zDeg, sub_sub_cancel, sub_sub_eq_add_sub, Aout, Bin, crossLoss,
    ← hs, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases a : Arel P i j <;> by_cases b : Brel P j l <;>
    simp [a, b, hc, (hw j).le]

def pairCost (P : Palette Ω) (w : Ω → ℝ) (i l : Ω) :=
  yDeg P w i * xDeg P w l * crossLoss P w i l

def slotVal (P : Palette Ω) (w : Ω → ℝ) (L R : List Ω) (a : Fin r) : ℝ :=
  (pad L a).elim 0 fun i =>
    (pad R (matchFun P L R r a)).elim 0 fun l =>
      yDeg P w i * xDeg P w l * (1 - uDeg P w i - zDeg P w l)

def matchCost (P : Palette Ω) (w : Ω → ℝ) (r : ℕ) (L R : List Ω) :=
  ∑ a : Fin r, slotVal P w L R a

/-- First replace the signed factor on a matched pair by its nonnegative
common-neighbor mass. Only then sum over all pairs of real slots. -/
private theorem matchCost_le (hk : 2 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    {L R : List Ω} (hl : L.Pairwise (Brel P)) (hr : R.Pairwise (Arel P)) :
    matchCost P w (k - 1) L R ≤
      slotSum (k - 1) L (fun i => slotSum (k - 1) R (pairCost P w i)) := by
  have pos (i l) := mul_pos
    (yDeg_pos (twoLayer_loopless hb hk) (fun j => (hw j).le) hs (hw i))
    (xDeg_pos (twoLayer_loopless hb hk) (fun j => (hw j).le) hs (hw l))
  refine sum_le_sum fun a _ => ?_
  unfold slotVal
  cases e : pad L a with
  | none => exact le_rfl
  | some i =>
    change (pad R (matchFun P L R (k - 1) a)).elim 0 _ ≤ slotSum _ R (pairCost P w i)
    have nn (b : Fin (k - 1)) (_ : b ∈ univ) : 0 ≤ (pad R b).elim 0 (pairCost P w i) := by
      cases pad R b with
      | none => exact le_rfl
      | some j => exact mul_nonneg (pos i j).le (crossLoss_nonneg P hw i j)
    apply le_trans _ (single_le_sum nn (mem_univ (matchFun P L R (k - 1) a)))
    cases e' : pad R (matchFun P L R (k - 1) a) with
    | none => exact le_rfl
    | some l =>
      have hc : ¬ Crel P i l := fun h => matchFun_spec hk hb hl hr a ⟨i, l, e, e', h⟩
      exact mul_le_mul_of_nonneg_left (crossLoss_ge hw hs hc) (pos i l).le

theorem clockAvg_double (hk : 2 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) (f : Ω → Ω → ℝ) :
    clockAvg w (fun π => clockAvg w fun τ =>
      slotSum (k - 1) (selected (Brel P) w π)
        (fun i => slotSum (k - 1) (selected (Arel P) w τ) (f i))) =
      ∑ i, w i / yDeg P w i * ∑ l, w l / xDeg P w l * f i l := by
  have b := clockAvg_slotSum (Brel P) (fun i => twoLayer_loopless hb hk (.inl i))
    (Brel_no_Tk hb hk) hw hs
  have a := clockAvg_slotSum (Arel P) (fun i => twoLayer_loopless hb hk (.inr i))
    (Arel_no_Tk hb hk) hw hs
  change _ = ∑ i, w i / minMissMass (Brel P) w i *
    ∑ l, w l / minMissMass (Arel P) w l * f i l
  simp_rw [← a]
  rw [← b]
  unfold clockAvg
  refine sum_congr rfl fun π _ => congrArg (permProb w π * ·) ?_
  unfold slotSum
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases pad (selected (Brel P) w π) j <;> simp [Option.elim, mul_sum]

/-- Independent clock orders and a deterministic Hall matching for each outcome. -/
theorem density_match (hk : 2 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) :
    density P w ≤ middleMass P w - clockAvg w (fun π => clockAvg w fun τ =>
      matchCost P w (k - 1) (selected (Brel P) w π) (selected (Arel P) w τ)) := by
  rw [le_sub_iff_add_le]
  apply le_trans _ (proj_loss_bound P (fun i => (hw i).le))
  apply add_le_add le_rfl
  apply le_trans (clockAvg_mono hw fun π => clockAvg_mono hw fun τ =>
    matchCost_le hk hb hw hs
      (selected_is_transitive_clique (Brel P) w (fun i => twoLayer_loopless hb hk (.inl i)) π).2
      (selected_is_transitive_clique (Arel P) w (fun i => twoLayer_loopless hb hk (.inr i)) τ).2)
  rw [clockAvg_double hk hb hw hs]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hy := yDeg_pos (twoLayer_loopless hb hk) (fun j => (hw j).le) hs (hw i)
  have hx := xDeg_pos (twoLayer_loopless hb hk) (fun j => (hw j).le) hs (hw l)
  unfold pairCost
  field_simp

/-- The matching inequality written with the product probability explicitly. -/
theorem density_match_sum (hk : 2 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) :
    density P w ≤ (∑ i, w i * (1 - vDeg P w i) * (1 - pDeg P w i)) -
      ∑ π ∈ perms univ, ∑ τ ∈ perms univ, permProb w π * permProb w τ *
        ∑ a : Fin (k - 1), slotVal P w (selected (Brel P) w π) (selected (Arel P) w τ) a := by
  simpa only [middleMass, clockAvg, matchCost, mul_sum, mul_assoc] using density_match hk hb hw hs

/-! ## Separating the two endpoints -/

def fSep (q b h : ℝ) :=
  let t := 1/2 - q
  q*b*(1/2-h) + q*t*(b-q) - (b*(1/2-h)-q*t)^2/(4*t) - t*(b-q)^2

def FSep (q b h : ℝ) :=
  (fSep q b h + 3*q^2*(1/2-q))/b - 3*q*(1/2-q)

def Rfun (q u v p z : ℝ) :=
  (1 - 3*q + 3*q^2) - (1-v)*(1-p) +
    FSep q (min p z) u + FSep q (min u v) z + 0.42*(u+z-v-p)

def R0fun (q x y : ℝ) :=
  (3*(1/2-q)^2-x*y)/(4*(1/2-q)) * ((x-q)^2/x + (y-q)^2/y)

def DeltaFun (x y v p : ℝ) := (0.58-x)*(0.58-y) - (0.58-v)*(0.58-p)

def Pfun (q u x y : ℝ) := 4*(1/2-q)*(0.42-1.5*q) + y*(1-u-x)

variable {q u v p z x y : ℝ}

theorem two_square_sep (hq : q ≤ 1/4) (b a u z : ℝ) :
    let t := 1/2-q
    b*a*(1-u-z) - fSep q b u - fSep q a z =
      ((b*(1/2-u)-q*t+2*t*(a-q))^2 + (a*(1/2-z)-q*t+2*t*(b-q))^2)/(4*t) := by
  have ht : 0 < 1/2-q := by linarith
  simp only [fSep]
  generalize et : 1/2-q = t at ht ⊢
  field_simp
  subst t
  ring

theorem fSep_zero_shift (hq : q ≤ 1/4) (h : ℝ) :
    fSep q 0 h + 3*q^2*(1/2-q) = 3*q^2*(1/2-q)/4 := by
  have ht : 0 < 1/2-q := by linarith
  simp only [fSep]
  generalize et : 1/2-q = t at ht ⊢
  field_simp
  subst t
  ring

set_option maxHeartbeats 1600000 in
theorem Rfun_expand (hq : q ≤ 1/4) (hx : 0 < min u v) (hy : 0 < min p z) :
    let x := min u v
    let y := min p z
    Rfun q u v p z = R0fun q x y + DeltaFun x y v p +
      ((u-x)*Pfun q u x y + (z-y)*Pfun q z y x)/(4*(1/2-q)) := by
  have ht : 0 < 1/2-q := by linarith
  simp only [Rfun, FSep, fSep, DeltaFun, R0fun, Pfun]
  generalize min u v = x at hx ⊢
  generalize min p z = y at hy ⊢
  generalize et : 1/2-q = t at ht ⊢
  field_simp
  subst t
  ring

theorem rho_as_q (k : ℕ) :
    let q := 1 / ((k - 1 : ℕ) : ℝ)
    rho k = 1 - 3*q + 3*q^2 := by
  simp only [rho, div_eq_mul_inv]
  ring

theorem q_range (hk : 5 ≤ k) :
    0 < 1 / ((k - 1 : ℕ) : ℝ) ∧ 1 / ((k - 1 : ℕ) : ℝ) ≤ 1/4 := by
  have h : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k - 1 by omega)
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) h⟩

private def charge (q : ℝ) (m h : Ω → ℝ) (i : Ω) :=
  fSep q (m i) (h i) + 3*q^2*(1/2-q)

private theorem separated_at_slot (hq : q ≤ 1/4) (P : Palette Ω) (w : Ω → ℝ)
    (L R : List Ω) (a : Fin r) :
    (pad L a).elim 0 (charge q (yDeg P w) (uDeg P w)) +
      (pad R (matchFun P L R r a)).elim 0 (charge q (xDeg P w) (zDeg P w)) ≤
      slotVal P w L R a + 2*(3*q^2*(1/2-q)) := by
  have ht : 0 < 1/2-q := by linarith
  have dz : 0 ≤ fSep q 0 0 + 3*q^2*(1/2-q) := by
    rw [fSep_zero_shift hq]
    positivity
  have sep (b a u z : ℝ) : fSep q b u + fSep q a z ≤ b*a*(1-u-z) := by
    have h : 0 ≤ b*a*(1-u-z) - fSep q b u - fSep q a z := by
      rw [two_square_sep hq]
      positivity
    linarith
  unfold slotVal
  cases pad L a with
  | none =>
    cases pad R (matchFun P L R r a) with
    | none =>
      simp only [Option.elim, add_zero, zero_add]
      positivity
    | some l =>
      simp only [Option.elim, charge]
      linarith only [dz, sep 0 (xDeg P w l) 0 (zDeg P w l)]
  | some i =>
    cases pad R (matchFun P L R r a) with
    | none =>
      simp only [Option.elim, charge]
      linarith only [dz, sep (yDeg P w i) 0 (uDeg P w i) 0]
    | some l =>
      simp only [Option.elim, charge]
      linarith only [sep (yDeg P w i) (xDeg P w l) (uDeg P w i) (zDeg P w l)]

private theorem separated_cost (hq : q ≤ 1/4) (hr : (r : ℝ)*q = 1)
    (P : Palette Ω) (w : Ω → ℝ) (L R : List Ω) :
    slotSum r L (charge q (yDeg P w) (uDeg P w)) +
      slotSum r R (charge q (xDeg P w) (zDeg P w)) - 2*(3*q*(1/2-q)) ≤
        matchCost P w r L R := by
  have h := sum_le_sum (s := univ) fun (a : Fin r) _ => separated_at_slot hq P w L R a
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Equiv.sum_comp (matchFun P L R r)
    (fun b => (pad R b).elim 0 (charge q (xDeg P w) (zDeg P w)))] at h
  unfold slotSum matchCost
  linarith only [h, congrArg (fun c : ℝ => c * (q*(1/2-q))) hr]

private theorem avg_const (hw : IsPosWeight w) (c : ℝ) :
    clockAvg w (fun _ => c) = c := by
  rw [clockAvg, ← sum_mul, sum_permProb hw, one_mul]

private theorem avg_add (w : Ω → ℝ) (f g : List Ω → ℝ) :
    clockAvg w (fun π => f π + g π) = clockAvg w f + clockAvg w g := by
  simp only [clockAvg, mul_add, sum_add_distrib]

private theorem avg_sub (w : Ω → ℝ) (f g : List Ω → ℝ) :
    clockAvg w (fun π => f π - g π) = clockAvg w f - clockAvg w g := by
  simp only [clockAvg, mul_sub, sum_sub_distrib]

private theorem avg_charge (E : Ω → Ω → Prop) [DecidableRel E]
    (hirr : ∀ i, ¬ E i i) (hfree : ¬ HasTransitiveClique k E)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) (q : ℝ) (h : Ω → ℝ) :
    clockAvg w (fun π => slotSum (k - 1) (selected E w π) (charge q (minMissMass E w) h)) =
      (∑ i, w i * FSep q (minMissMass E w i) (h i)) + 3*q*(1/2-q) := by
  rw [clockAvg_slotSum E hirr hfree hw hs]
  have e : ∑ i, w i * (3*q*(1/2-q)) = 3*q*(1/2-q) := by rw [← sum_mul, hs, one_mul]
  rw [← e, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold FSep charge
  simp only [div_eq_mul_inv]
  ring

omit [DecidableEq Ω] in
private theorem mass_balance (E : Ω → Ω → Prop) [DecidableRel E] (w : Ω → ℝ) :
    ∑ i, w i * outMiss E w i = ∑ i, w i * inMiss E w i := by
  simp only [outMiss, inMiss, mul_sub, sum_sub_distrib, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (f := fun i j => if E i j then w i * w j else 0)]
  simp only [mul_comm]

theorem density_gap_ge_exp_R (hk : 5 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) :
    let q := 1 / ((k - 1 : ℕ) : ℝ)
    rho k - density P w ≥
      ∑ i, w i * Rfun q (uDeg P w i) (vDeg P w i) (pDeg P w i) (zDeg P w i) := by
  intro q
  have hk' : 2 ≤ k := by omega
  have hr : ((k - 1 : ℕ) : ℝ)*q = 1 := by
    have h : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    unfold q
    field_simp
  have m := density_match hk' hb hw hs
  have b := avg_charge (Brel P) (fun i => twoLayer_loopless hb hk' (.inl i))
    (Brel_no_Tk hb hk') hw hs q (uDeg P w)
  have a := avg_charge (Arel P) (fun i => twoLayer_loopless hb hk' (.inr i))
    (Arel_no_Tk hb hk') hw hs q (zDeg P w)
  have h := clockAvg_mono hw fun π => clockAvg_mono hw fun τ =>
    separated_cost (q_range hk).2 hr P w
      (selected (Brel P) w π) (selected (Arel P) w τ)
  change clockAvg w (fun π => clockAvg w fun τ =>
    slotSum (k-1) (selected (Brel P) w π) (charge q (minMissMass (Brel P) w) (uDeg P w)) +
    slotSum (k-1) (selected (Arel P) w τ) (charge q (minMissMass (Arel P) w) (zDeg P w)) -
    2*(3*q*(1/2-q))) ≤ _ at h
  simp only [avg_sub, avg_add, avg_const hw, a, b] at h
  have bound : density P w ≤ middleMass P w -
      ((∑ i, w i * FSep q (yDeg P w i) (uDeg P w i)) +
       ∑ i, w i * FSep q (xDeg P w i) (zDeg P w i)) := by
    refine m.trans (sub_le_sub_left (le_trans ?_ h) _)
    change (∑ i, w i * FSep q (minMissMass (Brel P) w i) (uDeg P w i)) +
      (∑ i, w i * FSep q (minMissMass (Arel P) w i) (zDeg P w i)) ≤ _
    linarith only
  have ea : ∑ i, w i * uDeg P w i = ∑ i, w i * vDeg P w i := mass_balance (Arel P) w
  have eb : ∑ i, w i * pDeg P w i = ∑ i, w i * zDeg P w i := mass_balance (Brel P) w
  have bal : ∑ i, w i * (0.42 * (uDeg P w i + zDeg P w i - vDeg P w i - pDeg P w i)) = 0 := by
    simp only [mul_left_comm (w _) (0.42 : ℝ), ← mul_sum, mul_sub, mul_add,
      sum_sub_distrib, sum_add_distrib, ea, eb]
    ring
  have constant : ∑ i, w i * (1-3*q+3*q^2) = rho k := by
    rw [← sum_mul, hs, one_mul, rho_as_q]
  have exp (i) : w i * Rfun q (uDeg P w i) (vDeg P w i) (pDeg P w i) (zDeg P w i) =
      w i * (1-3*q+3*q^2) - w i * (1-vDeg P w i) * (1-pDeg P w i) +
      w i * FSep q (yDeg P w i) (uDeg P w i) + w i * FSep q (xDeg P w i) (zDeg P w i) +
      w i * (0.42 * (uDeg P w i + zDeg P w i - vDeg P w i - pDeg P w i)) := by
    unfold Rfun xDeg yDeg
    ring
  simp only [exp, sum_add_distrib, sum_sub_distrib, bal, constant]
  unfold middleMass at bound
  linarith only [bound]

/-! ## Full link constraints and the two small degrees -/

def Dfun (b : ℝ) := 3*b/4 - 3*b^2/16

def outerCap (q b : ℝ) := min (1-b) ((1-q)*(1-b/2)^2)

/-- Eliminate the three links using their upper bounds, keeping both outer caps. -/
structure LinkConstraints (q u v p z : ℝ) : Prop where
  qpos : 0 < q
  qle : q ≤ 1/4
  hx : 0 < min u v
  hy : 0 < min p z
  hu : u ≤ 1
  hv : v ≤ 1
  hp : p ≤ 1
  hz : z ≤ 1
  link : 3*(1-3*q+3*q^2) ≤ outerCap q u + (1-v)*(1-p) + outerCap q z

theorem LinkConstraints.reverse (h : LinkConstraints q u v p z) :
    LinkConstraints q z p v u := by
  refine ⟨h.qpos, h.qle, min_comm z p ▸ h.hy, min_comm v u ▸ h.hx,
    h.hz, h.hp, h.hv, h.hu, ?_⟩
  linarith only [h.link]

theorem link_constraints (hk : 5 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) (i : Ω)
    (hl : 3 * rho k ≤ L1 P w i + L2 P w i + L3 P w i) :
    LinkConstraints (1 / ((k - 1 : ℕ) : ℝ))
      (uDeg P w i) (vDeg P w i) (pDeg P w i) (zDeg P w i) := by
  have hk' : 2 ≤ k := by omega
  have hw' := fun j => (hw j).le
  have deg (D : Ω → Prop) [DecidablePred D] : 1 - (∑ j, if D j then w j else 0) ≤ 1 :=
    sub_le_self _ (sum_nonneg fun j _ => ite_nonneg (hw' j) le_rfl)
  rw [rho_as_q] at hl
  exact ⟨(q_range hk).1, (q_range hk).2, xDeg_pos (twoLayer_loopless hb hk') hw' hs (hw i),
    yDeg_pos (twoLayer_loopless hb hk') hw' hs (hw i), deg (Arel P i),
    deg (fun j => Arel P j i), deg (Brel P i), deg (fun j => Brel P j i),
    hl.trans (add_le_add (add_le_add
      (le_min (L1_le_one_sub_u P hw' hs i) (outer_link_L1_bound hk' hb hw' hs i))
      (L2_le P hw' i))
      (le_min (L3_le_one_sub_z P hw' hs i) (outer_link_L3_bound hk' hb hw' hs i)))⟩

private theorem D_mono (h : x ≤ y) (hy : y ≤ 1) : Dfun x ≤ Dfun y := by
  unfold Dfun
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4-x-y by linarith)]

private theorem cap_le (hq : q ≤ 1/4) (hb : 0 ≤ x) (hx : x ≤ 1) :
    outerCap q x ≤ 1-q-Dfun x := by
  apply (min_le_right _ _).trans
  have h : 0 ≤ x-x^2/4 := by
    linarith only [mul_nonneg hb (show 0 ≤ 4-x by linarith)]
  unfold Dfun
  linarith only [mul_nonneg (sub_nonneg.mpr hq) h]

theorem link2_bound (h : LinkConstraints q u v p z) :
    Dfun u + Dfun z + v + p - v*p ≤ 7*q-9*q^2 ∧ 7*q-9*q^2 ≤ 19/16 := by
  constructor
  · linarith only [h.link, cap_le h.qle (le_trans h.hx.le (min_le_left ..)) h.hu,
      cap_le h.qle (le_trans h.hy.le (min_le_right ..)) h.hz]
  linarith only [mul_nonneg (sub_nonneg.mpr h.qle)
    (show 0 ≤ 7-9*(1/4+q) by linarith [h.qle])]

private theorem middle_le (h : LinkConstraints q u v p z) :
    (1-v)*(1-p) ≤ (1-min u v)*(1-min p z) :=
  mul_le_mul (sub_le_sub_left (min_le_right ..) _) (sub_le_sub_left (min_le_left ..) _)
    (sub_nonneg.mpr h.hp) (sub_nonneg.mpr ((min_le_right ..).trans h.hv))

private theorem small_aux (hxy : 0 ≤ x+y) (hx : x ≤ 1) (hy : y ≤ 1)
    (h : Dfun x + Dfun y + x + y - x*y ≤ 19/16) :
    x+y < 0.81 ∧ x*y < 0.165 := by
  unfold Dfun at h
  have hd : 7*(x+y)/4-11*(x+y)^2/32 ≤ 19/16 := by
    linarith only [h, sq_nonneg (x-y)]
  have hd' : x+y < 0.81 := by
    by_contra! he
    linarith only [hd, mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 7/4-11*(x+y+0.81)/32 by linarith)]
  refine ⟨hd', ?_⟩
  linarith only [sq_nonneg (x-y), mul_nonneg (sub_nonneg.mpr hd'.le)
      (show 0 ≤ 0.81+(x+y) by linarith)]

theorem small_degrees_bound (h : LinkConstraints q u v p z) :
    min u v + min p z < 0.81 ∧ min u v * min p z < 0.165 := by
  apply small_aux (add_nonneg h.hx.le h.hy.le) ((min_le_left ..).trans h.hu) ((min_le_right ..).trans h.hz)
  linarith only [(link2_bound h).1.trans (link2_bound h).2, middle_le h,
    D_mono (min_le_left u v) h.hu, D_mono (min_le_right p z) h.hz]

/-! ## Positivity of the endpoint coefficients -/

/-- Use the linear cap on the first link and the quadratic cap on the third. -/
private theorem mixed_link (h : LinkConstraints q u v p z) :
    9/16 ≤ 1-u + (1-v)*(1-p) - Dfun (min p z) := by
  have hq : 9/16 ≤ 3*(1-3*q+3*q^2) - (1-q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h.qle)
      (show 0 ≤ 8-9*(1/4+q) by linarith [h.qle])]
  have hu : outerCap q u ≤ 1-u := min_le_left ..
  linarith only [hq, hu, h.link, D_mono (min_le_right p z) h.hz,
    cap_le h.qle (le_trans h.hy.le (min_le_right ..)) h.hz]

private theorem P_pos_aux (hq : q ≤ 1/4) (hy : 0 < y) (hd : x+y < 0.81)
    (hm : 9/16 ≤ 1-u + (1-x)*(1-y) - Dfun y) : 0 < Pfun q u x y := by
  unfold Dfun at hm
  have bound : u+x-1 ≤ 0.47-1.265*y := by
    linarith only [hm, mul_nonneg hy.le (sub_nonneg.mpr hd.le), sq_nonneg (y-0.2)]
  have h1 : y*(u+x-1) < 0.045 := by
    linarith only [mul_le_mul_of_nonneg_left bound hy.le, sq_nonneg (2*1.265*y-0.47)]
  have h2 : 0.045 ≤ 4*(1/2-q)*(0.42-1.5*q) := by
    linarith only [hq, sq_nonneg (q-1/4)]
  unfold Pfun
  linarith only [h1, h2]

theorem Pfun_pos (h : LinkConstraints q u v p z) : 0 < Pfun q u (min u v) (min p z) :=
  P_pos_aux h.qle h.hy (small_degrees_bound h).1 (by
    linarith only [mixed_link h, middle_le h])

private theorem R0_control (hq : q ≤ 1/4) (hx : 0 < x) (hy : 0 < y)
    (hxy : x*y < 0.165) :
    0 ≤ R0fun q x y ∧ (R0fun q x y = 0 → x = q ∧ y = q) := by
  have ht : 0 < 1/2-q := by linarith
  have hc : 0 < (3*(1/2-q)^2-x*y)/(4*(1/2-q)) := by
    apply div_pos _ (by positivity)
    linarith only [hxy, hq, sq_nonneg (q-1/4)]
  have a := div_nonneg (sq_nonneg (x-q)) hx.le
  have b := div_nonneg (sq_nonneg (y-q)) hy.le
  refine ⟨mul_nonneg hc.le (add_nonneg a b), fun he => ?_⟩
  have e := (mul_eq_zero.mp he).resolve_left hc.ne'
  have ex : (x-q)^2/x = 0 := by linarith only [e, a, b]
  have ey : (y-q)^2/y = 0 := by linarith only [e, a, b]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ex).resolve_right hx.ne')),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp ey).resolve_right hy.ne'))⟩

/-! ## Strict bounds in the two exceptional cases -/

/-- When both middle degrees are large, bound the product directly using
(1-v)(1-p) ≤ 0.42 min(1-v,1-p), avoiding a square root. -/
private theorem both_large_aux (hx : 0 < x) (hy : 0 < y) (hd : x+y < 0.81)
    (hv : 0.58 < v) (hp : 0.58 < p) (hv' : v ≤ 1) (hp' : p ≤ 1)
    (hm : Dfun x + Dfun y + v+p-v*p ≤ 19/16) :
    0 < DeltaFun x y v p := by
  have hE : (1-v)*(1-p) ≤ 0.42^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have hD : Dfun (x+y) ≤ 3/16+(1-v)*(1-p) := by
    unfold Dfun at *
    linarith only [hm, mul_pos hx hy]
  have h57 : x+y < 0.57 := by
    by_contra! h
    have m := D_mono h (show x+y ≤ 1 by linarith)
    unfold Dfun at m hD
    linarith only [m, hD, hE]
  have hl : 0.58*(x+y-0.27) ≤ (1-v)*(1-p) := by
    rcases le_total (x+y) 0.27 with e | e
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr e))
        (mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hp'))
    unfold Dfun at hD
    linarith only [hD, mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ 0.75-0.1875*(0.27+(x+y))-0.58 by linarith)]
  have prod : (0.58-v)*(0.58-p) ≤ 0.42^2-(1-v)*(1-p) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hp'),
      mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hv')]
  unfold DeltaFun
  linarith only [hl, prod, mul_pos hx hy]

private theorem both_large (h : LinkConstraints q u v p z) (hv : 0.58 < v) (hp : 0.58 < p) :
    0 < DeltaFun (min u v) (min p z) v p :=
  both_large_aux h.hx h.hy (small_degrees_bound h).1 hv hp h.hv h.hp (by
    linarith only [(link2_bound h).1.trans (link2_bound h).2,
      D_mono (min_le_left u v) h.hu, D_mono (min_le_right p z) h.hz])

/-- The large-minimum estimate, with the tangent bound multiplied through by e. -/
private theorem large_p (he : 0 ≤ x) (he' : x ≤ 0.42) (hy : 0 < y) (hy' : y < 0.23)
    (hm : 9/16 ≤ x+x*(1-p)-Dfun y) :
    p-y ≤ 2.68*(0.25-y-(0.42-x)) := by
  have hD : 1.68*x*y ≤ Dfun y := by
    unfold Dfun
    linarith only [mul_nonneg (show 0 ≤ 0.75-3*y/16-1.68*x by linarith) hy.le]
  have tan : 2*x-9/16 < 2.68*x*(x-0.17) := by
    linarith only [he', sq_nonneg (x-0.42)]
  by_contra! hh
  linarith only [hm, hD, tan, mul_le_mul_of_nonneg_left hh.le he]

private theorem large_delta (hx : 0.58 < x) (hxv : x ≤ v)
    (hy : 0 < y) (hd : x+y < 0.81) (hp : p ≤ 0.58)
    (hm : 9/16 ≤ (1-x)+(1-x)*(1-p)-Dfun y) :
    -DeltaFun x y v p ≤ 0.67*(0.25-y)^2 := by
  have he : 0 ≤ 1-x := by linarith
  have hp' := large_p he (by linarith) hy (by linarith) hm
  unfold DeltaFun
  linarith only [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hx.le),
    mul_nonneg (sub_nonneg.mpr hxv) (sub_nonneg.mpr hp),
    sq_nonneg (2*(x-0.58)-(0.25-y))]

private theorem large_R0 (hq : q ≤ 1/4) (hx : 0.58 < x)
    (hy : 0 < y) (hd : x+y < 0.81) :
    0.67*(0.25-y)^2 < R0fun q x y := by
  have hx' : 0 < x := by linarith
  have h25 : 0 < 0.25-y := by linarith
  have ht : 0 < 1/2-q := by linarith
  have hc : (0.25-y)/2 ≤ (3*(1/2-q)^2-x*y)/(4*(1/2-q)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*(1/2-q))).mpr
    linarith only [mul_le_mul_of_nonneg_right hd.le hy.le, sq_nonneg (y-0.155),
      mul_nonneg (sub_nonneg.mpr hq)
        (show 0 ≤ 3*(1/2-q+1/4)-2*(0.25-y) by linarith)]
  let V := (x-q)^2/x + (y-q)^2/y
  have cs : (x-y)^2 ≤ (x+y)*V := by
    have e : (x+y)*V - (x-y)^2 = (y*(x-q)+x*(y-q))^2/(x*y) := by
      unfold V
      field_simp
      ring
    exact sub_nonneg.mp (e.symm ▸ (by positivity :
      0 ≤ (y*(x-q)+x*(y-q))^2/(x*y)))
  have hdif : 1.32*(0.25-y) ≤ (x-y)^2 := by
    linarith only [sq_nonneg (x-y-0.66), hx]
  have hV : 1.5*(0.25-y) ≤ V := by
    by_contra! he
    linarith only [cs, hdif, mul_lt_mul_of_pos_left he (add_pos hx' hy),
      mul_lt_mul_of_pos_right hd h25, h25]
  apply lt_of_lt_of_le _ (mul_le_mul hc hV (by positivity) (by
    exact le_trans (by positivity) hc))
  linarith only [sq_pos_of_pos h25]

private theorem large_minimum (h : LinkConstraints q u v p z)
    (hx : 0.58 < min u v) (hp : p ≤ 0.58) :
    0 < R0fun q (min u v) (min p z) + DeltaFun (min u v) (min p z) v p := by
  have hd := (small_degrees_bound h).1
  have m := large_delta hx (min_le_right u v) h.hy hd hp (by
    linarith only [mixed_link h, min_le_left u v,
      mul_le_mul_of_nonneg_right (min_le_right u v) (sub_nonneg.mpr h.hp)])
  linarith only [m, large_R0 h.qle hx h.hy hd]

/-! ## The pointwise estimate and its equality case -/

private theorem regular_delta (hq : q ≤ 1/4) (hx : x ≤ 0.58) (hxv : x ≤ v)
    (hyp : y ≤ p) (hp : p ≤ 0.58) :
    0 ≤ DeltaFun x y v p ∧ (x = q → y = q → DeltaFun x y v p = 0 → v = q ∧ p = q) := by
  have a := mul_nonneg (sub_nonneg.mpr hxv) (sub_nonneg.mpr hp)
  have b := mul_nonneg (sub_nonneg.mpr hyp) (sub_nonneg.mpr hx)
  unfold DeltaFun
  refine ⟨by linarith only [a, b], ?_⟩
  intro ex ey he
  subst y q
  have h : 0 < 0.58-x := by linarith
  have ep : p = x := by
    by_contra hn
    linarith only [he, a, mul_pos (sub_pos.mpr (lt_of_le_of_ne hyp (Ne.symm hn))) h]
  subst p
  refine ⟨?_, rfl⟩
  by_contra hn
  linarith only [he, mul_pos (sub_pos.mpr (lt_of_le_of_ne hxv (Ne.symm hn))) h]

private theorem base_regular (h : LinkConstraints q u v p z) (hp : p ≤ 0.58) :
    let x := min u v
    let y := min p z
    0 ≤ R0fun q x y + DeltaFun x y v p ∧
      (R0fun q x y + DeltaFun x y v p = 0 → x = q ∧ y = q ∧ v = q ∧ p = q) := by
  rcases lt_or_ge 0.58 (min u v) with hx | hx
  · have hpos := large_minimum h hx hp
    exact ⟨hpos.le, fun e => (hpos.ne' e).elim⟩
  have a := R0_control h.qle h.hx h.hy (small_degrees_bound h).2
  have b := regular_delta h.qle hx (min_le_right u v) (min_le_left p z) hp
  refine ⟨add_nonneg a.1 b.1, fun e => ?_⟩
  obtain ⟨ex, ey⟩ := a.2 (by linarith only [a.1, b.1, e])
  exact ⟨ex, ey, b.2 ex ey (by linarith only [a.1, b.1, e])⟩

private theorem base_control (h : LinkConstraints q u v p z) :
    let x := min u v
    let y := min p z
    0 ≤ R0fun q x y + DeltaFun x y v p ∧
      (R0fun q x y + DeltaFun x y v p = 0 → x = q ∧ y = q ∧ v = q ∧ p = q) := by
  rcases le_or_gt p 0.58 with hp | hp
  · exact base_regular h hp
  rcases le_or_gt v 0.58 with hv | hv
  · have e (x y : ℝ) : R0fun q y x + DeltaFun y x p v =
        R0fun q x y + DeltaFun x y v p := by
      unfold R0fun DeltaFun
      ring
    have b := base_regular h.reverse hv
    simp only [min_comm z p, min_comm v u, e] at b
    refine ⟨b.1, fun he => ?_⟩
    obtain ⟨ey, ex, ep, ev⟩ := b.2 he
    exact ⟨ex, ey, ev, ep⟩
  have a := R0_control h.qle h.hx h.hy (small_degrees_bound h).2
  have b := add_pos_of_nonneg_of_pos a.1 (both_large h hv hp)
  exact ⟨b.le, fun e => (b.ne' e).elim⟩

theorem pointwise_R_nonneg_and_eq (h : LinkConstraints q u v p z) :
    0 ≤ Rfun q u v p z ∧ (Rfun q u v p z = 0 ↔ u = q ∧ v = q ∧ p = q ∧ z = q) := by
  rw [Rfun_expand h.qle h.hx h.hy]
  have a := Pfun_pos h
  have b := Pfun_pos h.reverse
  rw [min_comm z p, min_comm v u] at b
  have c := base_control h
  have ha := mul_nonneg (sub_nonneg.mpr (min_le_left u v)) a.le
  have hb := mul_nonneg (sub_nonneg.mpr (min_le_right p z)) b.le
  have ht : 0 < 4*(1/2-q) := by linarith [h.qle]
  have d := div_nonneg (add_nonneg ha hb) ht.le
  refine ⟨add_nonneg c.1 d, ?_, ?_⟩
  · intro he
    obtain ⟨ex, ey, ev, ep⟩ := c.2 (by linarith only [c.1, d, he])
    have ed := (add_eq_zero_iff_of_nonneg c.1 d).mp he
    have ez := (div_eq_zero_iff.mp ed.2).resolve_right ht.ne'
    obtain ⟨ea, eb⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp ez
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_right a.ne')).trans ex,
      ev, ep, (sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_right b.ne')).trans ey⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  simp [R0fun, DeltaFun]

/-! ## The weighted upper bound and rigidity of the degrees -/

private theorem gap_at_max (hk : 5 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (hl : ∀ i, 3*rho k ≤ L1 P w i + L2 P w i + L3 P w i) :
    density P w ≤ rho k ∧ (density P w = rho k →
      ∀ i, let q := 1 / ((k - 1 : ℕ) : ℝ)
        uDeg P w i = q ∧ vDeg P w i = q ∧ pDeg P w i = q ∧ zDeg P w i = q) := by
  let q := 1 / ((k - 1 : ℕ) : ℝ)
  let R := fun i => Rfun q (uDeg P w i) (vDeg P w i) (pDeg P w i) (zDeg P w i)
  have pt (i) := pointwise_R_nonneg_and_eq (link_constraints hk hb hw hs i (hl i))
  have nn (i) (_ : i ∈ univ) : 0 ≤ w i * R i := mul_nonneg (hw i).le (pt i).1
  have bound : ∑ i, w i * R i ≤ rho k - density P w := density_gap_ge_exp_R hk hb hw hs
  refine ⟨sub_nonneg.mp ((sum_nonneg nn).trans bound), fun he i => (pt i).2.mp ?_⟩
  have le := (single_le_sum nn (mem_univ i)).trans bound
  rw [he, sub_self] at le
  exact (mul_eq_zero.mp (le.antisymm (nn i (mem_univ i)))).resolve_left (hw i).ne'

/-- The upper bound also allows zero weights. Recompute the projections
on the support of a maximizer before applying the link constraints. -/
theorem five_plus_upper (hk : 5 ≤ k) (hb : IsStarBad k P)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : density P w ≤ rho k := by
  by_contra! h
  obtain ⟨S, hS, w', hw', hs', hb', hd, hl⟩ :=
    exists_pos_support_maximizer (by omega) hb hw hs
  have lt := h.trans_le hd
  apply lt.not_ge
  exact (gap_at_max hk hb' hw' hs' (fun i => by rw [hl i]; linarith only [lt])).1

/-- At positive-weight equality every color survives, so use the original
simplex and the original projections. -/
theorem five_plus_equality_degrees (hk : 5 ≤ k) (hb : IsStarBad k P)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1) (he : density P w = rho k) :
    ∀ i, let q := 1 / ((k - 1 : ℕ) : ℝ)
      uDeg P w i = q ∧ vDeg P w i = q ∧ pDeg P w i = q ∧ zDeg P w i = q := by
  have hm : IsMaxOn (density P) (probabilitySimplex Ω) w :=
    isMaxOn_iff.mpr fun _ hv => (five_plus_upper hk hb hv.1 hv.2).trans_eq he.symm
  exact (gap_at_max hk hb hw hs (fun i => by rw [link_eq_of_isMaxOn hw hs hm i, he])).2 he

end UniformStars
