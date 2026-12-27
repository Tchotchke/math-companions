module

public import Daisies.Defs
public import Daisies.Constructions
public import Daisies.Stability
public import Daisies.Intermediate
public import Daisies.Separation
public import Daisies.EqualityStability

/-!
# Projective planes, partite links and generalized daisies

Top-level unconditional theorem table for the paper. Every theorem,
lemma, and corollary below depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external
hypotheses and pure kernel proofs.
-/

@[expose] public section
namespace Daisies

/-- Theorem A: exact Turán and partite-link density in uniformity three for `t ≥ 32`. -/
theorem theorem_A {t : ℕ} (ht : 32 ≤ t) :
    (piLink t ≤ piDaisy 3 t ∧ piDaisy 3 t ≤ rhoStar t) ∧
    (Nonempty (ProjectivePlane (t - 1)) →
      piLink t = rhoStar t ∧ piDaisy 3 t = rhoStar t) ∧
    (IsPrimePow (t - 1) →
      piLink t = rhoStar t ∧ piDaisy 3 t = rhoStar t) := by
  have hup := theorem_A_upper ht
  have hplane : Nonempty (ProjectivePlane (t - 1)) →
      piLink t = rhoStar t ∧ piDaisy 3 t = rhoStar t := fun hp =>
    let hlo := plane_imp_piLink_ge_rhoStar (by omega) hp
    ⟨le_antisymm (hup.1.trans hup.2) hlo, le_antisymm hup.2 (hlo.trans hup.1)⟩
  refine ⟨hup, hplane, fun hpp => hplane (exists_projectivePlane_of_isPrimePow (by omega) hpp)⟩

/-- Theorem B: uniform `Θ(t⁻³)` separation in higher uniformities for `t ≥ 32` and `r ≥ 4`. -/
theorem theorem_B {t r : ℕ} (ht : 32 ≤ t) (hr : 4 ≤ r) :
    (rhoStar t - piDaisy r t ≥ 1 / 10^10 * (1 / (t : ℝ)^3)) ∧
    (IsPrimePow (t - 1) →
      1 / 10^10 * (1 / (t : ℝ)^3) ≤ piDaisy 3 t - piDaisy r t ∧
      piDaisy 3 t - piDaisy r t = rhoStar t - piDaisy r t ∧
      rhoStar t - piDaisy r t < 3 / ((t - 1 : ℕ) : ℝ)^3) :=
  ⟨theorem_B_lower ht hr, fun hp => theorem_B_prime_power ht hr hp⟩

/-- Theorem C: projective-plane equivalence for positive codegree (`t ≥ 3`) and
ordinary/partite-link density (`t ≥ 32`), with strict Bruck–Ryser inequalities at
`t = 7` (`q = 6`) and `t = 34` (`q = 33`). -/
theorem theorem_C {t : ℕ} (ht : 3 ≤ t) :
    (gammaPlus 3 t = cStar t ↔ Nonempty (ProjectivePlane (t - 1))) ∧
    (32 ≤ t →
      (piDaisy 3 t = rhoStar t ↔ Nonempty (ProjectivePlane (t - 1))) ∧
      (piLink t = rhoStar t ↔ Nonempty (ProjectivePlane (t - 1)))) ∧
    gammaPlus 3 7 < 36 / 43 ∧
    (piLink 34 ≤ piDaisy 3 34 ∧ piDaisy 3 34 < 1089 / 1124) :=
  ⟨theorem_C_positive_codegree ht, fun h32 => theorem_C_ordinary_density h32,
    gammaPlus_seven_lt, piDaisy_34_lt⟩

/-- Corollary 1: finite equality classification in positive codegree for every `t ≥ 3`. -/
theorem corollary_1 {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} (ht : 3 ≤ t)
    {H : RGraph 3 V} (hne : H.edges.Nonempty) (hH : IsDaisyFree 3 t H)
    (hc : cStar t ≤ (minPosCodegree H : ℝ) / Fintype.card V) :
    IsBalancedPlaneBlowup (t - 1) H ∧ (sParam t ∣ Fintype.card V) ∧
      (minPosCodegree H : ℝ) / Fintype.card V = cStar t :=
  corollary_1_finite_equality ht hne hH hc

/-- Corollary 1 (biconditional): on any nonempty finite vertex set (`t ≥ 3`),
the `D_{3,t+1}`-free 3-graphs attaining Luo's positive codegree bound `c_*` are
precisely the balanced independent blow-ups of noncollinear triples of projective
planes of order `t - 1`. -/
theorem corollary_1_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {t : ℕ} (ht : 3 ≤ t) (H : RGraph 3 V) :
    (H.edges.Nonempty ∧ IsDaisyFree 3 t H ∧
      (minPosCodegree H : ℝ) / Fintype.card V = cStar t) ↔
    IsBalancedPlaneBlowup (t - 1) H := by
  constructor
  · rintro ⟨hne, hH, hc⟩
    exact (corollary_1 ht hne hH hc.ge).1
  · obtain ⟨q, rfl⟩ : ∃ q, t = q + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rintro ⟨P, f, hbal, rfl⟩
    classical
    let f' : V → Fin (sParam (q + 1)) := f
    let i0 : Fin (sParam (q + 1)) := ⟨0, Nat.succ_pos _⟩
    let b := classSize f' i0
    have hbal' : ∀ i j : Fin (sParam (q + 1)), classSize f' i = classSize f' j := hbal
    have hcard : Fintype.card V = sParam (q + 1) * b := by
      calc Fintype.card V
          = ∑ j, classSize f' j := (sum_classSize f').symm
        _ = ∑ _ : Fin (sParam (q + 1)), b :=
            Finset.sum_congr rfl fun j _ => hbal' j i0
        _ = sParam (q + 1) * b := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hb_pos : 0 < b := by
      have hV : 0 < Fintype.card V := Fintype.card_pos
      rw [hcard] at hV
      exact Nat.pos_of_mul_pos_left hV
    have hsurj : Function.Surjective f' := fun i => by
      have hi : 0 < (Finset.univ.filter fun x => f' x = i).card := by
        rw [← classSize, hbal' i i0]
        exact hb_pos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hi
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    have hne : (pullGraph (planeHypergraph (t := q + 1) P) f').edges.Nonempty := by
      obtain ⟨e, he⟩ := planeHypergraph_nonempty (t := q + 1) P
      obtain ⟨a, c, d, hac, had, hcd, rfl⟩ :=
        Finset.card_eq_three.mp ((planeHypergraph (t := q + 1) P).uniform e he)
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj c
      obtain ⟨z, rfl⟩ := hsurj d
      have hne' := (mem_planeHypergraph (t := q + 1) P).mp he
      exact ⟨{x, y, z}, (mem_plane_blowup P f' x y z).mpr ⟨⟨hac, had, hcd⟩, hne'.2⟩⟩
    have hfree : IsDaisyFree 3 (q + 1) (pullGraph (planeHypergraph (t := q + 1) P) f') :=
      pullGraph_daisyFree (by omega) (planeHypergraph_isDaisyFree (t := q + 1) P) f'
    have hcodeg : ∀ F : Finset V, F.card = 2 →
        0 < codegree (pullGraph (planeHypergraph (t := q + 1) P) f') F →
        codegree (pullGraph (planeHypergraph (t := q + 1) P) f') F = q^2 * b := by
      intro F hF hpos
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hF
      have hfx : f' x ≠ f' y := by
        obtain ⟨z, _, hz⟩ := codegree_pos_iff.mp hpos
        exact ((mem_plane_blowup P f' z x y).mp hz).1.2.2
      let U : Finset (Fin (sParam (q + 1))) :=
        Finset.univ.filter fun p => p ∉ ({f' x, f' y} : Finset (Fin (sParam (q + 1)))) ∧
          insert p ({f' x, f' y} : Finset (Fin (sParam (q + 1)))) ∈
            (planeHypergraph (t := q + 1) P).edges
      have hfilt : (Finset.univ.filter fun z : V => z ∉ ({x, y} : Finset V) ∧
          insert z ({x, y} : Finset V) ∈
            (pullGraph (planeHypergraph (t := q + 1) P) f').edges) =
          Finset.univ.filter fun z : V => f' z ∈ U := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, U,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨_, hz⟩
          have hm := (mem_plane_blowup P f' z x y).mp hz
          refine ⟨⟨hm.1.1, hm.1.2.1⟩, ?_⟩
          exact (mem_planeHypergraph (t := q + 1) P).mpr
            ⟨Finset.card_eq_three.mpr ⟨f' z, f' x, f' y, hm.1.1, hm.1.2.1, hm.1.2.2, rfl⟩, hm.2⟩
        · rintro ⟨⟨hzx, hzy⟩, hmem⟩
          have hm := (mem_planeHypergraph (t := q + 1) P).mp hmem
          refine ⟨⟨ne_of_apply_ne f' hzx, ne_of_apply_ne f' hzy⟩, ?_⟩
          exact (mem_plane_blowup P f' z x y).mpr ⟨⟨hzx, hzy, hfx⟩, hm.2⟩
      have hU : U.card = q^2 := by
        have hc := planeHypergraph_codegrees (t := q + 1) P
          ({f' x, f' y} : Finset (Fin (sParam (q + 1)))) (Finset.card_pair hfx)
        simpa only [codegree, Nat.add_sub_cancel] using hc
      calc codegree (pullGraph (planeHypergraph (t := q + 1) P) f') {x, y}
          = (Finset.univ.filter fun z : V => f' z ∈ U).card := by rw [codegree, hfilt]
        _ = ∑ p ∈ U, classSize f' p := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := f')
              (fun z hz => (Finset.mem_filter.mp hz).2)]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [classSize, ← Finset.card_eq_sum_ones]
            congr 1
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
        _ = ∑ _ ∈ U, b := Finset.sum_congr rfl fun p _ => hbal' p i0
        _ = q^2 * b := by rw [Finset.sum_const, smul_eq_mul, hU]
    have hmin : minPosCodegree (pullGraph (planeHypergraph (t := q + 1) P) f') = q^2 * b := by
      apply le_antisymm
      · obtain ⟨_, F, hF, hpos, _⟩ := positiveCodegrees_nonempty (by decide) hne
        exact (minPosCodegree_le hF hpos).trans_eq (hcodeg F hF hpos)
      · exact (le_minPosCodegree_iff (by decide) hne).mpr fun F hF hpos => (hcodeg F hF hpos).ge
    refine ⟨hne, hfree, ?_⟩
    rw [hmin, hcard]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    rw [cStar]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp

/-- Corollary 2: edit-distance stability for positive codegree (`t ≥ 3`) and
recursive ordinary density (`t ≥ 32`). -/
theorem corollary_2.{u} {t : ℕ} (ht : 3 ≤ t)
    (hp : Nonempty (ProjectivePlane (t - 1))) (η : ℝ) (hη : 0 < η) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : RGraph 3 V),
      N ≤ Fintype.card V → H.edges.Nonempty → IsDaisyFree 3 t H →
      cStar t - δ ≤ (minPosCodegree H : ℝ) / Fintype.card V →
      (minBlowupEditDist (t - 1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3) ∧
    (32 ≤ t → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (H : RGraph 3 V), N ≤ Fintype.card V → IsDaisyFree 3 t H →
      rhoStar t - δ ≤ (H.edges.card : ℝ) / (Fintype.card V).choose 3 →
      (minRecursiveEditDist (t - 1) H : ℝ) ≤ η * (Fintype.card V : ℝ)^3) :=
  corollary_2_edit_stability.{u} ht hp η hη

/-- Corollary 3: optimal linear stability for positive codegree (`t ≥ 3`) with
matching isolate-free cyclic-deletion sharpness. -/
theorem corollary_3 {t : ℕ} (ht : 3 ≤ t) (hp : Nonempty (ProjectivePlane (t - 1))) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), sParam t ≤ n → ∀ H : RGraph 3 (Fin n),
      H.edges.Nonempty → IsDaisyFree 3 t H →
      (minBlowupEditDist (t - 1) H : ℝ) ≤ C * (cStar t - (minPosCodegree H : ℝ) / n) * (n : ℝ)^3) ∧
    (∀ b : ℕ, 2 ≤ b →
      let n := sParam t * b
      ∃ H : RGraph 3 (Fin n), H.edges.Nonempty ∧ IsDaisyFree 3 t H ∧
        (∀ x, ∃ E ∈ H.edges, x ∈ E) ∧
        let ε := cStar t - (minPosCodegree H : ℝ) / n
        ε = cStar t / b ∧ 0 < ε ∧
          (minBlowupEditDist (t - 1) H : ℝ) =
            ((sParam t - 1 : ℕ) : ℝ) / (6 * (sParam t : ℝ)) * ε * (n : ℝ)^3) :=
  corollary_3_linear_stability ht hp

/-- Theorem D: intermediate quadratic and rational density bounds (`t ≥ 3, r ≥ 3`)
together with exact crossovers against Luo's bound `U(r, q)`. -/
theorem theorem_D {t r : ℕ} (ht : 3 ≤ t) (hr : 3 ≤ r) :
    piDaisy r t ≤ quadBound t ∧ quadBound t < ratBound t ∧
    ((∀ m, 3 ≤ m → m ≤ 15 → luoU 3 (m - 1) < quadBound m) ∧
     (∀ m, 16 ≤ m → quadBound m < luoU 3 (m - 1))) ∧
    ((∀ m s, 3 ≤ m → m ≤ 17 → 4 ≤ s → luoU s (m - 1) < quadBound m) ∧
     (∀ m s, 18 ≤ m → 4 ≤ s → quadBound m < luoU s (m - 1))) ∧
    ((∀ m, 3 ≤ m → m ≤ 16 → luoU 3 (m - 1) < ratBound m) ∧
     (∀ m, 17 ≤ m → ratBound m < luoU 3 (m - 1))) :=
  ⟨theorem_D_quadratic ht hr, quadBound_lt_ratBound ht,
    quadBound_crossover_r3, quadBound_crossover_r_ge_4, ratBound_crossover_r3⟩

end Daisies
