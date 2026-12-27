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
