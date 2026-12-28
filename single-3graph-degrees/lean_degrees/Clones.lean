import Density
import CubicPalette

/-!
Uniform weights give the upper comparison. In the opposite direction,
replace each color by floor(n*w)+1 copies. This loses nothing in the
numerator after scaling by n³, and the denominator is at most (n+|C|)³.
-/
namespace Jewel

noncomputable section
open Finset Cubic
variable {V C : Type} {F : Rel V} [Fintype C]

theorem uniform_inclusion (F : Rel V) : spectrum F ⊆ weightedSpectrum F := by
  classical
  rintro x ⟨D, inst, T, hD, hn, rfl⟩
  have hp : (0:ℝ) < Fintype.card D := by exact_mod_cast hD
  refine ⟨D, inst, T, fun _ => 1/(Fintype.card D:ℝ), ⟨fun _ => by positivity, ?_⟩, hn, ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  unfold weighted den count
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  split <;> ring

private abbrev CopiesOf (k : C → ℕ) := Σ a, Fin (k a)

private def clone (T : Rel C) (k : C → ℕ) : Rel (CopiesOf k) :=
  fun a b c => T a.1 b.1 c.1

private theorem clone_card (k : C → ℕ) :
    (Fintype.card (CopiesOf k) : ℝ) = ∑ a, (k a : ℝ) := by
  simp [CopiesOf, Fintype.card_sigma]

private theorem clone_count (T : Rel C) (k : C → ℕ) :
    count (clone T k) = weighted T (fun a => k a) := by
  classical
  have lift (f : C → ℝ) : (∑ x : CopiesOf k, f x.1) = ∑ x, k x * f x := by
    simp [CopiesOf, Fintype.sum_sigma]
  let val (a b c : C) : ℝ := if T a b c then 1 else 0
  change (∑ a : CopiesOf k, ∑ b : CopiesOf k, ∑ c : CopiesOf k, val a.1 b.1 c.1) = _
  unfold weighted
  rw [lift (fun a => ∑ b : CopiesOf k, ∑ c : CopiesOf k, val a b.1 c.1)]
  refine sum_congr rfl fun a _ => ?_
  rw [lift (fun b => ∑ c : CopiesOf k, val a b c.1), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [lift (val a b), mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  unfold val
  split <;> ring

private theorem clone_lower (T : Rel C) {w : C → ℝ} (hw : probability w)
    {n : ℕ} (hn : (0:ℝ) < n) {k : C → ℕ} (hk : ∀ a, n * w a ≤ (k a : ℝ)) :
    (n:ℝ)^3 * weighted T w ≤ count (clone T k) := by
  classical
  rw [clone_count]
  unfold weighted
  simp only [mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  split
  · rw [show (n:ℝ)^3 * (w a * w b * w c) =
        (n * w a) * (n * w b) * (n * w c) by ring]
    have h0 (i) := mul_nonneg hn.le (hw.1 i)
    exact mul_le_mul (mul_le_mul (hk a) (hk b) (h0 b) (by positivity))
      (hk c) (h0 c) (by positivity)
  · simp

private theorem approx_upper {w : C → ℝ} (hw : probability w) {T : Rel C}
    (hn : ¬ Good F T) {u : ℝ} (hu : u ∈ upperBounds (spectrum F))
    (n : ℕ) (hp : (0:ℝ) < n) :
    0 ≤ u ∧ (n:ℝ)^3 * weighted T w ≤ ((n:ℝ) + Fintype.card C)^3 * u := by
  classical
  let k : C → ℕ := fun i => ⌊(n:ℝ)*w i⌋₊ + 1
  have lo (i : C) : (n:ℝ)*w i ≤ k i := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((n:ℝ)*w i)).le
  have hi (i : C) : (k i:ℝ) ≤ n*w i + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hp.le (hw.1 i))) _
  have cardlo : (n:ℝ) ≤ Fintype.card (CopiesOf k) := by
    rw [clone_card]
    simpa only [← mul_sum, hw.2, mul_one] using
      (sum_le_sum (s := univ) (fun i _ => lo i))
  have cardhi : (Fintype.card (CopiesOf k) : ℝ) ≤ n + (Fintype.card C : ℝ) := by
    rw [clone_card]
    simpa only [sum_add_distrib, ← mul_sum, hw.2, mul_one, sum_const, card_univ, nsmul_eq_mul]
      using (sum_le_sum (s := univ) (fun i _ => hi i))
  have cp := lt_of_lt_of_le hp cardlo
  have mem : den (clone T k) ∈ spectrum F := by
    refine ⟨CopiesOf k, inferInstance, clone T k, by exact_mod_cast cp, ?_, rfl⟩
    exact fun h => hn (transfer h Sigma.fst (fun _ _ _ e => e))
  have cnt := (div_le_iff₀ (pow_pos cp 3)).mp (hu mem)
  have un : 0 ≤ u := by
    apply le_trans _ (hu mem)
    unfold den count
    refine div_nonneg ?_ (by positivity)
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> norm_num
  refine ⟨un, ?_⟩
  calc
    _ ≤ count (clone T k) := clone_lower T hw hp lo
    _ ≤ u * (Fintype.card (CopiesOf k) : ℝ)^3 := cnt
    _ ≤ u * ((n:ℝ) + Fintype.card C)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le cardhi 3) un
    _ = _ := mul_comm _ _

/-- Any upper bound valid for finite unweighted palettes also bounds all
    their probability-weighted versions, including irrational weights. -/
theorem clone_upper {u : ℝ} (hu : u ∈ upperBounds (spectrum F)) :
    u ∈ upperBounds (weightedSpectrum F) := by
  rintro x ⟨D, inst, T, w, hw, hn, rfl⟩
  let m : ℝ := Fintype.card D
  let K : ℝ := 3*m + 3*m^2 + m^3
  have hm : 0 ≤ m := by unfold m; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have un := (approx_upper hw hn hu 1 (by norm_num)).1
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn'⟩ := exists_nat_gt (1 + K*u/ε)
  have h1 : 1 < (n:ℝ) := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hn'
  have hp : 0 < (n:ℝ) := by linarith
  have step := (div_lt_iff₀ he).mp (show K*u/ε < (n:ℝ) by linarith)
  have bd : ((n:ℝ)+m)^3 ≤ (n:ℝ)^3 + (n:ℝ)^2*K := by
    have h2 : 0 ≤ (n:ℝ)^2 - n := by nlinarith
    have h3 : 0 ≤ (n:ℝ)^2 - 1 := by nlinarith
    unfold K
    linarith only [mul_nonneg (sq_nonneg m) h2, mul_nonneg (pow_nonneg hm 3) h3]
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  calc
    _ ≤ ((n:ℝ)+m)^3 * u := (approx_upper hw hn hu n hp).2
    _ ≤ ((n:ℝ)^3 + (n:ℝ)^2*K)*u := mul_le_mul_of_nonneg_right bd un
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left step.le (sq_nonneg (n:ℝ))]

theorem clone_eq (hP : ¬ Good F Cubic.P) (hF : Cubic.bothTrees F) :
    sSup (spectrum F) = sSup (Cubic.weightedSpectrum F) := by
  obtain ⟨⟨t,_,_,_,hm,he⟩,_⟩ := weighted_spectrum_cubic hP hF
  rw [he]
  have hs : (spectrum F).Nonempty := by
    refine ⟨den four, Fin 4, inferInstance, four, by simp, ?_, rfl⟩
    exact hP ∘ (good_four_iff F).mp
  have hu : scalar t ∈ upperBounds (spectrum F) :=
    fun _ hx => hm.2 (uniform_inclusion F hx)
  exact le_antisymm (csSup_le hs hu) (clone_upper (isLUB_csSup hs ⟨_,hu⟩).1 hm.1)

theorem clone_degree_three (hP : ¬ Good F Cubic.P) (hF : Cubic.bothTrees F) :
    (minpoly ℚ (sSup (spectrum F))).natDegree = 3 := by
  rw [clone_eq hP hF]
  exact (weighted_spectrum_cubic hP hF).2.2

end
end Jewel
