import PaletteWeights
import Mathlib.Tactic.Linarith

/-!
Uniform weights give the upper comparison. In the opposite direction,
replace each color by floor(n*w)+1 copies. This loses nothing in the
numerator after scaling by n³, and the denominator is at most (n+|C|)³.
-/
namespace Jewel

noncomputable section
open Finset
variable {C : Type} [Fintype C]

abbrev CopiesOf (k : C → ℕ) := Σ a, Fin (k a)

def clone (T : Rel C) (k : C → ℕ) : Rel (CopiesOf k) :=
  fun a b c => T a.1 b.1 c.1

/-- Unweighted blowups with at least one copy of every color. -/
def blowups (T : Rel C) : Set ℝ :=
  {d | ∃ k : C → ℕ, (∀ i, 0 < k i) ∧ den (clone T k) = d}

theorem blowups_nonempty (T : Rel C) : (blowups T).Nonempty :=
  ⟨_,fun _ => 1,fun _ => Nat.zero_lt_one,rfl⟩

theorem copies_pos [Nonempty C] {k : C → ℕ} (hk : ∀ i, 0 < k i) :
    0 < Fintype.card (CopiesOf k) := by
  obtain ⟨i⟩ := ‹Nonempty C›
  exact Fintype.card_pos_iff.mpr ⟨⟨i,0,hk i⟩⟩

theorem blowups_subset_spectrum {V : Type} {F : Rel V} {T : Rel C} [Nonempty C]
    (bad : ¬ Good F T) : blowups T ⊆ spectrum F := by
  rintro _ ⟨k,hk,rfl⟩
  refine ⟨CopiesOf k, inferInstance, clone T k, copies_pos hk, ?_, rfl⟩
  exact fun g => bad (transfer g Sigma.fst (fun _ _ _ e => e))

theorem clone_card (k : C → ℕ) :
    (Fintype.card (CopiesOf k) : ℝ) = ∑ a, (k a : ℝ) := by
  simp [CopiesOf, Fintype.card_sigma]

theorem clone_count (T : Rel C) (k : C → ℕ) :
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
    {u : ℝ} (hu : u ∈ upperBounds (blowups T))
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
  have mem : den (clone T k) ∈ blowups T := ⟨k,fun i => Nat.succ_pos _,rfl⟩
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

/-- Upper bounds for unweighted blowups also bound every real weighting
of the original palette, even when some weights vanish. -/
theorem clone_upper {T : Rel C} {u : ℝ} (hu : u ∈ upperBounds (blowups T))
    {w : C → ℝ} (hw : probability w) : weighted T w ≤ u := by
  let m : ℝ := Fintype.card C
  let K : ℝ := 3*m + 3*m^2 + m^3
  have hm : 0 ≤ m := by unfold m; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have un := (approx_upper hw hu 1 (by norm_num)).1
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
    _ ≤ ((n:ℝ)+m)^3 * u := (approx_upper hw hu n hp).2
    _ ≤ ((n:ℝ)^3 + (n:ℝ)^2*K)*u := mul_le_mul_of_nonneg_right bd un
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left step.le (sq_nonneg (n:ℝ))]

end
end Jewel
