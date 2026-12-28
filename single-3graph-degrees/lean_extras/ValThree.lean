import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.AlgebraicClosure

/-! The normalized additive valuation on the algebraic closure of ℚ₃,
and its pullback to the algebraic reals. -/

noncomputable section
namespace Jewel.ThreeAdic
open scoped NNReal
local notation "L" => PadicAlgCl 3

private lemma log_norm_base (x : ℚ_[3]) :
    -Real.logb 3 ‖algebraMap ℚ_[3] L x‖ = (x.valuation : ℝ) := by
  rw [PadicAlgCl.norm_extends]
  by_cases hx : x = 0
  · simp [hx]
  rw [Padic.norm_eq_zpow_neg_valuation hx, Real.logb, Real.log_zpow]
  norm_num
  rw [neg_div, neg_neg, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3)))]

/-- The algebraicity relation gives an integral power whose norm comes from ℚ₃. -/
private lemma rational_log (x : L) : ∃ q : ℚ, (q : ℝ) = -Real.logb 3 ‖x‖ := by
  obtain ⟨n, r, hn, _, he⟩ :=
    (PadicAlgCl.valued 3).v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[3]) x)
  have h : ‖x‖ ^ n = ‖algebraMap ℚ_[3] L r‖ := by
    simpa only [NNReal.coe_pow, PadicAlgCl.valuation_coe] using congrArg NNReal.toReal he
  refine ⟨(r.valuation : ℚ) / n, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← log_norm_base r, ← h, Real.logb_pow]
  field_simp

private def ord (x : L) : ℚ := (rational_log x).choose

private lemma ord_cast (x : L) : (ord x : ℝ) = -Real.logb 3 ‖x‖ :=
  (rational_log x).choose_spec

private def value (x : L) : WithTop ℚ :=
  open Classical in if x = 0 then ⊤ else ↑(ord x)

private lemma value_ne {x : L} (hx : x ≠ 0) : value x = ↑(ord x) := by
  simp [value, hx]

private lemma value_add (x y : L) : min (value x) (value y) ≤ value (x + y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hs : x + y = 0
  · simp [hs, value]
  rw [value_ne hx, value_ne hy, value_ne hs, min_le_iff,
    WithTop.coe_le_coe, WithTop.coe_le_coe]
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (norm_pos_iff.mpr hs)
    (PadicAlgCl.isNonarchimedean 3 x y)
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · right
    rw [max_eq_right hxy] at h
    rw [← Rat.cast_le (K := ℝ), ord_cast, ord_cast, neg_le_neg_iff]
    exact h
  · left
    rw [max_eq_left hyx] at h
    rw [← Rat.cast_le (K := ℝ), ord_cast, ord_cast, neg_le_neg_iff]
    exact h

private lemma value_mul (x y : L) : value (x * y) = value x + value y := by
  by_cases hx : x = 0
  · simp [hx, value]
  by_cases hy : y = 0
  · simp [hy, value]
  rw [value_ne (mul_ne_zero hx hy), value_ne hx, value_ne hy, ← WithTop.coe_add]
  apply congrArg (WithTop.some : ℚ → WithTop ℚ)
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add, ord_cast, ord_cast, ord_cast, norm_mul,
    Real.logb_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_add]

def valuation : AddValuation L (WithTop ℚ) :=
  AddValuation.of value (by simp [value]) (by
    have h : ord 1 = 0 := by
      apply Rat.cast_injective (α := ℝ)
      simp [ord_cast]
    simp [value, h]) value_add value_mul

lemma valuation_base {x : ℚ_[3]} (hx : x ≠ 0) :
    valuation (algebraMap ℚ_[3] L x) = ↑(x.valuation : ℚ) := by
  change value _ = _
  rw [value_ne (map_ne_zero_iff _ (algebraMap ℚ_[3] L).injective |>.mpr hx)]
  congr 1
  apply Rat.cast_injective (α := ℝ)
  rw [ord_cast, log_norm_base, Rat.cast_intCast]

abbrev AlgReal := ↥(algebraicClosure ℚ ℝ)

def embedding : AlgReal →ₐ[ℚ] L := IsAlgClosed.lift

def v : AddValuation AlgReal (WithTop ℚ) := valuation.comap embedding.toRingHom

lemma v_rat {x : ℚ} (hx : x ≠ 0) : v (x : AlgReal) = ↑(padicValRat 3 x : ℚ) := by
  change valuation (embedding _) = _
  rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[3] L), valuation_base (by exact_mod_cast hx),
    Padic.valuation_ratCast]

lemma v_three : v 3 = ↑(1 : ℚ) := by
  change valuation (embedding 3) = _
  rw [map_ofNat, ← map_ofNat (algebraMap ℚ_[3] L) 3, valuation_base (by norm_num)]
  norm_num [Padic.valuation_ofNat]

lemma v_four : v 4 = ↑(0 : ℚ) := by
  change valuation (embedding 4) = _
  rw [map_ofNat, ← map_ofNat (algebraMap ℚ_[3] L) 4, valuation_base (by norm_num)]
  norm_num [Padic.valuation_ofNat]

end Jewel.ThreeAdic
