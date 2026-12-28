import ValThree
import Radical
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The radicals as algebraic reals, their normalized values, and recovery
of each preceding generator. -/

noncomputable section
namespace Jewel.ThreeAdic
open IntermediateField

lemma a_algebraic (h : ℕ) : IsAlgebraic ℚ (a h) := by
  induction h with
  | zero =>
    rw [a, ← mem_algebraicClosure_iff]
    exact zero_mem _
  | succ h ih =>
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [a_sq, ← mem_algebraicClosure_iff]
    let F := algebraicClosure ℚ ℝ
    exact F.div_mem (F.natCast_mem 4) (F.mul_mem (F.natCast_mem 27)
      (F.sub_mem F.one_mem (mem_algebraicClosure_iff.mpr ih)))

/-- A single ambient algebraic extension lets us use the same valuation at every level. -/
def x (h : ℕ) : AlgReal := ⟨a h, mem_algebraicClosure_iff.mpr (a_algebraic h)⟩

lemma x_zero : x 0 = 0 := by
  apply Subtype.ext
  exact show a 0 = 0 by rw [a]

lemma x_sq (h : ℕ) : x (h+1)^2 = 4 / (27 * (1 - x h)) := by
  apply (algebraicClosure ℚ ℝ).val.injective
  rw [map_pow, map_div₀, map_mul, map_sub, map_one, map_ofNat, map_ofNat]
  exact a_sq h

lemma x_identity (h : ℕ) : x (h+1)^2 * (27 * (1 - x h)) = 4 := by
  rw [x_sq, div_mul_cancel₀]
  apply mul_ne_zero (by norm_num)
  intro he
  have he' : (1 : ℝ) - a h = 0 := congrArg (fun z : AlgReal => (z : ℝ)) he
  linarith [(a_bounds h).2]

lemma recover (h : ℕ) : x h = 1 - 4 / (27 * x (h+1)^2) := by
  have he : (1 - x h) * (27 * x (h+1)^2) = 4 := by
    rw [← x_identity h]
    ring
  have hn : 27 * x (h+1)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    norm_num at he
  rw [← (eq_div_iff hn).mpr he, sub_sub_cancel]

def K (h : ℕ) : IntermediateField ℚ AlgReal := ℚ⟮x h⟯

lemma K_lift (h : ℕ) : IntermediateField.lift (F := algebraicClosure ℚ ℝ) (K h) = ℚ⟮a h⟯ :=
  lift_adjoin_simple ℚ (algebraicClosure ℚ ℝ) (x h)

lemma x_mem (h : ℕ) : x h ∈ K h := mem_adjoin_simple_self ℚ _

lemma K_zero : K 0 = ⊥ := by
  apply adjoin_simple_eq_bot_iff.mpr
  rw [x_zero]
  exact zero_mem _

lemma K_le (h : ℕ) : K h ≤ K (h+1) := by
  apply adjoin_simple_le_iff.mpr
  rw [recover h]
  let F := K (h+1)
  exact F.sub_mem F.one_mem (F.div_mem (F.natCast_mem 4)
    (F.mul_mem (F.natCast_mem 27) (F.pow_mem (x_mem _) 2)))

lemma K_succ (h : ℕ) :
    (K h)⟮x (h+1)⟯.restrictScalars ℚ = K (h+1) := by
  rw [restrictScalars_adjoin_eq_sup]
  exact sup_eq_right.mpr (K_le h)

lemma square_mem (h : ℕ) : x (h+1)^2 ∈ K h := by
  rw [x_sq]
  let F := K h
  exact F.div_mem (F.natCast_mem 4) (F.mul_mem (F.natCast_mem 27)
    (F.sub_mem F.one_mem (x_mem _)))

/-- This also gives the initial value of 1 - x₀. -/
def w (h : ℕ) : ℚ := -1 + (-1/2 : ℚ)^h

lemma w_step (h : ℕ) : 2 * w (h+1) = -3 - w h := by
  unfold w
  rw [pow_succ]
  ring

lemma w_bounds (h : ℕ) : -3 < w (h+1) ∧ w (h+1) < 0 := by
  induction h with
  | zero => norm_num [w]
  | succ h ih => constructor <;> linarith [w_step (h+1), ih.1, ih.2]

lemma v_twenty_seven : v 27 = ↑(3 : ℚ) := by
  rw [show (27 : AlgReal) = 3^3 by norm_num, v.map_pow, v_three, ← WithTop.coe_nsmul]
  norm_num

lemma v_step (h : ℕ) (ih : v (1 - x h) = ↑(w h)) : v (x (h+1)) = ↑(w (h+1)) := by
  have he := congrArg v (x_identity h)
  rw [v.map_mul, v.map_pow, v.map_mul, v_twenty_seven, ih, v_four] at he
  cases hv : v (x (h+1)) using WithTop.recTopCoe with
  | top => simp [hv, two_smul] at he
  | coe q =>
    rw [hv, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_inj, nsmul_eq_mul] at he
    apply WithTop.coe_inj.mpr
    norm_num at he
    linarith [w_step h]

lemma v_one_sub (h : ℕ) : v (1 - x h) = ↑(w h) := by
  induction h with
  | zero => simp [x_zero, w]
  | succ h ih =>
    have hv := v_step h ih
    rw [v.map_sub_eq_of_lt_right, hv]
    rw [hv, v.map_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact (w_bounds h).2

theorem v_x (h : ℕ) (hh : 1 ≤ h) : v (x h) = ↑(-1 + (-1/2 : ℚ)^h) := by
  cases h with
  | zero => omega
  | succ n => exact v_step n (v_one_sub n)

end Jewel.ThreeAdic
