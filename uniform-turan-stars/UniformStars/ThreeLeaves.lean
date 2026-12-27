module

public import UniformStars.Defs
import Mathlib.Tactic.FinCases

/-!
# The weighted three-leaf bound and its equality conditions
-/

@[expose] public section

open Finset
noncomputable section
namespace UniformStars

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

section Digraph

variable {D : Ω → Ω → Prop} [DecidableRel D]

omit [Fintype Ω] [DecidableRel D] in
private theorem no_forward_arc (hl : ∀ i, ¬ D i i) (ht : ¬ HasTransitiveClique 3 D)
    {i j l : Ω} (hi : D i l) (hj : D j l) : ¬ D i j := by
  intro hij
  let f (a : Fin 3) := if a = 0 then i else if a = 1 then j else l
  have hf (a b : Fin 3) (hab : a < b) : D (f a) (f b) := by
    fin_cases a <;> fin_cases b <;> first | exact hij | exact hi | exact hj | contradiction
  apply ht
  refine ⟨⟨f, ?_⟩, hf⟩
  intro a b he
  rcases lt_trichotomy a b with h | h | h
  · exact (hl _ (he ▸ hf a b h : D (f b) (f b))).elim
  · exact h
  · exact (hl _ (he ▸ hf b a h : D (f b) (f b))).elim

private def incoming (D : Ω → Ω → Prop) [DecidableRel D] (w : Ω → ℝ) (l : Ω) :=
  ∑ i, if D i l then w i else 0

private def outgoing (D : Ω → Ω → Prop) [DecidableRel D] (w : Ω → ℝ) (i : Ω) :=
  ∑ j, if D i j then w j else 0

/-- The two tails at a common head must be nonadjacent. Keep the quadratic
upper bound in the outgoing degrees to track equality. -/
private theorem common_head (hl : ∀ i, ¬ D i i) (ht : ¬ HasTransitiveClique 3 D)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ l, w l * incoming D w l ^ 2 ≤
      ∑ i, w i * ((1 - outgoing D w i) * outgoing D w i) := by
  have hc (i) : 1 - outgoing D w i = ∑ j, if D i j then 0 else w j := by
    rw [← hs, outgoing, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  simp only [hc]
  simp only [incoming, outgoing, sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  by_cases hi : D i l
  · by_cases hj : D j l
    · simp only [ite_eq_left hi, ite_eq_left hj, ite_eq_right (no_forward_arc hl ht hi hj)]
      exact le_of_eq (by ring)
    simp only [ite_eq_right hj, mul_zero, ite_eq_left hi]
    exact mul_nonneg (hw i) (mul_nonneg (ite_nonneg le_rfl (hw j)) (hw l))
  simp [hi]

private theorem quarter (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (f : Ω → ℝ) :
    ∑ i, w i * ((1 - f i) * f i) ≤ 1 / 4 := by
  calc
    _ ≤ ∑ i, w i * (1 / 4) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f i - 1 / 2)]) (hw i)
    _ = _ := by rw [← sum_mul, hs, one_mul]

theorem three_leaves_dir_sq (hl : ∀ i, ¬ D i i) (ht : ¬ HasTransitiveClique 3 D)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ l, w l * (∑ i, if D i l then w i else 0) ^ 2 ≤ 1 / 4 :=
  (common_head hl ht hw hs).trans (quarter hw hs _)

private theorem constant_half (hw : IsPosWeight w) {f : Ω → ℝ}
    (h : ∑ i, w i * (f i - 1 / 2) ^ 2 = 0) (i : Ω) : f i = 1 / 2 := by
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg (f j - 1 / 2)))).mp h i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hw i).ne'))

private theorem dir_eq (hl : ∀ i, ¬ D i i) (ht : ¬ HasTransitiveClique 3 D)
    (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (he : ∑ l, w l * incoming D w l ^ 2 = 1 / 4) :
    ∀ i, outgoing D w i = 1 / 2 ∧ incoming D w i = 1 / 2 := by
  have hn := fun i => (hw i).le
  have h := common_head hl ht hn hs
  rw [he] at h
  have hout : ∀ i, outgoing D w i = 1 / 2 := by
    apply constant_half hw
    have eq := le_antisymm (quarter hn hs _) h
    simp_rw [show ∀ a : ℝ, (a - 1 / 2)^2 = 1 / 4 - (1 - a) * a from fun a => by ring,
      mul_sub, sum_sub_distrib, eq]
    rw [← sum_mul, hs, one_mul, sub_self]
  have mean : ∑ i, w i * incoming D w i = 1 / 2 := by
    calc
      _ = ∑ i, w i * outgoing D w i := by
        simp only [incoming, outgoing, mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        simp only [mul_comm]
      _ = _ := by simp_rw [hout]; rw [← sum_mul, hs, one_mul]
  refine fun i => ⟨hout i, constant_half hw (f := incoming D w) ?_ i⟩
  simp_rw [show ∀ a : ℝ, (a - 1 / 2)^2 = a^2 - a + 1 / 4 from fun a => by ring,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, he, mean]
  rw [← sum_mul, hs]
  norm_num

end Digraph

variable [DecidableEq Ω] {P : Palette Ω}

private theorem projection_sum (P : Palette Ω) (w : Ω → ℝ) :
    (∑ i, ∑ j, ∑ l, if Arel P i j ∧ Brel P j l then w i * w j * w l else 0) =
      ∑ j, w j * (Ain P w j * Bout P w j) := by
  rw [sum_comm]
  simp only [Ain, Bout, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  by_cases ha : Arel P i j <;> by_cases hb : Brel P j l <;> simp [ha, hb, mul_left_comm, mul_assoc]

private theorem middle_bound (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) :
    density P w ≤ ∑ j, w j * (Ain P w j * Bout P w j) := by
  rw [← sum_w_L2]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
  simpa only [vDeg, pDeg, sub_sub_cancel] using L2_le P hw j

private theorem middle_sq (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) :
    2 * (∑ j, w j * (Ain P w j * Bout P w j)) ≤
      (∑ j, w j * Ain P w j ^ 2) + ∑ j, w j * Bout P w j ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [mul_nonneg (hw i) (sq_nonneg (Ain P w i - Bout P w i))]

private theorem left_sq (h : IsStarBad 3 P) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ j, w j * Ain P w j ^ 2 ≤ 1 / 4 :=
  three_leaves_dir_sq (fun i => twoLayer_loopless h (by decide) (.inr i))
    (Arel_no_Tk h (by decide)) hw hs

private theorem right_sq (h : IsStarBad 3 P) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∑ j, w j * Bout P w j ^ 2 ≤ 1 / 4 := by
  simpa only [Ain, reverse_Arel, Bout] using left_sq (reverse_isStarBad h) hw hs

theorem three_leaves_upper (h : IsStarBad 3 P) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    density P w ≤ 1 / 4 := by
  have hb := right_sq h hw hs
  linarith only [middle_bound P hw, middle_sq P hw, left_sq h hw hs, hb]

private theorem left_eq (h : IsStarBad 3 P) (hw : IsPosWeight w) (hs : ∑ i, w i = 1)
    (he : ∑ j, w j * Ain P w j ^ 2 = 1 / 4) (i : Ω) :
    Aout P w i = 1 / 2 ∧ Ain P w i = 1 / 2 :=
  dir_eq (fun j => twoLayer_loopless h (by decide) (.inr j))
    (Arel_no_Tk h (by decide)) hw hs he i

theorem three_leaves_equality_degrees (h : IsStarBad 3 P) (hw : IsPosWeight w)
    (hs : ∑ i, w i = 1) (he : density P w = 1 / 4) :
    (∀ i, uDeg P w i = 1 / 2 ∧ vDeg P w i = 1 / 2 ∧
      pDeg P w i = 1 / 2 ∧ zDeg P w i = 1 / 2) ∧
    density P w = ∑ i, ∑ j, ∑ l,
      if Arel P i j ∧ Brel P j l then w i * w j * w l else 0 := by
  have hn := fun i => (hw i).le
  have ha := left_sq h hn hs
  have hb := right_sq h hn hs
  have hm := middle_bound P hn
  have hc := middle_sq P hn
  constructor
  · intro i
    obtain ⟨ao, ai⟩ := left_eq h hw hs (by linarith) i
    have eq : ∑ j, w j * Bout P w j ^ 2 = 1 / 4 := by linarith
    have bh : Bin P w i = 1 / 2 ∧ Bout P w i = 1 / 2 := by
      have eq' : ∑ j, w j * Ain (reversePalette P) w j ^ 2 = 1 / 4 := by
        simpa only [Ain, reverse_Arel, Bout] using eq
      simpa only [Aout, Ain, reverse_Arel, Bin, Bout] using
        left_eq (reverse_isStarBad h) hw hs eq' i
    norm_num [uDeg, vDeg, pDeg, zDeg, ao, ai, bh.1, bh.2]
  rw [projection_sum]
  linarith

/-- With positive weights, equality leaves no missing triple in the two projections. -/
theorem three_leaves_allowed_iff (h : IsStarBad 3 P) (hw : IsPosWeight w)
    (hs : ∑ i, w i = 1) (he : density P w = 1 / 4) (i j l : Ω) :
    P.allowed i j l ↔ Arel P i j ∧ Brel P j l := by
  refine ⟨fun ha => ⟨⟨l, ha⟩, ⟨i, ha⟩⟩, fun hab => ?_⟩
  let f (a b c) := if P.allowed a b c then w a * w b * w c else 0
  let g (a b c) := if Arel P a b ∧ Brel P b c then w a * w b * w c else 0
  have le (a b c) : f a b c ≤ g a b c := by
    by_cases ha : P.allowed a b c
    · have hb : Arel P a b ∧ Brel P b c := ⟨⟨c, ha⟩, ⟨a, ha⟩⟩
      simp only [f, g, ite_eq_left ha, ite_eq_left hb, le_refl]
    simp only [f, g, ite_eq_right ha]
    exact ite_nonneg (mul_pos (mul_pos (hw a) (hw b)) (hw c)).le le_rfl
  have eq := (three_leaves_equality_degrees h hw hs he).2
  have ei := (sum_eq_sum_iff_of_le (fun a _ => sum_le_sum fun b _ =>
    sum_le_sum fun c _ => le a b c)).mp eq i (mem_univ i)
  have ej := (sum_eq_sum_iff_of_le (fun b _ => sum_le_sum fun c _ =>
    le i b c)).mp ei j (mem_univ j)
  have el := (sum_eq_sum_iff_of_le (fun c _ => le i j c)).mp ej l (mem_univ l)
  by_contra hn
  simp only [f, g, ite_eq_right hn, ite_eq_left hab] at el
  exact (mul_pos (mul_pos (hw i) (hw j)) (hw l)).ne el

end UniformStars
