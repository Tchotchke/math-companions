import BlockLayout
import BlockTrees

/-! The weighted word count on the rank palette, with all multiplicities.
The calculation separates the strict comparison from the increases deleted
inside high blocks. -/
namespace Jewel.Block
open Finset
open Cubic (probability weighted)
noncomputable section

/-- Weight of an increasing pair, indexed by its second coordinate first. -/
private def increases {k : ℕ} (p : Fin k → ℝ) : ℝ :=
  ∑ b, ∑ a, if a < b then p a * p b else 0

private theorem twice_increases {k : ℕ} (p : Fin k → ℝ) :
    2 * increases p = (∑ a, p a)^2 - ∑ a, p a ^ 2 := by
  have point (b a : Fin k) :
      (if a < b then p a * p b else 0) + (if b < a then p b * p a else 0) =
        p a * p b - (if a = b then p a ^ 2 else 0) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h,h.not_gt,h.ne]
    · simp [sq]
    · simp [h,h.not_gt,h.ne',mul_comm]
  rw [two_mul]
  unfold increases
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, point, sum_sub_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte, ← sum_mul, ← mul_sum, sq]

variable {m : ℕ} (q : ℕ) (n : Fin m → ℕ)

def blockPalette := palette (total q n) q (startsAt q n)

def highMass (p : Fin (total q n) → ℝ) := ∑ j, ∑ i, p (high q n j i)

private theorem highMass_eq (p : Fin (total q n) → ℝ) :
    (∑ c, if q ≤ c.val then p c else 0) = highMass q n p := by
  rw [sum_layout q n]
  simp [highMass, fun i => (low_lt q n i).not_ge, high_ge]

private def deleted (p : Fin (total q n) → ℝ) (b a : Fin (total q n)) : ℝ :=
  if a < b ∧ q ≤ b.val ∧ startsAt q n b.val ≤ a.val then p a * p b else 0

/-- Among increasing pairs ending at a high color, precisely those starting
in the same block incur a loss when the third color is high. -/
private theorem deleted_sum (p : Fin (total q n) → ℝ) :
    (∑ b, ∑ a, deleted q n p b a) = ∑ j, increases (fun i => p (high q n j i)) := by
  have lo (i : Fin q) (a) : deleted q n p (low q n i) a = 0 := by
    simp [deleted, (low_lt q n i).not_ge]
  have left (j : Fin m) (l : Fin (n j)) (i : Fin q) :
      deleted q n p (high q n j l) (low q n i) = 0 := by
    have h := lt_of_lt_of_le (low_lt q n i) (le_offset q n j)
    simp [deleted, starts_high, h.not_ge]
  rw [sum_layout q n]
  simp only [lo, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [sum_layout q n]
  simp only [left, sum_const_zero, zero_add]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · have h (i : Fin (n j)) : offset q n j ≤ (high q n j i).val := Nat.le_add_right _ _
    simp only [deleted, high_lt_iff, high_ge, starts_high, h, and_true]
  · intro k _ hk
    refine sum_eq_zero fun i _ => ?_
    rcases lt_or_gt_of_ne hk with h | h
    · simp [deleted, starts_high, (high_before q n h i).not_ge]
    · simp [deleted, (high_lt q n h l i).not_gt]

open Classical in
private theorem third_draw {p : Fin (total q n) → ℝ} (hp : probability p)
    (a b : Fin (total q n)) :
    (∑ c, if blockPalette q n a b c then p a * p b * p c else 0) =
      (if a < b then p a * p b else 0) - deleted q n p b a * highMass q n p := by
  have eqn (c : Fin (total q n)) :
      (if blockPalette q n a b c then p a * p b * p c else 0) =
        (if a < b then p a * p b else 0) * p c -
          deleted q n p b a * (if q ≤ c.val then p c else 0) := by
    have rule : blockPalette q n a b c ↔
        a < b ∧ (q ≤ b.val → q ≤ c.val → a.val < startsAt q n b.val) :=
      ⟨fun h => h.2.2.2, fun h => ⟨a.isLt,b.isLt,c.isLt,h⟩⟩
    simp only [rule, deleted]
    by_cases h : a < b
    · by_cases hb : q ≤ b.val
      · by_cases hc : q ≤ c.val
        · rcases lt_or_ge a.val (startsAt q n b.val) with ha | ha
          · simp [h,hb,hc,ha,ha.not_ge]
          · simp [h,hb,hc,ha,ha.not_gt]
        · simp [h,hb,hc]
      · simp [h,hb]
    · simp [h]
  simp only [eqn, sum_sub_distrib, ← mul_sum, hp.2, mul_one, highMass_eq]

theorem weighted_loss {p : Fin (total q n) → ℝ} (hp : probability p) :
    1 - 2 * weighted (blockPalette q n) p =
      BlockOpt.colorLoss (Q := q) (N := n) (highMass q n p)
        (fun i => p (low q n i)) (fun j i => p (high q n j i)) := by
  have count : weighted (blockPalette q n) p =
      increases p - (∑ j, increases fun i => p (high q n j i)) * highMass q n p := by
    unfold weighted
    rw [sum_comm]
    simp only [third_draw q n hp, sum_sub_distrib, ← sum_mul, deleted_sum, increases]
  rw [count, mul_sub, ← mul_assoc, twice_increases, hp.2, sum_layout q n (fun a => p a ^ 2)]
  unfold BlockOpt.colorLoss
  rw [sum_add_distrib, ← mul_sum, mul_sum]
  simp_rw [twice_increases]
  ring

/-- The Lagrangian ranges over all distributions on the finite rank palette. -/
def lag (q : ℕ) {m : ℕ} (n : Fin m → ℕ) : ℝ :=
  sSup {d | ∃ p, probability p ∧ weighted (blockPalette q n) p = d}

variable {q n}

theorem highMass_mem {p : Fin (total q n) → ℝ} (hp : probability p) :
    highMass q n p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun j _ => sum_nonneg fun i _ => hp.1 _, ?_⟩
  rw [← hp.2, sum_layout]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hp.1 _)

variable [NeZero m]

theorem fixed_mass_lower (hq : 0 < q) (hn : ∀ j, 0 < n j)
    {p : Fin (total q n) → ℝ} (hp : probability p) :
    BlockOpt.value (fun j => (n j : ℝ)) q (highMass q n p) ≤
      1 - 2 * weighted (blockPalette q n) p := by
  rw [weighted_loss q n hp]
  refine BlockOpt.color_lower hq hn (highMass_mem hp) _ _ ?_ rfl
  exact eq_sub_of_add_eq ((sum_layout q n p).symm.trans hp.2)

theorem fixed_mass_attain (hq : 0 < q) (hn : ∀ j, 0 < n j)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p, probability p ∧ highMass q n p = z ∧
      1 - 2 * weighted (blockPalette q n) p = BlockOpt.value (fun j => (n j : ℝ)) q z := by
  obtain ⟨x,y,hx,hy,sx,sy,he⟩ := BlockOpt.color_attain hq hn hz
  let w : Fin q ⊕ (Σ j, Fin (n j)) → ℝ := Sum.elim x (fun a => y a.1 a.2)
  let p := fun a => w ((layout q n).symm a)
  have pl (i) : p (low q n i) = x i := congrArg w ((layout q n).symm_apply_apply (.inl i))
  have ph (j i) : p (high q n j i) = y j i :=
    congrArg w ((layout q n).symm_apply_apply (.inr ⟨j,i⟩))
  have hp : probability p := by
    constructor
    · intro a
      unfold p
      rcases (layout q n).symm a with i | ⟨j,i⟩
      · exact hx i
      · exact hy j i
    · rw [sum_layout q n]
      simp only [pl,ph,sx,sy,sub_add_cancel]
  have hm : highMass q n p = z := by simp only [highMass,ph,sy]
  refine ⟨p,hp,hm,?_⟩
  rw [weighted_loss q n hp, hm]
  simpa only [pl,ph] using he

/-- Any minimum of the scalar loss gives an attained maximum of word probability. -/
theorem greatest_of_min (hq : 0 < q) (hn : ∀ j, 0 < n j)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : IsMinOn (BlockOpt.value (fun j => (n j : ℝ)) q) (Set.Icc 0 1) t) :
    IsGreatest {d | ∃ p, probability p ∧ weighted (blockPalette q n) p = d}
      ((1 - BlockOpt.value (fun j => (n j : ℝ)) q t) / 2) := by
  constructor
  · obtain ⟨p,hp,_,he⟩ := fixed_mass_attain hq hn ht
    exact ⟨p,hp,by linarith⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h := (hm (highMass_mem hp)).trans (fixed_mass_lower hq hn hp)
    linarith

section Pushforward
variable {C D : Type} [Fintype C] [Fintype D]

open Classical in
def push (f : C → D) (p : C → ℝ) (i : D) : ℝ := ∑ a with f a = i, p a

theorem push_sum (f : C → D) (p : C → ℝ) (g : D → ℝ) :
    ∑ i, push f p i * g i = ∑ a, p a * g (f a) := by
  classical
  rw [← sum_fiberwise univ f (fun a => p a * g (f a))]
  refine sum_congr rfl fun i _ => ?_
  unfold push
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem push_probability (f : C → D) {p : C → ℝ} (hp : probability p) :
    probability (push f p) := by
  classical
  exact ⟨fun _ => sum_nonneg fun _ _ => hp.1 _, (sum_fiberwise univ f p).trans hp.2⟩

open Classical in
private theorem weighted_iter (T : Rel C) (p : C → ℝ) :
    weighted T p = ∑ a, p a * ∑ b, p b * ∑ c, p c * (if T a b c then 1 else 0) := by
  unfold weighted
  simp only [mul_sum, mul_ite, mul_one, mul_zero, mul_assoc]

/-- Pushforward preserves the mass of the full inverse image, which contains
all source words under a homomorphism. -/
theorem weighted_hom {T : Rel C} {U : Rel D} {p : C → ℝ} (hp : probability p)
    (f : C → D) (hf : ∀ a b c, T a b c → U (f a) (f b) (f c)) :
    weighted T p ≤ weighted U (push f p) := by
  classical
  rw [weighted_iter, weighted_iter]
  simp_rw [push_sum]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hp.1 c)) (hp.1 b)) (hp.1 a)
  by_cases h : T a b c
  · simp [h,hf a b c h]
  simp only [h, ↓reduceIte]
  split <;> norm_num

private theorem weighted_le_one (T : Rel C) {p : C → ℝ} (hp : probability p) :
    weighted T p ≤ 1 := by
  classical
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, p a * p b * p c := by
      unfold weighted
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      split
      · exact le_rfl
      exact mul_nonneg (mul_nonneg (hp.1 _) (hp.1 _)) (hp.1 _)
    _ = 1 := by simp only [← mul_sum, hp.2, mul_one]

end Pushforward

/-- Cloning gives the same supremum for every graph. The reverse inclusion
of upper bounds uses the finite rounding estimates in Clones. -/
theorem clone_eq {V : Type} (G : Rel V) :
    sSup (spectrum G) = sSup (Cubic.weightedSpectrum G) := by
  have h : upperBounds (spectrum G) = upperBounds (Cubic.weightedSpectrum G) :=
    Set.Subset.antisymm (fun _ hu => clone_upper hu) (upperBounds_mono_set (uniform_inclusion G))
  by_cases ne : (spectrum G).Nonempty
  · have bounded : BddAbove (Cubic.weightedSpectrum G) := by
      refine ⟨1,?_⟩
      rintro _ ⟨D,inst,T,p,hp,_,rfl⟩
      exact weighted_le_one T hp
    rw [← csInf_upperBounds_eq_csSup (bounded.mono (uniform_inclusion G)) ne, h,
      csInf_upperBounds_eq_csSup bounded (ne.mono (uniform_inclusion G))]
  · have emp := Set.not_nonempty_iff_eq_empty.mp ne
    have ew : Cubic.weightedSpectrum G = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hu : x - 1 ∈ upperBounds (spectrum G) := by simp [emp]
      exact (sub_lt_self x zero_lt_one).not_ge (clone_upper hu hx)
    rw [emp,ew]

end
end Jewel.Block
