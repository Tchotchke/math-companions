import FiberMass

/-! Quantitative optimization of the missing mass inequality. The same cubic
argument gives a uniform strict gap for 107 edges and the sharper cap for 80. -/

noncomputable section
namespace Gate.Fiber

def cubic (C y : ℝ) := y * (1-y) * (1-C*y)
def root (C : ℝ) := 1 / (1+C+√(1-C+C^2))
def peak (C : ℝ) := cubic C (root C)

theorem root_bounds {C : ℝ} (lo : 0 ≤ C) (hi : C ≤ 1) :
    0 < root C ∧ root C ≤ 1/2 := by
  have rad : 0 ≤ 1-C+C^2 := by nlinarith [sq_nonneg C]
  have lower : 1-C ≤ √(1-C+C^2) :=
    (Real.le_sqrt (by linarith) rad).2 (by nlinarith)
  unfold root
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem critical {C : ℝ} (lo : 0 ≤ C) (hi : C ≤ 1) :
    1 - 2*(1+C)*root C + 3*C*(root C)^2 = 0 := by
  have rad : 0 ≤ 1-C+C^2 := by nlinarith [sq_nonneg C]
  have pos : 0 < 1+C+√(1-C+C^2) := by positivity
  unfold root
  field_simp
  linear_combination Real.sq_sqrt rad

/-- On the whole unit interval the tangent at t ≤ 1/2 is an upper bound.
The remainder factors as a square times a nonnegative linear factor. -/
theorem tangent {C t y : ℝ} (lo : 0 ≤ C) (hi : C ≤ 1) (ht : t ≤ 1/2) (hy : y ≤ 1) :
    cubic C y ≤ cubic C t + (1 - 2*(1+C)*t + 3*C*t^2) * (y-t) := by
  have fac : 0 ≤ 1+C-C*y-2*C*t := by
    nlinarith [mul_le_mul_of_nonneg_left hy lo, mul_le_mul_of_nonneg_left ht lo]
  unfold cubic
  linear_combination mul_nonneg (sq_nonneg (y-t)) fac

theorem cubic_le {C y : ℝ} (lo : 0 ≤ C) (hi : C ≤ 1) (hy : y ≤ 1) :
    cubic C y ≤ peak C := by
  simpa only [critical lo hi, zero_mul, add_zero, peak] using
    tangent lo hi (root_bounds lo hi).2 hy

theorem maximum {C : ℝ} (lo : 0 ≤ C) (hi : C ≤ 1) :
    IsGreatest (cubic C '' Set.Icc 0 1) (peak C) := by
  obtain ⟨a,b⟩ := root_bounds lo hi
  refine ⟨⟨root C,⟨a.le,by linarith⟩,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact cubic_le lo hi hy.2

theorem peak_lt {C : ℝ} (lo : 3/4 < C) (hi : C ≤ 1) : peak C < target := by
  obtain ⟨a,b⟩ := root_bounds (show 0 ≤ C by linarith) hi
  have pos : 0 < 1-root C := by linarith
  refine lt_of_lt_of_le ?_ (best (root C) (by linarith))
  unfold peak cubic f
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_left (mul_lt_mul_of_pos_right lo a) _) (mul_pos a pos)

/-- An exact rational tangent certifies the narrow interval for the maximum
without requiring decimal evaluation of the square root. -/
theorem peak80_interval :
    168184666547 / 10^12 < peak (241/320) ∧ peak (241/320) < 168184666548 / 10^12 := by
  let r : ℝ := 37659329088458 / 10^14
  have lo : (0:ℝ) ≤ 241/320 := by norm_num
  have hi : (241:ℝ)/320 ≤ 1 := by norm_num
  have ht := root_bounds lo hi
  constructor
  · exact lt_of_lt_of_le (by norm_num [r, cubic])
      (cubic_le lo hi (y := r) (by norm_num [r]))
  · unfold peak
    refine lt_of_le_of_lt (tangent lo hi (t := r) (by norm_num [r])
      (show root (241/320) ≤ 1 by linarith [ht.2])) ?_
    unfold cubic r
    linarith only [ht.1, ht.2]

theorem peak80_lt : peak (241/320) < 168184667 / 10^9 :=
  peak80_interval.2.trans (by norm_num)

theorem balance {a b c u : ℝ} (ha : 0 ≤ a) (tot : a+b+c = 1) (hu : u ≤ 1) :
    mass a b c - u*(a*b*c) ≤ cubic ((3+u)/4) (b+c) := by
  have e : 1 - (3+u)/4*(b+c) = a + (1-u)/4*(b+c) := by linarith
  unfold cubic mass
  rw [e, show 1-(b+c) = a by linarith]
  linear_combination (1/4) * mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hu)) (sq_nonneg (b-c))

theorem least_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tot : a+b+c = 1) (big : 1/2 ≤ a) : least a b c = a*b*c := by
  have l : a*b*c ≤ a^2*b := by
    linear_combination mul_nonneg (mul_nonneg ha hb) (show 0 ≤ a-c by linarith)
  have r : a*b*c ≤ a^2*c := by
    linear_combination mul_nonneg (mul_nonneg ha hc) (show 0 ≤ a-b by linarith)
  unfold least
  rw [min_eq_right r, min_eq_right l]

theorem peak_lower {C : ℝ} (lo : 0 ≤ C) (hi : C ≤ 4/5) : 5/32 ≤ peak C := by
  refine le_trans ?_ (cubic_le lo (by linarith) (y := 3/8) (by norm_num))
  unfold cubic
  linarith

theorem coeff_bounds {N : ℝ} (hN : 5 ≤ N) : 3/4 < (3+1/N)/4 ∧ (3+1/N)/4 ≤ 4/5 := by
  have hn : 0 < N := by linarith
  have p : 0 < 1/N := by positivity
  have q : 1/N ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hN
  constructor <;> linarith

/-- N is an upper bound on the number m of edges. For a small first fiber
the unpenalized cubic already suffices. Otherwise the smallest box is 120. -/
theorem optimize {a b c m N d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tot : a+b+c = 1) (pos : 0 < m) (cap : m ≤ N) (hN : 5 ≤ N)
    (loss : least a b c / m ≤ mass a b c - d) :
    d ≤ peak ((3+1/N)/4) := by
  have q := least_nonneg ha hb hc
  have hy : b+c ≤ 1 := by linarith
  obtain ⟨lo,hi⟩ := coeff_bounds hN
  rcases le_total a (1/2) with small|big
  · have basic : d ≤ mass a b c := by linarith [div_nonneg q pos.le]
    have bal := balance ha tot (u := 0) (by norm_num)
    have tan := tangent (C := 3/4) (t := 1/2) (by norm_num) (by norm_num) le_rfl hy
    refine le_trans ?_ (peak_lower (by linarith) hi)
    unfold cubic at bal tan
    linarith
  · have u : 1/N ≤ 1 := by linarith
    have h := (div_le_div_of_nonneg_left q pos cap).trans loss
    rw [least_eq ha hb hc tot big] at h
    refine le_trans ?_ (cubic_le (by linarith) (by linarith) hy)
    refine le_trans ?_ (balance ha tot u)
    rw [one_div, ← div_eq_inv_mul]
    exact le_sub_comm.mp h

end Gate.Fiber

namespace Gate

theorem cutoff_lt : (168184667 : ℝ) / 10^9 < target := by
  have h : (3605:ℝ)/1000 < √13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold target
  linarith

end Gate
