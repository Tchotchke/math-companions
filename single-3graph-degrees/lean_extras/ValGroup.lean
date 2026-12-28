import ValTower

/-! Exact value groups in the tower. The two summands in A + B xₕ₊₁
have values in different cosets whenever they are both nonzero. -/

noncomputable section
namespace Jewel.ThreeAdic
open IntermediateField

def numerator (h : ℕ) : ℤ := (-1 : ℤ)^h - 2^h

lemma w_fraction (h : ℕ) : w h = (numerator h : ℚ) / 2^h := by
  unfold numerator w
  push_cast
  rw [div_pow]
  field_simp
  ring

lemma numerator_odd (h : ℕ) : Odd (numerator (h+1)) := by
  exact (odd_one.neg.pow).sub_even (even_two.pow_of_ne_zero (Nat.succ_ne_zero h))

lemma new_value (h : ℕ) (m : ℤ) : w (h+1) ≠ (m : ℚ) / 2^h := by
  rw [w_fraction, pow_succ]
  intro he
  have he' : (numerator (h+1) : ℚ) = 2 * m := by
    field_simp at he
    linarith
  have hint : numerator (h+1) = 2 * m := by exact_mod_cast he'
  have ho := Int.odd_iff.mp (numerator_odd h)
  omega

/-- Reduction modulo the quadratic relation, before proving irreducibility. -/
lemma linear_form (h : ℕ) {y : AlgReal} (hy : y ∈ K (h+1)) :
    ∃ A ∈ K h, ∃ B ∈ K h, y = A + B * x (h+1) := by
  rw [← K_succ] at hy
  change y ∈ (K h)⟮x (h+1)⟯.toSubalgebra at hy
  have halg := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x (h+1))).tower_top (K h)
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap r =>
    exact ⟨r, r.property, 0, zero_mem _, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ih₁
    obtain ⟨c, hc, d, hd, rfl⟩ := ih₂
    exact ⟨a+c, add_mem ha hc, b+d, add_mem hb hd, by ring⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ih₁
    obtain ⟨c, hc, d, hd, rfl⟩ := ih₂
    exact ⟨a*c + b*d*x (h+1)^2, add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd)
      (square_mem h)), a*d + b*c, add_mem (mul_mem ha hd) (mul_mem hb hc), by ring⟩

def ValueBound (h : ℕ) : Prop :=
  ∀ ⦃y : AlgReal⦄, y ∈ K h → y ≠ 0 → ∃ m : ℤ, v y = ↑((m : ℚ) / 2^h)

lemma old_excludes (h : ℕ) (ih : ValueBound h) {y : AlgReal} (hy : y ∈ K h) :
    v y ≠ ↑(w (h+1)) := by
  intro he
  have hn : y ≠ 0 := v.ne_top_iff.mp (he ▸ WithTop.coe_ne_top)
  obtain ⟨m, hm⟩ := ih hy hn
  exact new_value h m (WithTop.coe_inj.mp (he.symm.trans hm))

lemma linear_value (h : ℕ) (ih : ValueBound h) {A B : AlgReal}
    (ha : A ∈ K h) (hb : B ∈ K h) :
    v (A + B * x (h+1)) = min (v A) (v B + ↑(w (h+1))) := by
  have hx := v_step h (v_one_sub h)
  by_cases hb0 : B = 0
  · simp [hb0]
  have hd : v A ≠ v (B * x (h+1)) := by
    intro he
    obtain ⟨n, hn⟩ := ih hb hb0
    apply old_excludes h ih ((K h).div_mem ha hb)
    rw [v.map_div, he, v.map_mul, hx, hn, ← WithTop.coe_add,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, add_sub_cancel_left]
  rw [v.map_add_of_distinct_val hd, v.map_mul, hx]

theorem value_bound (h : ℕ) : ValueBound h := by
  induction h with
  | zero =>
    intro y hy hn
    rw [K_zero, mem_bot] at hy
    obtain ⟨r, rfl⟩ := hy
    have hr : r ≠ 0 := by
      intro he
      simp [he] at hn
    refine ⟨padicValRat 3 r, ?_⟩
    rw [pow_zero, div_one]
    exact v_rat hr
  | succ h ih =>
    intro y hy hn
    obtain ⟨A, ha, B, hb, rfl⟩ := linear_form h hy
    have hfin := v.ne_top_iff.mpr hn
    rw [linear_value h ih ha hb] at hfin ⊢
    rcases le_total (v A) (v B + ↑(w (h+1))) with hab | hba
    · rw [min_eq_left hab] at hfin ⊢
      obtain ⟨m, hm⟩ := ih ha (v.ne_top_iff.mp hfin)
      refine ⟨2*m, ?_⟩
      rw [hm, WithTop.coe_inj, pow_succ]
      push_cast
      field_simp
    · rw [min_eq_right hba] at hfin ⊢
      have hb0 : B ≠ 0 := by
        intro hz
        simp [hz] at hfin
      obtain ⟨m, hm⟩ := ih hb hb0
      refine ⟨2*m + numerator (h+1), ?_⟩
      rw [hm, ← WithTop.coe_add, WithTop.coe_inj, w_fraction, pow_succ]
      push_cast
      field_simp

/-- Restriction of the fixed 3-adic valuation to the h-th field. -/
def vK (h : ℕ) : AddValuation (K h) (WithTop ℚ) :=
  v.comap (K h).val.toRingHom

theorem vK_compat (h : ℕ) (y : K h) :
    vK (h+1) (inclusion (K_le h) y) = vK h y := rfl

theorem vK_generator (h : ℕ) (hh : 1 ≤ h) :
    vK h ⟨x h, x_mem h⟩ = ↑(-1 + (-1/2 : ℚ)^h) :=
  v_x h hh

/-- For positive h, multiplying by 3 removes the integral part of the value.
Invert the result if its value is negative. -/
private lemma uniformizer (h : ℕ) : ∃ y : K h, vK h y = ↑(1 / 2^h : ℚ) := by
  cases h with
  | zero =>
    refine ⟨⟨3, (K 0).natCast_mem 3⟩, ?_⟩
    rw [pow_zero, div_one]
    exact v_three
  | succ h =>
    let y : K (h+1) := ⟨3 * x (h+1), mul_mem ((K (h+1)).natCast_mem 3) (x_mem _)⟩
    have hv : vK (h+1) y = ↑(((-1 : ℚ)^(h+1)) / 2^(h+1)) := by
      change v (3 * x (h+1)) = _
      rw [v.map_mul, v_three, v_x _ (Nat.succ_pos _), ← WithTop.coe_add,
        div_pow, add_neg_cancel_left]
    rcases neg_one_pow_eq_or ℚ (h+1) with hp | hp
    · rw [hp] at hv
      exact ⟨y, hv⟩
    · refine ⟨y⁻¹, ?_⟩
      rw [(vK _).map_inv, hv, hp, neg_div, ← WithTop.LinearOrderedAddCommGroup.coe_neg, neg_neg]

/-- The finite values are exactly the multiples of 2^(-h). -/
theorem value_group (h : ℕ) (q : ℚ) :
    (∃ y : K h, vK h y = ↑q) ↔ ∃ m : ℤ, q = (m : ℚ) / 2^h := by
  constructor
  · rintro ⟨y, hy⟩
    change v (y : AlgReal) = ↑q at hy
    have hn := v.ne_top_iff.mp (hy ▸ WithTop.coe_ne_top)
    obtain ⟨m, hm⟩ := value_bound h y.property hn
    exact ⟨m, WithTop.coe_inj.mp (hy.symm.trans hm)⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨y, hy⟩ := uniformizer h
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · refine ⟨y^n, ?_⟩
      rw [(vK _).map_pow, hy, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]
      simp [div_eq_mul_inv]
    · refine ⟨(y^n)⁻¹, ?_⟩
      rw [(vK _).map_inv, (vK _).map_pow, hy, ← WithTop.coe_nsmul,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_inj, nsmul_eq_mul]
      simp [div_eq_mul_inv]

end Jewel.ThreeAdic
