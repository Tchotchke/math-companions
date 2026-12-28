import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Spine
open NumberField IntermediateField
open scoped NumberField
noncomputable section

private lemma twoCongr (w : ℂ) (hw : IsIntegral ℤ w) (n : ℕ) :
    ∃ a : ℂ, IsIntegral ℤ a ∧ (1 - 2*w)^n = 1 + 2*a := by
  induction n with
  | zero => exact ⟨0, isIntegral_zero, by ring⟩
  | succ n ih =>
    obtain ⟨a, ha, hp⟩ := ih
    refine ⟨a - w - (a*w + a*w), (ha.sub hw).sub ((ha.mul hw).add (ha.mul hw)), ?_⟩
    rw [pow_succ, hp]
    ring

-- Clear only an odd denominator. Each doubling of n gains another factor 2.
private lemma oddClear (w : ℂ) (hw : IsIntegral ℤ w) (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (a : ℂ), IsIntegral ℤ a ∧
      (2*(m:ℂ)+1)*((1-2*w)^n - 1) = 2*n*a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨m, a, ha, h⟩ := ih k (by omega) (by omega)
      obtain ⟨b, hb, hb'⟩ := twoCongr w hw k
      refine ⟨m, a*(1+b), ha.mul (isIntegral_one.add hb), ?_⟩
      rw [pow_add, Nat.cast_add, hb']
      rw [hb'] at h
      linear_combination (2+2*b)*h
    · obtain ⟨b, hb, hb'⟩ := twoCongr w hw (2*k+1)
      refine ⟨k, b, hb, ?_⟩
      rw [hb']
      push_cast
      ring

theorem half_integral (n : ℕ) (hn : 0 < n) (w : ℂ) (hw : IsIntegral ℤ w)
    (he : (1-2*w)^n = 1 - n*w) : IsIntegral ℤ (w/2) := by
  obtain ⟨m,a,ha,h⟩ := oddClear w hw n hn
  rw [he] at h
  have hm : IsIntegral ℤ (m:ℂ) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (m:ℤ)))
  have eq : w/2 = -(a + m*w) := by
    apply mul_left_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')
    linear_combination -h/2
  rw [eq]
  exact (ha.add (hm.mul hw)).neg

private lemma growth (x : ℝ) (hx : 2 ≤ x) (n : ℕ) (hn : 3 ≤ n) :
    1 + n*x < (2*x-1)^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (2*x-1))]
  | succ k hk ih =>
    rw [pow_succ, Nat.cast_succ]
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    have hpos : 0 < 2*x - 1 := by linarith
    have hbig : 0 ≤ (k:ℝ)*x := by positivity
    nlinarith [mul_lt_mul_of_pos_right ih hpos, mul_nonneg hbig (sub_nonneg.mpr hx)]

theorem noncollapse (n : ℕ) (hn : 3 ≤ n) (w : ℂ) (hw : IsIntegral ℤ w)
    (he : (1-2*w)^n = 1 - n*w) : w = 0 := by
  by_contra hne
  have hu := half_integral n (by omega) w hw he
  let K := ℚ⟮w/2⟯
  let u : K := ⟨w/2, mem_adjoin_simple_self ℚ _⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (hu.tower_top (A := ℚ))
  let : NumberField K := ⟨⟩
  have hi : IsIntegral ℤ u := (isIntegral_algebraMap_iff (B := ℂ)).mp hu
  have hu0 : u ≠ 0 := fun h => hne (by
    have : w/2 = (0:ℂ) := congrArg (fun v : K => (v:ℂ)) h
    simpa using this)
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨u,hi⟩)
    (fun e => hu0 (congrArg (fun a : 𝓞 K => (a:K)) e))
  change 1 ≤ ‖σ u‖ at hσ
  have hK : (1-2*(2*u))^n = 1 - n*(2*u) := by
    apply (algebraMap K ℂ).injective
    have hu' : algebraMap K ℂ u = w/2 := rfl
    simp only [map_pow, map_sub, map_mul, map_one, map_ofNat, map_natCast, hu']
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
    exact he
  let z := 2*σ u
  have hz : (1-2*z)^n = 1 - n*z := by simpa [z, map_ofNat] using congrArg σ hK
  have h2 : 2 ≤ ‖z‖ := by simp [z]; linarith
  have hl : 2*‖z‖-1 ≤ ‖1-2*z‖ := by
    rw [norm_sub_rev]
    simpa [norm_mul] using norm_sub_norm_le (2*z) 1
  have hr : ‖1-(n:ℂ)*z‖ ≤ 1+n*‖z‖ := by
    simpa [norm_mul] using norm_sub_le (1:ℂ) ((n:ℂ)*z)
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 2*‖z‖-1) hl n
  rw [← norm_pow, hz] at hp
  exact (growth _ h2 n hn).not_ge (hp.trans hr)
end
end Spine
