import BlockMass
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Scalar optimization, spectrum transfer and the limit of block densities. -/
namespace Jewel.Block
open Filter Finset BlockOpt
open Cubic (probability weighted)
noncomputable section

section Calculus

variable {m : ℕ} [NeZero m] {r : Fin m → ℝ} {Q z : ℝ}

/-- The sum S has nonpositive derivative, even when some blocks are singletons. -/
theorem value_deriv (hr : ∀ j, 1 ≤ r j) (Q : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (BlockOpt.S r) d z ∧
      HasDerivAt (value r Q)
        (2 * (1-z) * (-1) / Q + (2*z * BlockOpt.S r z - z^2 * d) / (BlockOpt.S r z)^2) z := by
  have hr' (j) : 0 < r j := lt_of_lt_of_le zero_lt_one (hr j)
  let D (j : Fin m) := -((r j - 1) / r j) / (w (r j) z)^2
  have hd : HasDerivAt (BlockOpt.S r) (∑ j, D j) z := by
    refine HasDerivAt.fun_sum (A := fun j t => 1 / w (r j) t) (fun j _ => ?_)
    have hw : HasDerivAt (w (r j)) ((r j - 1) / r j) z := by
      simpa only [mul_one] using!
        ((((hasDerivAt_id' z).const_mul (r j - 1)).const_add 1).div_const (r j))
    simpa only [D,zero_mul,one_mul,zero_sub] using
      (hasDerivAt_const z (1 : ℝ)).fun_div hw (weight_pos (hr' j) hz).ne'
  refine ⟨_, sum_nonpos (fun j _ => ?_), hd, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr (hr j)) (hr' j).le)) (sq_nonneg _)
  have first := (((hasDerivAt_id' z).const_sub 1).fun_pow 2).div_const Q
  have second := ((hasDerivAt_id' z).fun_pow 2).fun_div hd (S_pos hr' hz).ne'
  simpa using! first.fun_add second

theorem endpoint_derivs (hr : ∀ j, 1 ≤ r j) (Q : ℝ) :
    HasDerivAt (value r Q) (-2 / Q) 0 ∧
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (value r Q) d 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨_,_,_,h⟩ := value_deriv hr Q (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  obtain ⟨d,hd,_,h'⟩ := value_deriv hr Q h1
  refine ⟨by simpa using h, _, ?_, h'⟩
  have hs := S_pos (fun j => lt_of_lt_of_le zero_lt_one (hr j)) h1
  simp only [sub_self,mul_zero,zero_mul,zero_div,zero_add,mul_one,one_pow,one_mul]
  exact div_pos (by linarith) (pow_pos hs _)

private theorem endpoints_excluded {f : ℝ → ℝ} {a b : ℝ}
    (h0 : HasDerivAt f a 0) (ha : a < 0) (h1 : HasDerivAt f b 1) (hb : 0 < b) :
    ¬ IsMinOn f (Set.Icc 0 1) 0 ∧ ¬ IsMinOn f (Set.Icc 0 1) 1 := by
  constructor
  · intro h
    apply ha.not_ge
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h0).2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (h ⟨hx.1.le,hx.2.le⟩)) (sub_nonneg.mpr hx.1.le)
  · intro h
    apply hb.not_ge
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h1).1
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h ⟨hx.1.le,hx.2.le⟩))
      (sub_nonpos.mpr hx.2.le)

theorem exists_min (hr : ∀ j, 1 ≤ r j) (Q : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, IsMinOn (value r Q) (Set.Icc 0 1) t := by
  apply isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
  intro z hz
  obtain ⟨_,_,_,h⟩ := value_deriv hr Q hz
  exact h.continuousAt.continuousWithinAt

/-- Both boundary inequalities and stationarity hold at every minimizer. -/
theorem min_interior (hQ : 0 < Q) (hr : ∀ j, 1 ≤ r j)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hm : IsMinOn (value r Q) (Set.Icc 0 1) z) :
    0 < z ∧ z < 1 ∧ HasDerivAt (value r Q) 0 z ∧
      0 < value r Q z ∧ value r Q z < 1 / Q := by
  obtain ⟨h0,d,hd,h1⟩ := endpoint_derivs hr Q
  obtain ⟨no0,no1⟩ := endpoints_excluded h0 (div_neg_of_neg_of_pos (by norm_num) hQ) h1 hd
  have lo : 0 < z := hz.1.lt_of_ne fun e => no0 (e.symm ▸ hm)
  have hi : z < 1 := hz.2.lt_of_ne fun e => no1 (e ▸ hm)
  refine ⟨lo,hi,?_,(minimum hQ (fun j => zero_lt_one.trans_le (hr j)) hz).1,?_⟩
  · obtain ⟨_,_,_,h⟩ := value_deriv hr Q hz
    exact ((hm.isLocalMin (Icc_mem_nhds lo hi)).hasDerivAt_eq_zero h) ▸ h
  · have hlt : value r Q z < value r Q 0 := by
      apply (hm (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).lt_of_ne
      intro e
      exact no0 (fun _ hx => e ▸ hm hx)
    simpa [value] using hlt

end Calculus

variable {q m : ℕ} [NeZero m] {n : Fin m → ℕ}

/-- The conclusion of the fixed high mass lemma for any choice of minimizer. -/
theorem lag_of_min (hq : 0 < q) (hn : ∀ i, 0 < n i) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : IsMinOn (value (fun j => (n j : ℝ)) q) (Set.Icc 0 1) t) :
    let f := value (fun j => (n j : ℝ)) q
    0 < t ∧ t < 1 ∧ HasDerivAt f 0 t ∧ 0 < f t ∧ f t < 1 / (q : ℝ) ∧
      2 * lag q n = 1 - f t := by
  have h1 : ∀ j, (1 : ℝ) ≤ n j := fun j => by exact_mod_cast hn j
  obtain ⟨lo,hi,hd,hpos,hlt⟩ := min_interior (by exact_mod_cast hq) h1 ht hm
  refine ⟨lo,hi,hd,hpos,hlt,?_⟩
  rw [lag, (greatest_of_min hq hn ht hm).csSup_eq]
  ring

theorem lag_min (hq : 0 < q) (hn : ∀ i, 0 < n i) :
    let f := BlockOpt.value (fun j => (n j : ℝ)) q
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ IsMinOn f (Set.Icc 0 1) t ∧ HasDerivAt f 0 t ∧
      0 < f t ∧ f t < 1 / (q : ℝ) ∧ 2 * lag q n = 1 - f t := by
  have h1 : ∀ j, (1 : ℝ) ≤ n j := fun j => by exact_mod_cast hn j
  obtain ⟨t,ht,hm⟩ := exists_min h1 q
  obtain ⟨lo,hi,h⟩ := lag_of_min hq hn ht hm
  exact ⟨t,lo,hi,hm,h⟩

theorem lag_greatest (hq : 0 < q) (hn : ∀ i, 0 < n i) :
    IsGreatest {d | ∃ p, probability p ∧ weighted (blockPalette q n) p = d} (lag q n) := by
  obtain ⟨t,lo,hi,hm,_⟩ := lag_min hq hn
  have h := greatest_of_min hq hn ⟨lo.le,hi.le⟩ hm
  rw [lag, h.csSup_eq]
  exact h

/-- A two-orientation obstruction makes the block Lagrangian the maximum
over the whole weighted spectrum, including palettes on other color sets. -/
theorem weightedSpectrum (hq : 0 < q) (hn : ∀ i, 0 < n i)
    {V : Type} {G : Rel V} (bad : ¬ Good G (blockPalette q n))
    (maps : ∀ (C : Type) (T : Rel C), ¬ Good G T →
      Cubic.HomExists T (blockPalette q n) ∨ Cubic.HomExists (Cubic.rev T) (blockPalette q n)) :
    IsGreatest (Cubic.weightedSpectrum G) (lag q n) := by
  obtain ⟨⟨p,hp,he⟩,upper⟩ := lag_greatest hq hn
  constructor
  · exact ⟨Fin (total q n),inferInstance,blockPalette q n,p,hp,bad,he⟩
  · rintro _ ⟨C,inst,T,w,hw,hT,rfl⟩
    have bound {U : Rel C} (h : Cubic.HomExists U (blockPalette q n)) :
        weighted U w ≤ lag q n := by
      obtain ⟨f,hf⟩ := h
      exact (weighted_hom hw f hf).trans (upper ⟨_,push_probability f hw,rfl⟩)
    rcases maps C T hT with h | h
    · exact bound h
    rw [← Cubic.weighted_rev T w]
    exact bound h

theorem lag_realized (kk : Jewel.KKLT16_General)
    (lam : ∀ (k : ℕ) (G : Rel (Fin k)), Cubic.Simple G → PaletteTheorem G)
    (hq : 0 < q) (hn : ∀ i, 0 < n i) :
    ∃ (k : ℕ) (G : Rel (Fin k)), Cubic.Simple G ∧ piUniform G = lag q n := by
  have hN : 0 < total q n := hq.trans_le (Nat.le_add_right _ _)
  obtain ⟨k,G,hs,bad,maps⟩ := realize kk (layout_starts q n) hN
  refine ⟨k,G,hs,?_⟩
  rw [show piUniform G = _ from lam k G hs, clone_eq G]
  exact (weightedSpectrum hq hn bad maps).csSup_eq

/-- Increasing the low part decreases the loss at the previous optimum. -/
theorem lag_mono (hn : ∀ i, 0 < n i) {r : ℕ} (hq : 0 < q) (hr : q < r) :
    lag q n < lag r n := by
  obtain ⟨t,ht,ht',_,_,_,_,eq⟩ := lag_min hq hn
  obtain ⟨u,_,_,hm,_,_,_,er⟩ := lag_min (hq.trans hr) hn
  have step : value (fun j => (n j : ℝ)) r t < value (fun j => (n j : ℝ)) q t := by
    unfold value
    exact add_lt_add_left (div_lt_div_of_pos_left (pow_pos (sub_pos.mpr ht') 2)
      (by exact_mod_cast hq) (by exact_mod_cast hr)) _
  have h := lt_of_le_of_lt (hm ⟨ht.le,ht'.le⟩) step
  linarith only [eq,er,h]

theorem lag_limit (hn : ∀ i, 0 < n i) :
    Filter.Tendsto (fun q => lag q n) Filter.atTop (nhds (1/2)) := by
  have low : Tendsto (fun q : ℕ => (1 - 1 / (q : ℝ)) / 2) atTop (nhds (1/2)) := by
    simpa only [sub_zero] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).div_const 2
  have bounds : ∀ᶠ q : ℕ in atTop, (1 - 1 / (q : ℝ)) / 2 ≤ lag q n ∧ lag q n ≤ 1/2 := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    obtain ⟨t,_,_,_,_,hpos,hlt,he⟩ := lag_min hq hn
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end
end Jewel.Block
