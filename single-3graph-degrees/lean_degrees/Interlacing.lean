import BlockSigns
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Jewel.Recovery
noncomputable section
open Polynomial Filter Topology

theorem P_roots {e : ℕ} (he : e ≤ 1) (k : ℕ) :
    (realPoly (P e k)).Splits ∧ (realPoly (P e k)).roots.Nodup ∧
    (realPoly (P e k)).roots.toFinset.card = e+k ∧
    ∀ x : ℝ, aeval x (P e k) = 0 → x < 0 := by
  let R := realPoly (P e k)
  have hl : Leading R (e+k) := (P_top he k).real
  have alt (i : ℕ) (hi : i ≤ k) : 0 < (-1:ℝ)^(k-i) * R.eval (pole i) := by
    rw [show R = realPoly (P e k) from rfl,realPoly,eval_map_algebraMap]
    exact (at_pole e k i hi).2
  obtain ⟨s,hs,h⟩ : ∃ s : Finset ℝ, s.card = e+k ∧ ∀ x ∈ s, x < 0 ∧ R.eval x = 0 := by
    rcases Nat.eq_zero_or_pos e with hz|hp
    · obtain ⟨s,hs,h⟩ := gap_roots R k alt
      exact ⟨s,by omega,fun x hx => ⟨(h x hx).2.1.trans (pole_neg _),(h x hx).2.2⟩⟩
    · rw [show e+k = k+1 by omega]
      exact extra_root R k alt hl.2 (.inl (hl.1.trans (by omega)))
  have sub : s ⊆ R.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hl.ne).mpr (h x hx).2)
  have h1 := Finset.card_le_card sub
  have h2 := Multiset.toFinset_card_le R.roots
  have h3 := card_roots' R
  rw [hl.1] at h3
  change R.Splits ∧ R.roots.Nodup ∧ R.roots.toFinset.card = _ ∧ _
  refine ⟨splits_iff_card_roots.mpr (by rw [hl.1];omega),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega),by omega,?_⟩
  intro x hx
  apply (h x _).1
  rw [Finset.eq_of_subset_of_card_le sub (by omega),Multiset.mem_toFinset,mem_roots hl.ne]
  exact (eval_map_algebraMap _ _).trans hx

theorem P_pos (e k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < aeval x (P e k) := by
  induction k with
  | zero => simp [P,eval_factor]; positivity
  | succ k ih =>
    have h := Q_right k ((pole_neg k).trans_le hx)
    simp only [P,map_add,map_mul,aeval_C,eval_factor]
    simp only [map_natCast,map_ofNat]
    positivity

/-- After clearing denominators the strict derivative inequality continues
to hold even at the poles. -/
theorem wronskian_neg (e k : ℕ) (x : ℝ) :
    aeval x (P e k).derivative * aeval x (Q k) -
      aeval x (P e k) * aeval x (Q k).derivative < 0 := by
  induction k with
  | zero =>
    norm_num [P,Q,factor,derivative_mul]
  | succ k ih =>
    have h : aeval x (P e (k+1)).derivative * aeval x (Q (k+1)) -
        aeval x (P e (k+1)) * aeval x (Q (k+1)).derivative =
        aeval x (factor (k+1)) ^ 2 *
          (aeval x (P e k).derivative * aeval x (Q k) -
            aeval x (P e k) * aeval x (Q k).derivative) -
        ((k:ℝ)+3)*(k+2)*aeval x (Q k)^2 := by
      rw [P,Q]
      simp [derivative_mul,factor]
      ring
    rw [h]
    by_cases hz : aeval x (factor (k+1)) = 0
    · have he : x = pole (k+1) := by
        have hh := factor_pole (k+1)
        rw [eval_factor] at hz hh
        exact mul_left_cancel₀ (by positivity : ((k+1:ℕ):ℝ)+1 ≠ 0) (add_right_cancel (hz.trans hh.symm))
      have hp := Q_right k (he.symm ▸ pole_mono (Nat.lt_succ_self k) : pole k < x)
      rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
      exact sub_neg.mpr (by positivity)
    · exact sub_neg.mpr ((mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hz) ih).trans_le (by positivity))

def ns (e k : ℕ) (j : Fin (e+k+1)) : ℝ := sizes e k j

theorem S_ratio {e : ℕ} (he : e ≤ 1) (k : ℕ) {x : ℝ} (hx : aeval x (Q k) ≠ 0) :
    BlockOpt.S (ns e k) x = aeval x (P e k) / aeval x (Q k) := by
  induction k with
  | zero =>
    interval_cases e <;>
      norm_num [BlockOpt.S,ns,sizes,BlockOpt.w,Fin.sum_univ_succ,Q,P,eval_factor] at hx ⊢ <;>
      have h : 1 + x ≠ 0 := by rwa [add_comm]
    all_goals field_simp
    all_goals ring
  | succ k ih =>
    rw [Q,map_mul] at hx
    obtain ⟨hf,hq⟩ := mul_ne_zero_iff.mp hx
    have shift (j : Fin (e+k+1)) : ns e (k+1) j.succ = ns e k j := by
      simp [ns,sizes]
    have first : ns e (k+1) 0 = (k:ℝ)+3 := by simp [ns,sizes]; ring
    unfold BlockOpt.S
    rw [Fin.sum_univ_succ,first]
    simp only [shift]
    unfold BlockOpt.S at ih
    change 1 / BlockOpt.w ((k:ℝ)+3) x + BlockOpt.S (ns e k) x = _
    unfold BlockOpt.S
    rw [ih hq,P,Q,map_add,map_mul,map_mul,map_mul,aeval_C]
    simp only [BlockOpt.w,eval_factor,Nat.cast_add,Nat.cast_one,map_add,map_natCast,map_ofNat] at hf ⊢
    rw [show (k:ℝ)+3-1 = (k+1)+1 by ring, add_comm (1:ℝ) (((k:ℝ)+1+1)*x)]
    field_simp


private theorem coprime_of_split {p r : ℚ[X]} (hp : (realPoly p).Splits)
    (hn : realPoly p ≠ 0) (h : ∀ x : ℝ, aeval x p = 0 → aeval x r ≠ 0) :
    IsCoprime p r := by
  classical
  apply (isCoprime_map (algebraMap ℚ ℝ)).mp
  rw [← EuclideanDomain.gcd_isUnit_iff,isUnit_iff_degree_eq_zero]
  by_contra hh
  have hd := EuclideanDomain.gcd_dvd_left (realPoly p) (realPoly r)
  obtain ⟨x,hx⟩ := (hp.of_dvd hn hd).exists_eval_eq_zero hh
  apply h x
  · rw [← eval_map_algebraMap]; exact eval_eq_zero_of_dvd_of_eval_eq_zero hd hx
  · rw [← eval_map_algebraMap]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hx

theorem P_simple (e k : ℕ) {x : ℝ} (hp : aeval x (P e k) = 0) :
    aeval x (P e k).derivative ≠ 0 ∧ aeval x (Q k) ≠ 0 := by
  have h := wronskian_neg e k x
  rw [hp,zero_mul,sub_zero] at h
  exact mul_ne_zero_iff.mp h.ne

theorem interlacing {e : ℕ} (he : e ≤ 1) (k : ℕ) :
    IsCoprime (P e k) (Q k) ∧ (realPoly (P e k)).Splits ∧
    (realPoly (P e k)).roots.Nodup ∧ (realPoly (P e k)).roots.toFinset.card = e+k ∧
    ∀ x : ℝ, aeval x (P e k) = 0 → x < 0 := by
  have h := P_roots he k
  exact ⟨coprime_of_split h.1 (P_top he k).real.ne (fun _ hx => (P_simple e k hx).2),h⟩

theorem S_decreases {e : ℕ} (he : e ≤ 1) (k : ℕ) {x : ℝ} (hx : aeval x (Q k) ≠ 0) :
    HasDerivAt (BlockOpt.S (ns e k)) (deriv (BlockOpt.S (ns e k)) x) x ∧
    deriv (BlockOpt.S (ns e k)) x < 0 := by
  have hd := ((P e k).hasDerivAt_aeval x).div ((Q k).hasDerivAt_aeval x) hx
  have h := hd.congr_of_eventuallyEq (f₁ := BlockOpt.S (ns e k))
    (((Q k).hasDerivAt_aeval x).continuousAt.eventually_ne hx |>.mono fun _ hy => S_ratio he k hy)
  rw [h.deriv]
  exact ⟨h,div_neg_of_neg_of_pos (wronskian_neg e k x) (sq_pos_of_ne_zero hx)⟩

/-- The actual punctured limit defining the residue, with its strict sign. -/
theorem negative_residue {e : ℕ} (he : e ≤ 1) (k q : ℕ) {x : ℝ}
    (hp : aeval x (P e k) = 0) :
    let S := BlockOpt.S (ns e k)
    deriv S x < 0 ∧ x^2 / deriv S x < 0 ∧
      Tendsto (fun y => (y-x) * BlockOpt.value (ns e k) q y)
        (𝓝[≠] x) (𝓝 (x^2 / deriv S x)) := by
  have hq := (P_simple e k hp).2
  have hz := (P_roots he k).2.2.2 x hp
  obtain ⟨hd,hneg⟩ := S_decreases he k hq
  have hs : BlockOpt.S (ns e k) x = 0 := by rw [S_ratio he k hq,hp,zero_div]
  refine ⟨hneg,div_neg_of_pos_of_neg (sq_pos_of_ne_zero hz.ne) hneg,?_⟩
  have t : Tendsto (fun y : ℝ => (y-x)*((1-y)^2/q)) (𝓝[≠] x) (𝓝 0) := by
    have c : Continuous (fun y : ℝ => (y-x)*((1-y)^2/q)) := by fun_prop
    simpa using (c.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have u : Tendsto (fun y : ℝ => y^2) (𝓝[≠] x) (𝓝 (x^2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  have m := t.add (u.div hd.tendsto_slope hneg.ne)
  rw [zero_add] at m
  apply m.congr'
  filter_upwards with y
  simp only [Pi.div_apply,slope_def_field,hs,sub_zero,BlockOpt.value]
  rw [div_div_eq_mul_div]
  ring

theorem D_one (e k : ℕ) : 0 < aeval (1 : ℝ) (D e k) := by
  have h := wronskian_neg e k 1
  have hp := mul_pos (Q_right k ((pole_neg k).trans zero_lt_one)) (P_pos e k zero_le_one)
  rw [D,A]
  simp [derivative_mul,derivative_pow]
  linarith only [h,hp]

theorem critical_coprime {e : ℕ} (he : e ≤ 1) (k : ℕ) : IsCoprime (U e k) (D e k) := by
  apply coprime_of_split _ (U_top he k).real.ne
  · intro x hx
    simp [U] at hx
    rcases hx with h|h
    · obtain rfl := sub_eq_zero.mp h
      exact (D_one e k).ne'
    · have hn := (P_roots he k).2.2.2 x h
      obtain ⟨hd,hq⟩ := P_simple e k h
      simp [D,A,h,hd,hq,hn.ne]
  · simp only [realPoly,U,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      map_X, map_C, Polynomial.map_one]
    exact ((Splits.C _).mul (by simpa using Splits.X_sub_C (1:ℝ))).mul ((P_roots he k).1.pow 2)

end
end Jewel.Recovery
