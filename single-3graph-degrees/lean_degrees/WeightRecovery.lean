import BlockLimit
import Interlacing
import RootRecovery

/-! The critical equation and recovery of the minimizing high mass.
For the count in Lemma 13 we sample B at the zeros of Q, rather than
the zeros of P. At these points A vanishes and the multiplier of P is
positive. Thus B has the same alternating signs as P there. -/
namespace Jewel.Recovery
noncomputable section
open Polynomial IntermediateField Filter Topology

abbrev f (e k q : ℕ) := BlockOpt.value (ns e k) q

variable {e k q : ℕ} {t l : ℝ}

theorem ns_one (he : e ≤ 1) (k : ℕ) (j : Fin (e+k+1)) : 1 ≤ ns e k j := by
  unfold ns
  exact_mod_cast sizes_pos he k j

theorem value_eq (he : e ≤ 1) (k q : ℕ) (ht : 0 ≤ t) :
    f e k q t = (1-t)^2/q + aeval t (A k) / aeval t (P e k) := by
  have hq := Q_right k ((pole_neg k).trans_le ht)
  rw [f,BlockOpt.value,S_ratio he k hq.ne',div_div_eq_mul_div,A,map_mul,map_pow,aeval_X]

theorem stationary (he : e ≤ 1) (hq : 0 < q) (ht : 0 < t)
    (hd : HasDerivAt (f e k q) 0 t) : aeval t (G e k q) = 0 := by
  have hp := P_pos e k ht.le
  have hl := (((hasDerivAt_id' t).const_sub 1).fun_pow 2).div_const (q:ℝ)
  have hr := ((A k).hasDerivAt_aeval t).fun_div ((P e k).hasDerivAt_aeval t) hp.ne'
  have h := hd.unique ((hl.fun_add hr).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun _ hx => value_eq he k q hx.le))
  norm_num at h
  field_simp at h
  simp [G,U,D]
  linarith only [h]

theorem critical_equation (he : e ≤ 1) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : IsMinOn (f e k q) (Set.Icc 0 1) t) : aeval t (G e k q) = 0 := by
  obtain ⟨lo,_,hd,_⟩ := Block.min_interior (by positivity : (0:ℝ) < q) (ns_one he k) ht hm
  exact stationary he hq lo hd

def B {K : Type} [Field K] [Algebra ℚ K] (e k q : ℕ) (l : K) : K[X] :=
  (A k).map (algebraMap ℚ K) + (P e k).map (algebraMap ℚ K) *
    (C (q:K)⁻¹ * (X - 1)^2 + C (2*l-1))

theorem B_top (he : e ≤ 1) (k : ℕ) (hq : 0 < q) (l : ℝ) :
    Leading (B e k q l) (k+3) := by
  have hx : Leading (X - 1 : ℝ[X]) 1 := by
    rw [sub_eq_add_neg]
    exact (show Leading (X : ℝ[X]) 1 by simp [Leading]).add_small (by simp)
  have hc := ((Leading.const (by positivity : (0:ℝ)<(q:ℝ)⁻¹)).mul hx.sq).add_small
    (r := C (2*l-1)) (by rw [natDegree_C]; decide)
  exact (A_top k).real.add ((P_top he k).real.mul hc) (by omega)

theorem B_negative_roots (he : e ≤ 1) (k : ℕ) (hq : 0 < q)
    (hl : 1 - 2*l < 1/(q:ℝ)) :
    ∃ s : Finset ℝ, s.card = k+1 ∧ ∀ x ∈ s, x < 0 ∧ (B e k q l).eval x = 0 := by
  have lead := B_top he k hq l
  refine extra_root _ k ?_ lead.2 (.inr lead.1)
  intro i hi
  obtain ⟨hz,hp⟩ := at_pole e k i hi
  have hpos : 0 < (q:ℝ)⁻¹ * (pole i - 1)^2 + (2*l-1) := by
    have h : (1:ℝ) < (pole i - 1)^2 := by nlinarith [pole_neg i]
    rw [one_div] at hl
    linarith only [hl,mul_lt_mul_of_pos_left h (by positivity : (0:ℝ)<(q:ℝ)⁻¹)]
  rw [B,eval_add,eval_map_algebraMap,A,map_mul,hz,mul_zero,zero_add,
    eval_mul,eval_map_algebraMap,eval_add,eval_mul,eval_C,eval_C,eval_pow,
    eval_sub,eval_X,eval_one,← mul_assoc]
  exact mul_pos hp hpos

theorem B_double (he : e ≤ 1) (ht : 0 < t) (hd : HasDerivAt (f e k q) 0 t)
    (hl : 2*l = 1 - f e k q t) :
    (B e k q l).eval t = 0 ∧ (B e k q l).derivative.eval t = 0 := by
  have h (x : ℝ) (hx : 0 < x) :
      (B e k q l).eval x = aeval x (P e k) * (f e k q x - f e k q t) := by
    rw [B,eval_add,eval_mul,eval_map_algebraMap,eval_map_algebraMap,
      eval_add,eval_mul,eval_C,eval_C,eval_pow,eval_sub,eval_X,eval_one,
      value_eq he k q hx.le,show f e k q t = 1-2*l by linarith]
    have hp := (P_pos e k hx.le).ne'
    rw [mul_sub,mul_add,mul_add,mul_div_cancel₀ _ hp]
    simp only [div_eq_mul_inv]
    ring
  have h' := ((P e k).hasDerivAt_aeval t).fun_mul (hd.sub_const (f e k q t))
  have eq := (B e k q l).hasDerivAt t |>.unique (h'.congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono h))
  exact ⟨by simp [h t ht],by simpa using eq⟩

theorem B_descent (e k q : ℕ) (l : ℝ) :
    (B e k q (⟨l,mem_adjoin_simple_self ℚ l⟩ : ℚ⟮l⟯)).map (algebraMap ℚ⟮l⟯ ℝ) =
      B e k q l := by
  unfold B
  rw [Polynomial.map_add,Polynomial.map_map,Polynomial.map_mul,Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq,Polynomial.map_add,Polynomial.map_mul,
    map_C,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one,map_C,
    map_inv₀,map_natCast,map_sub,map_mul,map_ofNat,map_one]
  rfl


theorem value_mem (he : e ≤ 1) (ht : 0 ≤ t) (hl : 2*l = 1 - f e k q t) : l ∈ ℚ⟮t⟯ := by
  rw [value_eq he k q ht] at hl
  have hv : l = (1 - ((1-t)^2/q + aeval t (A k) / aeval t (P e k))) / 2 := by linarith
  have ev (p : ℚ[X]) : aeval t p ∈ ℚ⟮t⟯ :=
    (mem_adjoin_simple_iff ℚ _).mpr ⟨p,1,by simp⟩
  rw [hv]
  have two : (2 : ℝ) ∈ ℚ⟮t⟯ := by simp
  exact ℚ⟮t⟯.div_mem (ℚ⟮t⟯.sub_mem (one_mem _) (ℚ⟮t⟯.add_mem
    (ℚ⟮t⟯.div_mem (ℚ⟮t⟯.pow_mem (ℚ⟮t⟯.sub_mem (one_mem _)
      (mem_adjoin_simple_self ℚ t)) 2) (ℚ⟮t⟯.natCast_mem q))
    (ℚ⟮t⟯.div_mem (ev _) (ev _)))) two

/-- No irreducibility assumption is needed for the recovery. -/
theorem weight_recovery (he : e ≤ 1) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : IsMinOn (f e k q) (Set.Icc 0 1) t) :
    let l := Block.lag q (sizes e k)
    ℚ⟮l⟯ = ℚ⟮t⟯ ∧ (minpoly ℚ l).natDegree = (minpoly ℚ t).natDegree ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, IsMinOn (f e k q) (Set.Icc 0 1) u → u = t := by
  let v := Block.lag q (sizes e k)
  obtain ⟨lo,_,hd,_,hlt,hv⟩ := Block.lag_of_min hq (sizes_pos he k) ht hm
  change 2*v = 1 - f e k q t at hv
  have lt : 1-2*v < 1/(q:ℝ) := by rw [hv,sub_sub_cancel]; exact hlt
  obtain ⟨s,hc,hs⟩ := B_negative_roots he k hq lt
  have lead := B_top he k hq v
  obtain ⟨h0,h1⟩ := B_double he lo (q := q) (k := k) hd hv
  obtain ⟨htv,unique⟩ := recover_gcd lo _ _ (B_descent e k q v) lead.ne h0 h1 s hs
    (by rw [lead.1,hc])
  have hvt := value_mem he lo.le hv
  have hi : IsAlgebraic ℚ t := ⟨G e k q,(G_top he k hq).ne,critical_equation he hq ht hm⟩
  refine ⟨le_antisymm (adjoin_simple_le_iff.mpr hvt) (adjoin_simple_le_iff.mpr htv),
    degree_eq hvt htv hi.isIntegral,?_⟩
  intro u hu hmu
  obtain ⟨hu0,_,hdu,_,_,hvu⟩ := Block.lag_of_min hq (sizes_pos he k) hu hmu
  obtain ⟨a,b⟩ := B_double he hu0 (q := q) (k := k) hdu hvu
  exact unique u hu0 a b

theorem minimizing_weight (he : e ≤ 1) (k : ℕ) (hq : 0 < q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ aeval t (G e k q) = 0 ∧
      (minpoly ℚ (Block.lag q (sizes e k))).natDegree = (minpoly ℚ t).natDegree ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, IsMinOn (f e k q) (Set.Icc 0 1) u ↔ u = t) := by
  obtain ⟨t,lo,hi,hm,_⟩ := Block.lag_min hq (sizes_pos he k)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨lo.le,hi.le⟩
  obtain ⟨_,deg,hu⟩ := weight_recovery he hq (k := k) ht hm
  exact ⟨t,lo,hi,critical_equation he hq ht hm,deg,fun u h => ⟨hu u h,fun eq => eq.symm ▸ hm⟩⟩

end
end Jewel.Recovery
