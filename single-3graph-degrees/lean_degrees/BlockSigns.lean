import BlockPolys

namespace Jewel.Recovery
noncomputable section
open Polynomial Filter

abbrev realPoly (p : ℚ[X]) : ℝ[X] := p.map (algebraMap ℚ ℝ)

theorem Leading.real {p : ℚ[X]} {n : ℕ} (h : Leading p n) : Leading (realPoly p) n := by
  rw [Leading,realPoly,natDegree_map,leadingCoeff_map]
  exact ⟨h.1, by simpa using (Rat.cast_pos (K := ℝ)).mpr h.2⟩

def pole (i : ℕ) : ℝ := -(1 / (i+1 : ℝ))

theorem pole_neg (i : ℕ) : pole i < 0 := neg_neg_of_pos (by positivity)

theorem pole_mono : StrictMono pole := by
  intro i j h
  unfold pole
  apply neg_lt_neg
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

theorem eval_factor (k : ℕ) (x : ℝ) :
    aeval x (factor k) = (k+1 : ℝ)*x+1 := by simp [factor]

theorem factor_pole (k : ℕ) : aeval (pole k) (factor k) = 0 := by
  rw [eval_factor,pole]; field_simp; ring

theorem Q_right (k : ℕ) {x : ℝ} (h : pole k < x) : 0 < aeval x (Q k) := by
  have pos : 0 < aeval x (factor k) := by
    rw [← factor_pole k,eval_factor,eval_factor]
    exact add_lt_add_left (mul_lt_mul_of_pos_left h (by positivity)) _
  induction k with
  | zero => exact pos
  | succ k ih =>
    rw [Q,map_mul]
    have lt := (pole_mono (Nat.lt_succ_self k)).trans h
    apply mul_pos pos (ih lt ?_)
    rw [← factor_pole k,eval_factor,eval_factor]
    exact add_lt_add_left (mul_lt_mul_of_pos_left lt (by positivity)) _

theorem at_pole (e k i : ℕ) (hi : i ≤ k) :
    aeval (pole i) (Q k) = 0 ∧
    0 < (-1 : ℝ)^(k-i) * aeval (pole i) (P e k) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    norm_num [P,Q,factor_pole]
  | succ k ih =>
    rw [Q,P,map_mul,map_add,map_mul,map_mul]
    rcases hi.eq_or_lt with rfl|lt
    · have h := Q_right k (pole_mono (Nat.lt_succ_self k))
      simp only [factor_pole, zero_mul,add_zero,tsub_self,pow_zero,one_mul,aeval_C]
      simp only [map_add,map_natCast,map_ofNat]
      exact ⟨trivial,by positivity⟩
    obtain ⟨hz,hp⟩ := ih (Nat.le_of_lt_succ lt)
    have hf : aeval (pole i) (factor (k+1)) < 0 := by
      rw [← factor_pole (k+1),eval_factor,eval_factor]
      exact add_lt_add_left (mul_lt_mul_of_pos_left (pole_mono lt) (by positivity)) _
    simp only [hz,mul_zero,zero_add,show k+1-i = k-i+1 by omega,pow_succ]
    refine ⟨trivial,?_⟩
    convert mul_pos (neg_pos.mpr hf) hp using 1
    ring

private theorem crossing (R : ℝ[X]) {x y a : ℝ} (h : x < y)
    (hx : a * R.eval x < 0) (hy : 0 < a * R.eval y) :
    ∃ z, x < z ∧ z < y ∧ R.eval z = 0 := by
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Ioo h.le
    (f := fun z => a * R.eval z) (continuous_const.mul (continuous_iff_continuousAt.mpr fun z => (R.hasDerivAt z).continuousAt)).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (a * R.eval x) (a * R.eval y) from ⟨hx,hy⟩)
  exact ⟨z,hz.1,hz.2,(mul_eq_zero.mp hzero).resolve_left (by intro e; simp [e] at hy)⟩

/-- Use the k open intervals between the k+1 finite sample points. -/
theorem gap_roots (R : ℝ[X]) (k : ℕ)
    (h : ∀ i ≤ k, 0 < (-1 : ℝ)^(k-i) * R.eval (pole i)) :
    ∃ s : Finset ℝ, s.card = k ∧ ∀ x ∈ s, pole 0 < x ∧ x < pole k ∧ R.eval x = 0 := by
  induction k generalizing R with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    have flip (i : ℕ) (hi : i ≤ k) : 0 < (-1 : ℝ)^(k-i) * eval (pole i) (-R) := by
      have p := h i (by omega)
      rwa [eval_neg,mul_neg,← neg_mul,← mul_neg_one,← pow_succ,← show k+1-i = k-i+1 by omega]
    obtain ⟨s,hc,hs⟩ := ih (-R) flip
    have hn : 1 * R.eval (pole k) < 0 := by simpa using flip k le_rfl
    obtain ⟨z,hz,hu,hr⟩ := crossing R (pole_mono (Nat.lt_succ_self k)) hn
      (by simpa using h (k+1) le_rfl)
    have nz : z ∉ s := fun a => (hs z a).2.1.not_ge hz.le
    refine ⟨insert z s,by rw [Finset.card_insert_of_notMem nz,hc],?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨lt_of_le_of_lt (pole_mono.monotone (Nat.zero_le _)) hz,hu,hr⟩
    obtain ⟨a,b,c⟩ := hs x hx
    exact ⟨a,b.trans (hz.trans hu),by simpa using c⟩

/-- If the leading sign at the left end is opposite, include the unbounded gap. -/
theorem extra_root (R : ℝ[X]) (k : ℕ)
    (h : ∀ i ≤ k, 0 < (-1 : ℝ)^(k-i) * R.eval (pole i))
    (hc : 0 < R.leadingCoeff) (hd : R.natDegree = k+1 ∨ R.natDegree = k+3) :
    ∃ s : Finset ℝ, s.card = k+1 ∧ ∀ x ∈ s, x < 0 ∧ R.eval x = 0 := by
  have hn : ∀ᶠ x in atBot, 0 < -((-1 : ℝ)^k) * R.eval x := by
    apply (Asymptotics.IsEquivalent.refl.mul R.isEquivalent_atBot_lead).eventually_pos
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    change 0 < -((-1:ℝ)^k) * (R.leadingCoeff * x^R.natDegree)
    have hpos := pow_pos (neg_pos.mpr hx) k
    rw [neg_eq_neg_one_mul x, mul_pow] at hpos
    rcases hd with hd|hd
    · rw [hd,pow_succ]
      convert mul_pos (mul_pos hpos hc) (neg_pos.mpr hx) using 1
      ring
    · rw [hd,pow_add]
      convert mul_pos (mul_pos hpos hc) (pow_pos (neg_pos.mpr hx) 3) using 1
      ring
  obtain ⟨x,hx,hneg⟩ := ((eventually_lt_atBot (pole 0)).and hn).exists
  rw [neg_mul,neg_pos] at hneg
  obtain ⟨z,_,hz,hr⟩ := crossing R hx hneg (by simpa using h 0 (Nat.zero_le k))
  obtain ⟨s,hc',hs⟩ := gap_roots R k h
  have nz : z ∉ s := fun a => (hs z a).1.not_ge hz.le
  refine ⟨insert z s,by rw [Finset.card_insert_of_notMem nz,hc'],?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact ⟨hz.trans (pole_neg _),hr⟩
  · exact ⟨(hs y hy).2.1.trans (pole_neg _),(hs y hy).2.2⟩

end
end Jewel.Recovery
