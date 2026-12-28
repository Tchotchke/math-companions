import Colors
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset
noncomputable section
namespace Gate
set_option maxHeartbeats 800000
def target : ℝ := (35 + 13 * √13) / 486
def opt : ℝ := (7 - √13) / 9
def f (y : ℝ) := y * (1-y) * (1-3/4*y)
theorem irr : Irrational target := by
  have h : Irrational (√13) := by norm_num
  simpa [target] using ((h.natCast_mul (m := 13) (by decide)).natCast_add 35).div_natCast
    (m := 486) (by decide)

theorem opt_mem : 0 < opt ∧ opt < 1 := by
  unfold opt
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg 13]

theorem gap (y : ℝ) :
    target - f y = (y-opt)^2 * ((7+2*√13)/12-3/4*y) := by
  unfold target f opt
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  linear_combination ((21-2*√13-27*y)/972) * h

theorem best (y : ℝ) (hy : y ≤ 1) : f y ≤ target := by
  apply sub_nonneg.mp
  rw [gap]
  apply mul_nonneg (sq_nonneg _)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg 13]

variable {C : Type} [Fintype C]
open Classical in
def count (T : Rel C) : ℝ := ∑ a, ∑ b, ∑ c, if T a b c then (1:ℝ) else 0
def den (T : Rel C) := count T / (Fintype.card C : ℝ)^3

def middle (T : Rel C) (b : C) := ∃ a c, T a b c
def deep (T : Rel C) (b : C) := ∃ a c, middle T a ∧ T a b c
open Classical in
def Z (T : Rel C) (a : C) : ℝ := if middle T a then 0 else 1
open Classical in
def L (T : Rel C) (a : C) : ℝ := if middle T a ∧ ¬deep T a then 1 else 0
open Classical in
def H (T : Rel C) (a : C) : ℝ := if deep T a then 1 else 0

omit [Fintype C] in
theorem partition (T : Rel C) (a : C) : Z T a + L T a + H T a = 1 := by
  by_cases h : deep T a
  · have m : middle T a := by obtain ⟨i,j,_,p⟩ := h; exact ⟨i,j,p⟩
    simp [Z,L,H,h,m]
  by_cases m : middle T a <;> simp [Z,L,H,h,m]

theorem bound (T : Rel C) (no1 : ¬overlap T) (no2 : ¬walk T) :
    count T ≤ (∑ a, Z T a) * ((∑ b, L T b) + (∑ b, H T b)) * (∑ c, Z T c)
               + (∑ a, L T a) * (∑ b, H T b) * (∑ c, Z T c) := by
  classical
  have box (x y z : C → ℝ) :
      (∑ a, x a)*(∑ b, y b)*(∑ c, z c) = ∑ a, ∑ b, ∑ c, x a * y b * z c := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    conv_lhs => enter [2,a]; rw [sum_comm]
    rw [sum_comm]
  unfold count
  rw [← sum_add_distrib,box,box]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro c _
  by_cases t : T a b c
  · have mb : middle T b := ⟨a,c,t⟩
    have mc : ¬middle T c := by
      rintro ⟨i,j,p⟩
      exact no1 ⟨i,c,j,a,b,p,t⟩
    by_cases ma : middle T a
    · have db : deep T b := ⟨a,c,ma,t⟩
      have da : ¬deep T a := by
        rintro ⟨v,w,⟨i,j,s⟩,p⟩
        exact no2 ⟨i,v,j,a,w,b,c,s,p,t⟩
      simp [Z,L,H,t,ma,da,db,mc]
    · by_cases db : deep T b <;> simp [Z,L,H,t,ma,mb,mc,db]
  · simp only [t, ↓reduceIte]
    unfold Z L H
    split_ifs <;> norm_num

theorem numeric {x a b n : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (tot : x+a+b = n) :
    (x*(a+b)*x+a*b*x)/n^3 ≤ target := by
  apply le_trans _ (best ((a+b)/n) ((div_le_iff₀ hn).2 (by linarith)))
  unfold f
  have eq : 1 - (a+b)/n = x/n := by field_simp; linarith
  rw [eq]
  field_simp
  nlinarith [mul_nonneg hx (sq_nonneg (a-b)), congrArg (fun q => q*x*(a+b)) tot]

theorem oneSide (T : Rel C) (hn : 0 < Fintype.card C)
    (a : ¬overlap T) (b : ¬walk T) : den T ≤ target := by
  have pos : (0:ℝ) < Fintype.card C := by exact_mod_cast hn
  have tot : (∑ i, Z T i) + (∑ i, L T i) + (∑ i, H T i) = (Fintype.card C : ℝ) := by
    simp only [← sum_add_distrib, partition, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hx : 0 ≤ ∑ i, Z T i := sum_nonneg fun i _ => by unfold Z; split <;> norm_num
  exact le_trans (div_le_div_of_nonneg_right (bound T a b) (pow_nonneg pos.le 3))
    (numeric pos hx tot)

theorem reverseDen (T : Rel C) : den (rev T) = den T := by
  unfold den count rev
  congr 1
  rw [sum_comm]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]

theorem upper (T : Rel C) (hn : 0 < Fintype.card C) (bad : ¬ Good graph T) :
    den T ≤ target := by
  by_cases h : overlap T
  · rw [← reverseDen]
    exact oneSide (rev T) hn (fun g => bad (overlapsGood h g))
      (fun g => bad (revGood (walkGood g)))
  exact oneSide T hn h (fun g => bad (walkGood g))

def spectrum (F : List Triple) : Set ℝ :=
  {d | ∃ (D : Type) (_ : Fintype D) (T : Rel D),
    0 < Fintype.card D ∧ ¬Good F T ∧ den T = d}

variable {F : List Triple}
theorem restrictGood {D : Type} {G : List Triple} {T : Rel D} (sub : F ⊆ G)
    (g : Good G T) : Good F T := by
  obtain ⟨r,p,inj,test⟩ := g
  refine ⟨r,p,inj,?_⟩
  intro i j k e
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp e
  exact test i j k (List.mem_flatMap.mpr ⟨t,sub ht,h⟩)

theorem topBound (sub : F ⊆ graph) : ∀ d ∈ spectrum F, d ≤ target := by
  rintro d ⟨D,inst,T,hn,bad,rfl⟩
  exact upper T hn (fun g => bad (restrictGood sub g))

abbrev Copies (m k : Nat) := Fin m ⊕ Fin k ⊕ Fin k
def tag {m k : Nat} : Copies m k → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def liftP (m k : Nat) : Rel (Copies m k) := fun a b c => P (tag a) (tag b) (tag c)
theorem cloneCount (m k : Nat) : count (liftP m k) = (m:ℝ)*k*m*2+k*k*m := by
  classical
  simp [count, Fintype.sum_sum_type, liftP, P, tag]
  ring

theorem samples (bad : ¬ Good F P) {n k : Nat} (hn : 0 < (n:ℝ)) (hk : k ≤ n) :
    f ((k:ℝ)/n) ∈ spectrum F := by
  let m := 2*(n-k)
  have hm : (m:ℝ) = 2*((n:ℝ)-k) := by simp [m,Nat.cast_sub hk]
  have cd : Fintype.card (Copies m k) = 2*n := by simp [Copies]; omega
  refine ⟨Copies m k,inferInstance,liftP m k,?_,?_,?_⟩
  · rw [cd]
    exact Nat.mul_pos (by decide) (by exact_mod_cast hn)
  · exact fun h => bad (transfer h tag (fun _ _ _ he => he))
  · unfold den f
    rw [cloneCount,cd,hm]
    push_cast
    field_simp
    ring

theorem approximation (bad : ¬ Good F P) (ε : ℝ) (hp : 0 < ε) :
    ∃ d ∈ spectrum F, target ≤ d + ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (2/ε)
  have hn : (0:ℝ) < n := lt_trans (by positivity) h
  have step : 2/(n:ℝ) < ε := (div_lt_iff₀ hn).2 (by
    rw [div_lt_iff₀ hp] at h
    linarith)
  let k := ⌊(n:ℝ)*opt⌋₊
  have kl : (k:ℝ) ≤ n*opt := Nat.floor_le (mul_nonneg hn.le opt_mem.1.le)
  have ku : (n:ℝ)*opt < k+1 := Nat.lt_floor_add_one _
  have kn : k ≤ n := by
    have hkn : (k:ℝ) ≤ n := kl.trans (by nlinarith [opt_mem.2])
    exact_mod_cast hkn
  let y : ℝ := k / (n:ℝ)
  have yp : 0 ≤ y := by unfold y; positivity
  have yl : y ≤ opt := (div_le_iff₀ hn).2 (by linarith)
  have yu : opt-y ≤ 1/n := by
    unfold y
    field_simp
    linarith
  refine ⟨f y,samples bad hn kn,?_⟩
  have bd : (7+2*√13)/12-3/4*y ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]
  have sq : (y-opt)^2 ≤ opt-y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr yl) (show 0 ≤ 1-(opt-y) by linarith [opt_mem.2])]
  have loss := mul_le_mul_of_nonneg_left bd (sq_nonneg (y-opt))
  have scal : 2/(n:ℝ) = 2*(1/n) := by ring
  linarith [gap y]

theorem palette_value (bad : ¬ Good F P) (sub : F ⊆ graph) : sSup (spectrum F) = (35 + 13 * √13) / 486 := by
  change sSup (spectrum F) = target
  apply le_antisymm
  · exact Real.sSup_le (topBound sub) (by unfold target; positivity)
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨d,hd,near⟩ := approximation bad ε hp
  exact near.trans (add_le_add_left (le_csSup ⟨target,(topBound sub)⟩ hd) _)

end Gate
