module

public import Daisies.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Intermediate density bounds

Appendix A. Ordered averages include repeated vertices. All four-vertex
estimates are finite, with separate uniform caps on the link deficit and
link density. Only these two caps need to converge.
-/

@[expose] public section
noncomputable section
namespace Daisies
open Finset Filter Topology

def Xt (t : ℕ) : ℝ :=
  (t : ℝ)/2 + 13/2 - 1/(t : ℝ) + 1/(2*(t : ℝ)^2) + 4/((t - 1 : ℕ) : ℝ)

def Yt (t : ℕ) : ℝ :=
  (6*(t : ℝ) - 9)/8 + (1 - 1/(t : ℝ))*(4 - 1/(2*(t : ℝ))) - 4/((t - 1 : ℕ) : ℝ)^2

def quadBound (t : ℕ) : ℝ :=
  1 - 1/(t : ℝ) - 2/((t : ℝ) * (Xt t + Real.sqrt ((Xt t)^2 + 4 * Yt t)))

def ratBound (t : ℕ) : ℝ :=
  1 - 1/(t : ℝ) - 2/((t : ℝ) * ((t : ℝ) + 17))

namespace Intermediate
open scoped Classical
variable {V : Type*} [Fintype V] {t : ℕ}

private def av (f : V → ℝ) : ℝ := (∑ x, f x) / Fintype.card V

private theorem mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem eq {f g : V → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

private theorem swap (f : V → V → ℝ) :
    av (fun x => av (f x)) = av (fun y => av fun x => f x y) := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

private theorem add (f g : V → ℝ) :
    av (fun x => f x + g x) = av f + av g := by simp [av, sum_add_distrib, add_div]

private theorem sub (f g : V → ℝ) :
    av (fun x => f x - g x) = av f - av g := by simp [av, sum_sub_distrib, sub_div]

private theorem mul (a : ℝ) (f : V → ℝ) :
    av (fun x => a * f x) = a * av f := by simp [av, ← mul_sum, mul_div_assoc]

private theorem mul' (a : ℝ) (f : V → ℝ) :
    av (fun x => f x * a) = av f * a := by simp [av, ← sum_mul, div_mul_eq_mul_div]

private theorem const [Nonempty V] (a : ℝ) : av (fun _ : V => a) = a := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp [av, hn]

private theorem pair (f : V → V → ℝ) :
    av (fun x => av (f x)) = (∑ x, ∑ y, f x y) / (Fintype.card V : ℝ)^2 := by
  simp only [av, div_eq_mul_inv, ← sum_mul]
  ring

private theorem jensen [Nonempty V] (f : V → ℝ) :
    (av f)^2 ≤ av (fun x => (f x)^2) := by
  have h := mono (f := fun _ : V => 0)
    (g := fun x => f x ^ 2 - 2 * av f * f x + av f ^ 2)
    (fun x => by nlinarith [sq_nonneg (f x - av f)])
  rw [const, add, sub, mul, const] at h
  linarith

variable [DecidableEq V] (H : RGraph 3 V)

private def G (x y z : V) := I3Prop H x y z

private theorem sym (x : V) : ∀ ⦃y z⦄, G H x y z → G H x z y := by
  rintro y z ⟨hy, hz, h, he⟩
  exact ⟨hz, hy, h.symm, by rw [pair_comm]; exact he⟩

private theorem free (h : IsDaisyFree 3 t H) (x : V) : IsCliqueFree (t+1) (G H x) := by
  rintro ⟨K, hk, hK⟩
  apply h {x} (by simp)
  refine ⟨K, hk, fun y hy z hz hn => ?_⟩
  obtain ⟨h1,h2,h3,he⟩ := hK y hy z hz hn
  exact ⟨h3, by simpa using h1.symm, by simpa using h2.symm,
    by rw [insert_comm y z, pair_comm y x, insert_comm z x, pair_comm z y]; exact he⟩

private def B (x : V) (c : V → Fin t) (y z : V) : ℝ :=
  if c z = c y ∧ G H x y z then 1 else 0

private def M (x : V) (c : V → Fin t) (y z : V) : ℝ :=
  if c z ≠ c y ∧ ¬ G H x y z then 1 else 0

private def b (x : V) (c : V → Fin t) := av fun y => av (B H x c y)
private def m (x : V) (c : V → Fin t) := av fun y => av (M H x c y)
private def part (c : V → Fin t) : V → Option (Fin t) := fun y => some (c y)
private def v (c : V → Fin t) := vMass univ (part c)
private def p (t : ℕ) (x : V) := 1 - aParam t - dx H x

private theorem b_eq (x : V) (c : V → Fin t) :
    b H x c = bMass (G H x) univ (part c) := by
  rw [b, pair]
  simp [B, part, bMass, sum_boole]

private theorem m_eq (x : V) (c : V → Fin t) :
    m H x c = mMass (G H x) univ (part c) := by
  rw [m, pair]
  simp [M, part, mMass, sum_boole]

omit [DecidableEq V] in
private theorem full [Nonempty V] : uMass (univ : Finset V) = 1 := by
  simp [uMass, (show (Fintype.card V : ℝ) ≠ 0 by positivity)]

private theorem p_eq [Nonempty V] (x : V) : p H t x = pMass t (G H x) univ := by
  rw [pMass, full]
  simp [p, edgeMass, dx, I3]
  exact sum_congr rfl fun y _ => by congr 2; ext z; simp [G]

omit [DecidableEq V] in
private theorem supported (c : V → Fin t) : PartSupported univ (part c) := by
  simp [PartSupported, part]

/-- Recoloring y changes only its row and column. Their contributions
are equal by symmetry, and their intersection is a missing loop. -/
private theorem move (x : V) (c : V → Fin t)
    (hc : ∀ d : V → Fin t, b H x c ≤ b H x d) (y : V) (i : Fin t) :
    (∑ z, B H x c y z) ≤ ∑ z, if c z = i ∧ G H x y z then (1 : ℝ) else 0 := by
  let d := fun z => if z = y then i else c z
  let f := fun z => (if c z = i ∧ G H x y z then (1 : ℝ) else 0) - B H x c y z
  have hdiff (u w : V) : B H x d u w - B H x c u w =
      (if u = y then f w else 0) + (if w = y then f u else 0) := by
    by_cases hu : u = y <;> by_cases hw : w = y
    · subst u w
      simp [B, f, G, I3Prop]
    · subst u
      simp [B, f, d, hw]
    · subst w
      have he : G H x u y ↔ G H x y u := ⟨fun h => sym H x h, fun h => sym H x h⟩
      simp [B, f, d, hu, he, eq_comm (a := i), eq_comm (a := c y)]
    · simp [B, d, hu, hw]
  have hh := hc d
  have : Nonempty V := ⟨x⟩
  rw [b, b, pair, pair, div_le_div_iff_of_pos_right (by positivity)] at hh
  have hh' := sub_nonneg.mpr hh
  simp only [← sum_sub_distrib, hdiff, sum_add_distrib] at hh'
  simpa [f, sum_sub_distrib] using hh'

private theorem local_bound (ht : 1 ≤ t) (x : V) (c : V → Fin t)
    (hc : ∀ d : V → Fin t, b H x c ≤ b H x d) (y : V) :
    av (B H x c y) ≤ aParam t * av (I3 H x y) := by
  have h := sum_le_sum (s := univ) fun i _ => move H x c hc y i
  rw [sum_comm (f := fun i z => if c z = i ∧ G H x y z then (1 : ℝ) else 0),
    sum_const, card_fin, nsmul_eq_mul] at h
  have he (z : V) : (∑ i, if c z = i ∧ G H x y z then (1 : ℝ) else 0) = I3 H x y z := by
    by_cases hh : G H x y z <;> simp [hh, I3, show I3Prop H x y z ↔ G H x y z from Iff.rfl]
  simp_rw [he] at h
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [av, av, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [aParam, div_mul_eq_mul_div, one_mul, le_div_iff₀ ht', mul_comm]
  exact h

private structure Good (x : V) (c : V → Fin t) : Prop where
  internal : b H x c ≤ p H t x
  balance : m H x c + v c = p H t x + b H x c
  missing : m H x c + v c ≤ 2 * p H t x
  localDegree : ∀ y, av (B H x c y) ≤ aParam t * av (I3 H x y)

/-- Minimizing internal ordered edges maximizes crossing edges. Compare
with the greedy partition for the global bound, and recolor one vertex
at a time for the degree bound. -/
private theorem best (ht : 3 ≤ t) (h : IsDaisyFree 3 t H) (x : V) :
    ∃ c : V → Fin t, Good H x c := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨c, _, hc⟩ := univ.exists_min_image (b H x (t := t))
    ⟨fun _ => ⟨0, by omega⟩, mem_univ _⟩
  have hfree : IsCliqueFree (t + 1) (induced (G H x) univ) := by
    rintro ⟨K,hk,hK⟩
    exact free H h x ⟨K,hk,fun y hy z hz hn => (hK y hy z hz hn).2.2⟩
  obtain ⟨u,hs,_,_,_,hu,_⟩ := greedy_partition (by omega : 1 ≤ t) (sym H x)
    (fun _ hh => hh.2.2.1 rfl) hfree
  choose d hd using fun y => (hs y).mpr (mem_univ y)
  have hb : b H x c ≤ p H t x := by
    refine (hc d (mem_univ _)).trans ?_
    rw [b_eq, show part d = u from funext fun y => (hd y).symm, p_eq]
    exact (le_add_of_nonneg_right (show 0 ≤ vMass univ u from
      sum_nonneg fun _ _ => sq_nonneg _)).trans hu
  have he : m H x c + v c = p H t x + b H x c := by
    rw [m_eq, b_eq, p_eq]
    exact greedy_mass_identity (by omega) (supported c) _
  exact ⟨c,hb,he,by linarith only [he,hb],
    local_bound H (by omega) x c (fun d => hc d (mem_univ _))⟩

private theorem bpos (x : V) (c : V → Fin t) : 0 ≤ b H x c := by
  rw [b_eq, bMass]; positivity

private theorem mpos (x : V) (c : V → Fin t) : 0 ≤ m H x c := by
  rw [m_eq, mMass]; positivity

omit [DecidableEq V] in
private theorem vpos (c : V → Fin t) : 0 ≤ v c := by unfold v vMass; exact sum_nonneg fun _ _ => sq_nonneg _

private theorem density (x : V) : av (fun y => av (I3 H x y)) = dx H x := pair _

private theorem rot (w y z : V) : M3 H w y z = M3 H y z w := by
  rw [M3, M3, I3_symm H w, I3_swap23 H y]

private theorem miss (x y z : V) : M3 H x y z = if G H x y z then 0 else 1 := by
  by_cases h : G H x y z <;> simp [M3, I3, show I3Prop H x y z ↔ G H x y z from Iff.rfl, h]

variable (C : V → V → Fin t)

private def event (x w y z : V) : ℝ :=
  if EStar H (fun x => part (C x)) x y z w then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem same (c : V → Fin t) (y z : V) :
    samePart (part c) y z ↔ c y = c z := by simp [samePart, part, eq_comm]

private theorem eligible (ht : 3 ≤ t) (h : IsDaisyFree 3 t H) (x w : V) :
    (av (fun y => I3 H x w y - B H x (C x) w y)) ^ 2 ≤
      ((t-1 : ℕ) : ℝ)^2 * av (fun y => av (event H C x w y)) := by
  let S := fun i => univ.filter fun y =>
    C x y = i ∧ C x y ≠ C x w ∧ I3 H x y w = 1
  have hs (i) (y : V) : y ∈ S i ↔
      C x y = i ∧ C x y ≠ C x w ∧ I3 H x y w = 1 := by simp [S]
  have hn := neighborhood_count (by omega : 2 ≤ t) h x w (part (C x))
    (j := C x w) rfl (fun _ => 1) (fun _ => zero_le_one) S
    (by ext y; simp [hs]; tauto)
    (fun i y hy => ⟨congrArg some ((hs i y).mp hy).1, ((hs i y).mp hy).2.2⟩)
  have h1 (y : V) : (∑ i, if y ∈ S i then (1 : ℝ) else 0) =
      I3 H x w y - B H x (C x) w y := by
    rw [sum_eq_single (C x y)]
    · by_cases e : G H x w y <;> by_cases a : C x y = C x w <;>
        simp [hs, B, e, a, I3,
          show I3Prop H x w y ↔ G H x w y from Iff.rfl, show I3Prop H x y w ↔ G H x w y from
            ⟨fun u => sym H x u, fun u => sym H x u⟩]
    · intro i _ hi
      simp [hs, Ne.symm hi]
    · simp
  have h2 (y z : V) : (∑ i, if y ∈ S i then
      (if z ∈ S i then M3 H w y z else 0) else 0) = event H C x w y z := by
    rw [sum_eq_single (C x y)]
    · simp only [hs, event, EStar, same, eq_comm (a := C x z) (b := C x y), miss]
      by_cases hcy : C x y = C x z
      · by_cases e : G H w y z <;> by_cases a : C x z = C x w <;> simp [hcy, e, ite_and, a]
      · simp [hcy]
    · intro i _ hi
      simp [hs, Ne.symm hi]
    · simp
  have tot : (∑ i, ∑ _y ∈ S i, (1 : ℝ)) =
      ∑ y, (I3 H x w y - B H x (C x) w y) := by
    simp_rw [← h1]
    rw [sum_comm (f := fun y i => if y ∈ S i then (1 : ℝ) else 0)]
    simp
  have tot2 : (∑ i, ∑ y ∈ S i, ∑ z ∈ S i, (1 : ℝ) * 1 * M3 H w y z) =
      ∑ y, ∑ z, event H C x w y z := by
    simp_rw [← h2]
    conv_rhs =>
      arg 2; ext y
      rw [sum_comm]
    rw [sum_comm (f := fun y i => ∑ z, if y ∈ S i then
      (if z ∈ S i then M3 H w y z else 0) else 0)]
    simp [sum_ite_irrel]
  have hle := hn.2.trans hn.1
  have hq : 0 < t - 1 := by omega
  rw [tot, tot2, div_le_iff₀ (by positivity), mul_comm] at hle
  rw [pair, av, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- Equation (26) at one center, before replacing its internal density by the cap. -/
private theorem lower [Nonempty V] (ht : 3 ≤ t) (h : IsDaisyFree 3 t H) (x : V) :
    (dx H x - b H x (C x))^2 ≤
    ((t-1 : ℕ) : ℝ)^2 * av (fun w => av (fun y => av (event H C x w y))) := by
  have hle := (jensen _).trans (mono (eligible H C ht h x))
  simp only [sub, density, mul] at hle
  exact hle

/-! ### Disagreements -/

private def dis (y z x : V) : ℝ := if C x y = C x z ∧ C y x ≠ C y z then 1 else 0
private def r (y z : V) := av (dis C y z)
private def k (y : V) := av (r C y)
private def bp (y : V) := av fun x => av (B H x (C x) y)
private def rq (y : V) := av fun z => r C y z * qxy H y z

omit [DecidableEq V] in
private theorem rmem [Nonempty V] (y z : V) : 0 ≤ r C y z ∧ r C y z ≤ 1 := by
  constructor
  · rw [← const (V := V) 0]
    exact mono fun x => by unfold dis; split <;> norm_num
  · rw [← const (V := V) 1]
    exact mono fun x => by unfold dis; split <;> norm_num

private theorem weighted (ht : 3 ≤ t) (h : IsDaisyFree 3 t H) (y : V)
    (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    aParam t * (av f)^2 ≤ av (fun z => av fun w => f z * f w * M3 H y z w) := by
  have hw := weighted_turan_missing (G H y) (sym H y) (fun _ hh => hh.2.2.1 rfl)
    (by omega : 1 ≤ t) (free H h y) f hf
  have he (z w : V) : f z * f w * M3 H y z w =
      if ¬ G H y z w then f z * f w else 0 := by
    rw [miss]; by_cases e : G H y z w <;> simp [e]
  rw [pair, av, div_pow, ← mul_div_assoc, aParam, one_div, inv_mul_eq_div]
  simp_rw [he]
  exact div_le_div_of_nonneg_right hw (by positivity)

/-- Equation (27), with the actual deficit at y. -/
private theorem disagreement [Nonempty V] (ht : 3 ≤ t) (h : IsDaisyFree 3 t H) (y : V) :
    2 * rq H C y ≤ p H t y + 2 * aParam t * k C y + (1 - aParam t) * (k C y)^2 := by
  let R := r C y
  have hw := weighted H ht h y (fun z => 1 - R z) fun z => sub_nonneg.mpr (rmem C y z).2
  have hle := hw.trans (mono fun z => mono fun w =>
    show (1 - R z) * (1 - R w) * M3 H y z w ≤
      M3 H y z w - R z * M3 H y z w - R w * M3 H y w z + R z * R w by
      rw [show M3 H y w z = M3 H y z w by rw [M3, M3, I3_swap23 H y w]]
      rw [miss]
      split
      · simpa using mul_nonneg (rmem C y z).1 (rmem C y w).1
      · exact le_of_eq (by ring))
  have hmiss : av (fun z => av (M3 H y z)) = 1 - dx H y := by
    change av (fun z => av fun w => 1 - I3 H y z w) = _
    simp only [sub, const, density]
  have hswap : av (fun z => av fun w => R w * M3 H y w z) = rq H C y := by
    rw [swap]
    simp only [mul]
    rfl
  rw [sub, const] at hle
  simp only [add, sub, mul, mul'] at hle
  rw [hmiss, hswap] at hle
  change aParam t * (1 - k C y)^2 ≤ 1 - dx H y - rq H C y - rq H C y +
    k C y * k C y at hle
  unfold p
  linarith only [hle]

private theorem bp_nonneg (y : V) : 0 ≤ bp H C y := by
  unfold bp av B
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num)
    (by positivity)

private theorem bp_bound (hc : ∀ x, Good H x (C x)) (y : V) :
    bp H C y ≤ aParam t * dx H y := by
  have hh := mono fun x => (hc x).localDegree y
  rw [mul] at hh
  simp_rw [show ∀ x, I3 H x y = I3 H y x from fun x => funext (I3_symm H x y), density] at hh
  exact hh

private theorem k_bound (y : V) : k C y ≤ bp H C y + m H y (C y) := by
  rw [k, show r C y = fun z => av (dis C y z) from rfl, swap, bp, m, ← add]
  refine mono fun x => ?_
  rw [← add]
  refine mono fun z => ?_
  have he : G H y x z ↔ G H x y z := by
    simp only [G, I3Prop, insert_comm y x, ne_comm (a := y) (b := x), and_left_comm]
  unfold dis B M
  simp only [he, eq_comm (a := C x z) (b := C x y), ne_comm (a := C y z) (b := C y x)]
  by_cases a : C x y = C x z <;> by_cases d : C y x = C y z <;>
    by_cases g : G H x y z <;> simp [a, d, g]

private theorem bp_mean : av (bp H C) = av (fun y => b H y (C y)) :=
  swap (fun y x => av (B H x (C x) y))

private theorem apos (ht : 3 ≤ t) : 0 < aParam t := by unfold aParam; positivity
private theorem ale (ht : 3 ≤ t) : aParam t ≤ 1/3 := by
  unfold aParam
  gcongr
  exact_mod_cast ht

/-! ### Coordinate projections for the two charges -/

private def single (a u : ℝ) := a + Real.sqrt (1-a) * Real.sqrt u
private def double (a u : ℝ) := a + Real.sqrt (1/2-a) * Real.sqrt u

section Projections
omit [DecidableEq V]
variable [Nonempty V]

private theorem project (ht : 3 ≤ t) (c : V → Fin t) (f : Fin t → ℝ)
    (hf : ∑ i, f i = 1) :
    ∑ i, f i * partMass (part c) i ≤ aParam t +
      Real.sqrt ((∑ i, f i ^ 2) - aParam t) * Real.sqrt (v c) := by
  let a := aParam t
  let s := partMass (part c)
  have ha : (t : ℝ) * a = 1 := by
    have : (0 : ℝ) < t := by positivity
    simp [a, aParam, this.ne']
  have hs : ∑ i, s i = 1 := (sum_partMass (supported c)).trans full
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => f i - a) (fun i => s i - a)
  have hf' : (∑ i, (f i - a)^2) = (∑ i, f i^2) - a := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hf, sum_const, card_fin, nsmul_eq_mul]
    linear_combination a * ha
  have hv : (∑ i, (s i - a)^2) = v c := by rw [v, vMass, full, mul_one]
  rw [hf', hv] at hcs
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hf, hs, sum_const,
    card_fin, nsmul_eq_mul] at hcs
  change ∑ i, f i * s i ≤ a + Real.sqrt ((∑ i, f i ^ 2) - a) * Real.sqrt (v c)
  linarith only [hcs, congrArg (· * a) ha]

private theorem one_coord (ht : 3 ≤ t) (c : V → Fin t) (i : Fin t) :
    partMass (part c) i ≤ single (aParam t) (v c) := by
  have h := project ht c (fun j => if i = j then 1 else 0) (by simp)
  simpa [ite_mul, single, ite_pow] using h

private theorem two_coord (ht : 3 ≤ t) (c : V → Fin t) {i j : Fin t} (hij : i ≠ j) :
    partMass (part c) i + partMass (part c) j ≤ 2 * double (aParam t) (v c) := by
  let f := fun l => (if i = l then (1 : ℝ)/2 else 0) + (if j = l then (1 : ℝ)/2 else 0)
  have hf : (∑ l, f l) = 1 := by simp [f, sum_add_distrib]; norm_num
  have hf2 : (∑ l, f l ^ 2) = 1/2 := by
    have hl (l) : f l ^ 2 = (if i = l then 1/4 else 0) + (if j = l then 1/4 else 0) := by
      by_cases hi : i = l
      · subst l; norm_num [f, hij.symm]
      · by_cases hj : j = l <;> norm_num [f, hi, hj]
    simp_rw [hl, sum_add_distrib]
    simp; norm_num
  have h := project ht c f hf
  rw [hf2] at h
  simp only [f, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
    ↓reduceIte] at h
  unfold double
  linarith only [h]

end Projections

/-! ### Split the event at the opposite link -/

private def tag (c : V → Fin t) (z x : V) : ℝ := if c x = c z then 1 else 0
private def size (c : V → Fin t) (z : V) := partMass (part c) (c z)

omit [DecidableEq V] in
private theorem tag_mean (c : V → Fin t) (z : V) : av (tag c z) = size c z := by
  simp [av, tag, size, partMass, part, uMass]

/-- The three charges retain respectively a disagreement and a missing
triple, a missing cross pair, or an internal edge in the opposite link. -/
private theorem split_event (y x w z : V) :
    event H C x w y z ≤ dis C y z x * M3 H y z w +
      tag (C y) z x * M H y (C y) z w + B H y (C y) x w * tag (C y) x z := by
  have h1 : 0 ≤ dis C y z x * M3 H y z w := by
    rw [miss]; unfold dis; split_ifs <;> norm_num
  have h2 : 0 ≤ tag (C y) z x * M H y (C y) z w := by
    unfold tag M; split_ifs <;> norm_num
  have h3 : 0 ≤ B H y (C y) x w * tag (C y) x z := by
    unfold tag B; split_ifs <;> norm_num
  unfold event
  split
  · next he =>
      simp only [EStar, same, rot H w y z] at he
      obtain ⟨he, _, hi, _, hm⟩ := he
      by_cases hx : C y x = C y z
      · by_cases hw : C y w = C y z
        · have hg : G H y x w := by
            rw [I3_symm] at hi
            by_contra hn
            simp [I3, show ¬ I3Prop H y x w from hn] at hi
          have hh : B H y (C y) x w * tag (C y) x z = 1 := by simp [B, tag, hg, hx, hw]
          linarith only [hh,h1,h2]
        · have hn : ¬ G H y z w := by
            intro hg; rw [miss, ite_eq_left hg] at hm; norm_num at hm
          have hh : tag (C y) z x * M H y (C y) z w = 1 := by simp [tag, M, hx, hw, hn]
          linarith only [hh,h1,h3]
      · have hh : dis C y z x * M3 H y z w = 1 := by simp [dis, he, hx, hm]
        linarith only [hh,h2,h3]
  · exact add_nonneg (add_nonneg h1 h2) h3

private theorem cross_charge [Nonempty V] (ht : 3 ≤ t) (y : V) :
    av (fun z => av fun w => size (C y) z * M H y (C y) z w) ≤
      double (aParam t) (v (C y)) * m H y (C y) := by
  let c := C y
  let u := double (aParam t) (v c)
  have aux (z w : V) :
      size c z * M H y c z w + size c w * M H y c w z ≤ 2 * u * M H y c z w := by
    have he : G H y w z ↔ G H y z w := ⟨fun h => sym H y h, fun h => sym H y h⟩
    by_cases h : c w = c z
    · simp [M, h]
    by_cases g : G H y z w
    · simp [M, he, g]
    simpa [M, he, h, Ne.symm h, g, size, u] using two_coord ht c (Ne.symm h)
  have hh := mono fun z => mono (aux z)
  simp only [add, mul] at hh
  have hswap := swap (fun z w => size c z * M H y c z w)
  simp only [mul] at hswap
  rw [← hswap] at hh
  unfold m
  simp only [mul]
  linarith only [hh]

private theorem internal_charge [Nonempty V] (ht : 3 ≤ t) (y : V) :
    av (fun x => av fun w => B H y (C y) x w * size (C y) x) ≤
      single (aParam t) (v (C y)) * b H y (C y) := by
  rw [b, ← mul]
  refine mono fun x => ?_
  rw [← mul]
  refine mono fun w => ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right (one_coord ht (C y) (C y x))
  unfold B; split <;> norm_num

private def opp (y : V) := av fun x => av fun w => av (event H C x w y)

private theorem charges [Nonempty V] (ht : 3 ≤ t) (y : V) :
    opp H C y ≤ rq H C y + double (aParam t) (v (C y)) * m H y (C y) +
      single (aParam t) (v (C y)) * b H y (C y) := by
  have hh := mono fun x => mono fun w => mono (split_event H C y x w)
  simp only [add] at hh
  refine hh.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · apply le_of_eq
    simp_rw [swap (fun w z => dis C y z _ * M3 H y z w)]
    rw [swap]
    simp only [mul, mul']
    rfl
  · refine le_trans (le_of_eq ?_) (cross_charge H C ht y)
    rw [swap]
    apply Eq.trans _ (swap (fun w z => size (C y) z * M H y (C y) z w))
    refine eq fun w => ?_
    rw [swap]
    simp only [mul', tag_mean]
  · simp only [mul, tag_mean]
    exact internal_charge H C ht y

private theorem opp_mean :
    av (opp H C) = av (fun x => av fun w => av fun y => av (event H C x w y)) := by
  unfold opp
  rw [swap]
  exact eq fun x => swap _

/-! ### Eliminate the moments at finite order -/

private theorem radical {a : ℝ} (ha : a ≤ 1/3) :
    (Real.sqrt (1-a) + 2 * Real.sqrt (1/2-a))^2 ≤ 6-9*a := by
  have h1 := Real.sq_sqrt (show 0 ≤ 1-a by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 1/2-a by linarith)
  have h : 4 * (Real.sqrt (1-a) * Real.sqrt (1/2-a)) ≤ 3-4*a := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow, mul_pow, h1, h2]
    linarith
  linarith only [h,h1,h2]

private theorem complete {a P u : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) (hu : 0 ≤ u) :
    -2*a*u + (Real.sqrt (1-a) + 2*Real.sqrt (1/2-a)) * P * Real.sqrt u ≤
      (6-9*a)*P^2/(8*a) := by
  let c := Real.sqrt (1-a) + 2*Real.sqrt (1/2-a)
  have hc : c^2 * P^2 ≤ (6-9*a)*P^2 := mul_le_mul_of_nonneg_right (radical ha') (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have hs := sq_nonneg (4*a*Real.sqrt u - c*P)
  have he := congrArg (fun z => 16*a^2*z) (Real.sq_sqrt hu)
  dsimp [c] at hs hc
  linarith only [hs, he, hc]

variable {P D : ℝ}

private theorem bound_b (hc : ∀ x, Good H x (C x)) (hp : ∀ x, p H t x ≤ P) (y : V) :
    b H y (C y) ≤ P := (hc y).internal.trans (hp y)

private theorem bound_m (hc : ∀ x, Good H x (C x)) (hp : ∀ x, p H t x ≤ P) (y : V) :
    m H y (C y) ≤ 2*P := by
  linarith only [(hc y).missing, hp y, vpos (C y)]

variable [Nonempty V]

/-- Equation (28). The coefficient of the mean internal mass uses the
upper cap D on link densities. -/
private theorem moment (ht : 3 ≤ t) (hc : ∀ x, Good H x (C x))
    (hp : ∀ x, p H t x ≤ P) (hd : ∀ x, dx H x ≤ D) (hP : 0 ≤ P) (hD : 0 ≤ D) :
    av (fun y => (k C y)^2) ≤ aParam t * D * P + 8*P^2 := by
  have ha := apos ht
  have one (y : V) : (k C y)^2 ≤ (aParam t * D + 4*P)*bp H C y + 4*P^2 := by
    have hk : 0 ≤ k C y := by
      rw [← const (V := V) 0]
      exact mono fun z => (rmem C y z).1
    have h1 := (k_bound H C y).trans (add_le_add le_rfl (bound_m H C hc hp y))
    have h2 := (bp_bound H C hc y).trans (mul_le_mul_of_nonneg_left (hd y) ha.le)
    have h3 := mul_le_mul_of_nonneg_right h2 (bp_nonneg H C y)
    linarith only [pow_le_pow_left₀ hk h1 2, h3]
  have hh := mono one
  rw [add, mul, const, bp_mean] at hh
  have hb := mono (bound_b H C hc hp)
  rw [const] at hb
  linarith only [hh, mul_le_mul_of_nonneg_left hb
    (show 0 ≤ aParam t * D + 4*P by positivity)]

private def rhs (a P D : ℝ) :=
  P/2 + 6*a*P + (1-a)/2 * (a*D*P + 8*P^2) + (6-9*a)*P^2/(8*a)

/-- Complete the square separately at each center. The correction
a (b′ᵧ - bᵧ) vanishes upon averaging since the two means agree. -/
private theorem upper (ht : 3 ≤ t) (h : IsDaisyFree 3 t H)
    (hc : ∀ x, Good H x (C x)) (hp : ∀ x, p H t x ≤ P) (hd : ∀ x, dx H x ≤ D)
    (hP : 0 ≤ P) (hD : 0 ≤ D) :
    av (opp H C) ≤ rhs (aParam t) P D := by
  let a := aParam t
  have ha : 0 < a := apos ht
  have ha' : a ≤ 1/3 := ale ht
  have one (y : V) : opp H C y ≤ P/2 + 6*a*P + (1-a)/2 * (k C y)^2 +
      (6-9*a)*P^2/(8*a) + a*(bp H C y - b H y (C y)) := by
    have hb := bound_b H C hc hp y
    have hm := bound_m H C hc hp y
    have hs := charges H C ht y
    unfold single double at hs
    have hb' := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ Real.sqrt (1-a) * Real.sqrt (v (C y)) by positivity)
    have hm' := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ Real.sqrt (1/2-a) * Real.sqrt (v (C y)) by positivity)
    have he := congrArg (a * ·) (hc y).balance
    have hu := complete (P := P) ha ha' (vpos (C y))
    linarith only [hs, disagreement H C ht h y, mul_le_mul_of_nonneg_left (k_bound H C y) ha.le,
      hb', hm', he, hu, mul_le_mul_of_nonneg_left hb ha.le, hp y,
      mul_le_mul_of_nonneg_left (hp y) ha.le]
  have hh := mono one
  simp only [add, const, mul, sub, bp_mean, sub_self, mul_zero, add_zero] at hh
  refine hh.trans ?_
  unfold rhs
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (moment H C ht hc hp hd hP hD) (by linarith))) le_rfl

/-- Combine (26) with the upper count after permuting the four averages. -/
private theorem finite_bound (ht : 3 ≤ t) (h : IsDaisyFree 3 t H)
    (hp : ∀ x, p H t x ≤ P) (hd : ∀ x, dx H x ≤ D)
    (hs : 0 ≤ 1-aParam t-2*P) :
    (1-aParam t-2*P)^2 / ((t-1 : ℕ) : ℝ)^2 ≤ rhs (aParam t) P D := by
  choose c hc using best H ht h
  obtain ⟨x⟩ := ‹Nonempty V›
  have hP := (bpos H x (c x)).trans (bound_b H c hc hp x)
  have hD : 0 ≤ D := by
    refine le_trans ?_ (hd x)
    unfold dx I3
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
      (by positivity)
  have one (y : V) := (pow_le_pow_left₀ hs (show 1-aParam t-2*P ≤ dx H y - b H y (c y) by
    have hy := hp y
    unfold p at hy
    linarith only [hy, bound_b H c hc hp y]) 2).trans (lower H c ht h y)
  have hh := mono one
  rw [const, mul, ← opp_mean] at hh
  have hq : 0 < t - 1 := by omega
  rw [div_le_iff₀ (by positivity), mul_comm (rhs _ _ _)]
  exact hh.trans (mul_le_mul_of_nonneg_left (upper H c ht h hc hp hd hP hD) (sq_nonneg _))

/-- The uniform error is supplied by the cloning degree spread in Defs.
There is no limit exchange with a varying family of partitions. -/
private theorem limiting (ht : 3 ≤ t) :
    let d := 1-aParam t-piDaisy 3 t
    0 ≤ d ∧ (0 < 1-aParam t-2*d →
      (1-aParam t-2*d)^2 / ((t-1 : ℕ) : ℝ)^2 ≤ rhs (aParam t) d (piDaisy 3 t)) := by
  intro d
  have ht' : 2 ≤ t := by omega
  choose F hF hm using fun n => exists_exDaisy 3 n ht'
  let err (n : ℕ) := ⨆ x, |dx (F n) x - piDaisy 3 t|
  have he : Tendsto err atTop (𝓝 0) := tendsto_max_dx_sub_pi3 ht' F
    (Eventually.of_forall fun n => ⟨hF n, hm n⟩)
  let cap (n : ℕ) := d + err n
  let den (n : ℕ) := piDaisy 3 t + err n
  have hc : Tendsto cap atTop (𝓝 d) := by simpa using he.const_add d
  have hd : Tendsto den atTop (𝓝 (piDaisy 3 t)) := by simpa using he.const_add (piDaisy 3 t)
  have hab (n : ℕ) (x : Fin n) : |dx (F n) x - piDaisy 3 t| ≤ err n :=
    le_ciSup (Set.finite_range (fun y => |dx (F n) y - piDaisy 3 t|)).bddAbove x
  have hp (n : ℕ) (x : Fin n) : p (F n) t x ≤ cap n := by
    unfold p cap d
    linarith only [(abs_le.mp (hab n x)).1]
  have hx (n : ℕ) (x : Fin n) : dx (F n) x ≤ den n := by
    unfold den
    linarith only [(abs_le.mp (hab n x)).2]
  constructor
  · apply ge_of_tendsto hc
    filter_upwards [eventually_ge_atTop 1] with n hn
    let x : Fin n := ⟨0, hn⟩
    obtain ⟨c, hg⟩ := best (F n) ht (hF n) x
    exact (bpos (F n) x c).trans (hg.internal.trans (hp n x))
  · intro hs
    have hl := (hc.const_mul 2).const_sub (1-aParam t)
    have hu : Tendsto (fun n => rhs (aParam t) (cap n) (den n)) atTop
        (𝓝 (rhs (aParam t) d (piDaisy 3 t))) := by
      unfold rhs
      exact (((hc.div_const 2).add (hc.const_mul _)).add
        ((((hd.const_mul _).mul hc).add ((hc.pow 2).const_mul _)).const_mul _)).add
          (((hc.pow 2).const_mul _).div_const _)
    apply le_of_tendsto_of_tendsto ((hl.pow 2).div_const _) hu
    filter_upwards [hl.eventually (lt_mem_nhds hs), eventually_ge_atTop 1] with n hn hn'
    have : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
    exact finite_bound (F n) ht (hF n) (hp n) (hx n) hn.le

/-! ### Solving the quadratic -/

private theorem signs (ht : 3 ≤ t) : (t : ℝ)/2 < Xt t ∧ 0 < Yt t := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hq : (2 : ℝ) ≤ ((t-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t-1 by omega)
  have h1 : 1/(t : ℝ) ≤ 1/3 := ale ht
  have h2 : 1/(2*(t : ℝ)) ≤ 1/6 := by gcongr; linarith
  have h3 : 4/((t-1 : ℕ) : ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · unfold Xt
    linarith [show 0 ≤ 1/(2*(t : ℝ)^2) + 4/((t-1 : ℕ) : ℝ) by positivity]
  · unfold Yt
    linarith [mul_nonneg (show 0 ≤ 1-1/(t : ℝ) by linarith)
      (show 0 ≤ 4-1/(2*(t : ℝ)) by linarith)]

private def root (t : ℕ) := 2 / (Xt t + Real.sqrt ((Xt t)^2 + 4 * Yt t))
private def poly (t : ℕ) (g : ℝ) := Xt t * g + Yt t * g^2

private theorem root_spec (ht : 3 ≤ t) : 0 < root t ∧ poly t (root t) = 1 := by
  have hy := (signs ht).2
  have hx : 0 < Xt t := lt_trans (by positivity) (signs ht).1
  have hs := Real.sq_sqrt (show 0 ≤ (Xt t)^2 + 4*Yt t by positivity)
  unfold poly root
  constructor
  · positivity
  · field_simp
    linarith only [hs]

private theorem increasing (ht : 3 ≤ t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    poly t x < poly t y := by
  have hy := (signs ht).2
  have hX : 0 < Xt t := lt_trans (by positivity) (signs ht).1
  unfold poly
  gcongr

private theorem below (ht : 3 ≤ t) {g : ℝ} (h : poly t g < 1) : g < root t := by
  obtain ⟨hp,he⟩ := root_spec ht
  by_contra! hn
  rcases hn.eq_or_lt with h'|h'
  · rw [← h', he] at h; exact lt_irrefl _ h
  · linarith only [increasing ht hp.le h', he, h]

private theorem above (ht : 3 ≤ t) {g : ℝ} (hg : 0 ≤ g) (h : 1 < poly t g) :
    root t < g := by
  obtain ⟨_,he⟩ := root_spec ht
  by_contra! hn
  rcases hn.eq_or_lt with h'|h'
  · rw [h', he] at h; exact lt_irrefl _ h
  · linarith only [increasing ht hg h', he, h]

private theorem quad_eq (t : ℕ) : quadBound t = 1 - aParam t - root t / (t : ℝ) := by
  rw [quadBound, aParam, root, div_div, mul_comm (Xt t + _)]

set_option maxHeartbeats 1000000 in
private theorem polynomial_identity (ht : 3 ≤ t) (d : ℝ) :
    (t : ℝ)^2 * (rhs (aParam t) d (1-aParam t-d) -
      (1-aParam t-2*d)^2 / ((t-1 : ℕ) : ℝ)^2) = poly t (t*d) - 1 := by
  have hq : (0 : ℝ) < t-1 := by
    have : (3 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  unfold rhs poly Xt Yt aParam
  rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  field_simp
  ring

private theorem density_bound (ht : 3 ≤ t) : piDaisy 3 t ≤ quadBound t := by
  let a := aParam t
  let d := 1-a-piDaisy 3 t
  have ha : 0 < a := apos ht
  have ha' : a ≤ 1/3 := ale ht
  have ht' : (0 : ℝ) < t := by positivity
  obtain ⟨hd,hlim⟩ := limiting ht
  change 0 ≤ d at hd
  rw [quad_eq, le_sub_comm, div_le_iff₀ ht', mul_comm]
  change root t ≤ (t : ℝ)*d
  by_contra! hn
  have hlt := increasing ht (mul_nonneg ht'.le hd) hn
  rw [(root_spec ht).2] at hlt
  have hd' : d < 2*a^2 := by
    have hx := mul_le_mul_of_nonneg_right (signs ht).1.le (mul_nonneg ht'.le hd)
    have hy := mul_nonneg (signs ht).2.le (sq_nonneg ((t : ℝ)*d))
    unfold poly at hlt
    change d < 2*(1/(t : ℝ))^2
    rw [div_pow, one_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith only [hx,hy,hlt]
  have hs : 0 < 1-a-2*d := by nlinarith
  have hh := sub_nonneg.mpr (hlim hs)
  have hid := polynomial_identity ht d
  rw [show 1 - aParam t - d = piDaisy 3 t by unfold d a; ring] at hid
  linarith only [hlt, hid, mul_nonneg (sq_nonneg (t : ℝ)) hh]

end Intermediate
open Intermediate

/-- Theorem D, equation (29). -/
theorem theorem_D_quadratic {t r : ℕ} (ht : 3 ≤ t) (hr : 3 ≤ r) :
    piDaisy r t ≤ quadBound t :=
  (piDaisy_antitone (by decide : 3 ≤ 3) hr (by omega : 2 ≤ t)).trans (density_bound ht)

namespace Intermediate
variable {t : ℕ}

/-- Residual divided by the square of the rational test point. -/
private def residual (t : ℕ) : ℝ :=
  (t : ℝ)/4 + 101/8 + 51/(4*(t : ℝ)) - 19/(4*(t : ℝ)^2) -
    36/((t-1 : ℕ) : ℝ) + 4/((t-1 : ℕ) : ℝ)^2

private theorem residual_pos (ht : 3 ≤ t) :
    0 < 8*(t : ℝ)^2*((t-1 : ℕ) : ℝ)^2 * residual t := by
  rcases ht.eq_or_lt with h|h
  · subst t; norm_num [residual]
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
  have hq : (0 : ℝ) < t-1 := by linarith
  let s := (t : ℝ)-4
  have hs : 0 ≤ s := sub_nonneg.mpr ht'
  have he : 8*(t : ℝ)^2*((t-1 : ℕ) : ℝ)^2 * residual t =
      5714+10474*s+6139*s^2+1486*s^3+137*s^4+2*s^5 := by
    unfold residual s
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    field_simp
    ring
  rw [he]
  positivity

private theorem rat_eq (t : ℕ) :
    ratBound t = 1-aParam t - (2/((t : ℝ)+17))/(t : ℝ) := by
  rw [ratBound, aParam, div_div, mul_comm ((t : ℝ)+17)]

private theorem residual_eq (ht : 3 ≤ t) :
    1-poly t (2/((t : ℝ)+17)) = residual t * (2/((t : ℝ)+17))^2 := by
  unfold residual poly Xt Yt
  rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hq' : (0 : ℝ) < t-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  field_simp
  ring

end Intermediate

theorem quadBound_lt_ratBound {t : ℕ} (ht : 3 ≤ t) : quadBound t < ratBound t := by
  have hp := pos_of_mul_pos_right (residual_pos ht) (by positivity)
  have hlt : poly t (2/((t : ℝ)+17)) < 1 := by
    rw [← sub_pos, residual_eq ht]
    positivity
  rw [quad_eq, rat_eq]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (below ht hlt) (by positivity)) _

/-- Theorem D, equation (30). -/
theorem theorem_D_rational {t r : ℕ} (ht : 3 ≤ t) (hr : 3 ≤ r) :
    piDaisy r t < ratBound t :=
  (theorem_D_quadratic ht hr).trans_lt (quadBound_lt_ratBound ht)

theorem ratBound_lt_hou {t : ℕ} (ht : 3 ≤ t) :
    ratBound t < 1 - 1/(t : ℝ) - 1/(12 * (t : ℝ)^2) := by
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  unfold ratBound
  apply sub_lt_sub_left
  field_simp
  linarith

/-! ### Exact crossovers with Luo's bound -/

private theorem luo_split {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) :
    luoU r q = (1 - 1/(q : ℝ)) + (1 - 1/(q : ℝ))/((q : ℝ)^r-1) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hd : 0 < (q : ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ hq' (by omega))
  have he : (q : ℝ)^(r-1)*(q : ℝ) = (q : ℝ)^r := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [luoU, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  field_simp
  rw [← he]
  ring

/-- Strict decrease on the indicated tail, with a strict lower endpoint. -/
theorem luoU_antitone {q : ℕ} (hq : 2 ≤ q) :
    StrictAntiOn (fun r => luoU r q) (Set.Ici 3) ∧
    ∀ r, 3 ≤ r → 1 - 1/(q : ℝ) < luoU r q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < 1 - 1/(q : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hq')
  have hd (r : ℕ) (hr : 3 ≤ r) : 0 < (q : ℝ)^r-1 :=
    sub_pos.mpr (one_lt_pow₀ hq' (by omega))
  constructor
  · intro r hr s hs hrs
    change 3 ≤ r at hr
    change 3 ≤ s at hs
    dsimp
    rw [luo_split hq hr, luo_split hq hs]
    exact add_lt_add_right (div_lt_div_of_pos_left hp (hd r hr)
      (by linarith only [pow_lt_pow_right₀ hq' hrs])) _
  · intro r hr
    rw [luo_split hq hr]
    exact lt_add_of_pos_right _ (div_pos hp (hd r hr))

namespace Intermediate
variable {t : ℕ}

private def g3 (t : ℕ) : ℝ := ((t : ℝ)-1) / (((t : ℝ)-1)^2+((t : ℝ)-1)+1)
private def g4 (t : ℕ) : ℝ := ((t : ℝ)-1) / (((t : ℝ)-1)^2+1)

private theorem luo3_eq (ht : 3 ≤ t) :
    luoU 3 (t-1) = 1-aParam t-g3 t/(t : ℝ) := by
  have hq : (0 : ℝ) < t-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  change luoU 3 (qParam t) = _
  rw [luoU_three_eq_cStar ht, cStar, sParam, aParam, g3]
  push_cast [Nat.cast_sub (show 1 ≤ t by omega)]
  field_simp
  ring

private theorem luo4_eq (ht : 3 ≤ t) :
    luoU 4 (t-1) = 1-aParam t-g4 t/(t : ℝ) := by
  have hq : (1 : ℝ) < t-1 := by
    have : (3 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hd := sub_pos.mpr (one_lt_pow₀ hq (by decide : 4 ≠ 0))
  rw [luoU, Nat.cast_sub (by omega : 1 ≤ t-1), Nat.cast_sub (by omega : 1 ≤ t),
    Nat.cast_one, aParam, g4]
  norm_num
  field_simp
  ring

private theorem g3_small (ht : 3 ≤ t) (hu : t ≤ 15) :
    luoU 3 (t-1) < quadBound t := by
  have hq : (0 : ℝ) < t-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have h : 1 < poly t (g3 t) := by
    interval_cases t <;> norm_num [poly, Xt, Yt, g3]
  rw [quad_eq, luo3_eq ht]
  exact sub_lt_sub_left (div_lt_div_of_pos_right
    (above ht (by unfold g3; positivity) h) (by positivity)) _

private theorem g4_small (ht : 3 ≤ t) (hu : t ≤ 17) :
    luoU 4 (t-1) < quadBound t := by
  have hq : (0 : ℝ) < t-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have h : 1 < poly t (g4 t) := by
    interval_cases t <;> norm_num [poly, Xt, Yt, g4]
  rw [quad_eq, luo4_eq ht]
  exact sub_lt_sub_left (div_lt_div_of_pos_right
    (above ht (by unfold g4; positivity) h) (by positivity)) _

/-- At 18 and above the quadratic bound even beats the lower endpoint
of Luo's sequence. -/
private theorem uniform (ht : 18 ≤ t) :
    quadBound t < 1-1/((t-1 : ℕ) : ℝ) := by
  have ht' : (18 : ℝ) ≤ t := by exact_mod_cast ht
  have hq : (17 : ℝ) ≤ t-1 := by linarith
  have hq' : (0 : ℝ) < t-1 := by linarith
  have hx : Xt t < (t : ℝ)/2+7 := by
    rw [Xt, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have h1 : 4/((t : ℝ)-1) < 1/2 := by rw [div_lt_iff₀ hq']; linarith
    have h2 : 1/(2*(t : ℝ)^2) < 1/(t : ℝ) := by field_simp; linarith
    linarith
  have hy : Yt t < 3*(t : ℝ)/4+3 := by
    have h1 := ale (t := t) (by omega)
    unfold aParam at h1
    have h2 : (1-1/(t : ℝ))*(4-1/(2*(t : ℝ))) ≤ 1*4 := by
      have : 1/(2*(t : ℝ)) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
      gcongr <;> exact sub_le_self _ (by positivity)
    unfold Yt
    linarith [show 0 ≤ 4/((t-1 : ℕ) : ℝ)^2 by positivity]
  have hg : poly t (1/((t : ℝ)-1)) < 1 := by
    unfold poly
    field_simp
    nlinarith only [hy, mul_lt_mul_of_pos_right hx hq', ht', sq_nonneg ((t : ℝ)-18)]
  have he : 1-1/((t-1 : ℕ) : ℝ) = 1-aParam t-(1/((t : ℝ)-1))/(t : ℝ) := by
    rw [aParam, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    field_simp
    ring
  rw [quad_eq, he]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (below (by omega) hg) (by positivity)) _

end Intermediate

/-- Direct rational tests suffice through 17. The uniform endpoint
estimate handles the entire remaining tail. -/
theorem quadBound_crossover_r3 :
    (∀ t, 3 ≤ t → t ≤ 15 → luoU 3 (t-1) < quadBound t) ∧
    (∀ t, 16 ≤ t → quadBound t < luoU 3 (t-1)) := by
  refine ⟨fun _ ht hu => g3_small ht hu, ?_⟩
  intro t ht
  by_cases hu : 18 ≤ t
  · exact (uniform hu).trans ((luoU_antitone (by omega : 2 ≤ t-1)).2 3 le_rfl)
  have h : poly t (g3 t) < 1 := by
    have : t ≤ 17 := by omega
    interval_cases t <;> norm_num [poly, Xt, Yt, g3]
  rw [quad_eq, luo3_eq (by omega : 3 ≤ t)]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (below (by omega) h) (by positivity)) _

theorem quadBound_crossover_r_ge_4 :
    (∀ t r, 3 ≤ t → t ≤ 17 → 4 ≤ r → luoU r (t-1) < quadBound t) ∧
    (∀ t r, 18 ≤ t → 4 ≤ r → quadBound t < luoU r (t-1)) := by
  constructor
  · intro t r ht hu hr
    have hm := (luoU_antitone (by omega : 2 ≤ t-1)).1.antitoneOn
    exact (hm (show 4 ∈ Set.Ici 3 by decide)
      (show r ∈ Set.Ici 3 from by change 3 ≤ r; omega) hr).trans_lt (g4_small ht hu)
  · intro t r ht hr
    exact (uniform ht).trans ((luoU_antitone (by omega : 2 ≤ t-1)).2 r (by omega))

theorem ratBound_crossover_r3 :
    (∀ t, 3 ≤ t → t ≤ 16 → luoU 3 (t-1) < ratBound t) ∧
    (∀ t, 17 ≤ t → ratBound t < luoU 3 (t-1)) := by
  constructor
  · intro t ht hu
    rcases hu.eq_or_lt with h|h
    · subst t
      norm_num [luoU, ratBound]
    exact (g3_small ht (by omega)).trans (quadBound_lt_ratBound ht)
  · intro t ht
    have ht' : (17 : ℝ) ≤ t := by exact_mod_cast ht
    have hq : (0 : ℝ) < t-1 := by linarith
    rw [rat_eq, luo3_eq (by omega : 3 ≤ t)]
    apply sub_lt_sub_left
    apply div_lt_div_of_pos_right _ (by positivity)
    unfold g3
    field_simp
    nlinarith [sq_nonneg ((t : ℝ)-17)]

end Daisies
end
end
