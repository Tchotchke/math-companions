module

public import UniformStars.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Real.Sqrt

/-!
# The Reiher–Rödl–Schacht construction

All averaging below is over a finite set of colorings.
-/

@[expose] public section

open Finset
noncomputable section
namespace UniformStars

/-- Carry the size proof in the abbreviation so that typeclass search can
recover finiteness even in statements about `Pk k hk`. -/
abbrev PkColor (k : ℕ) (_ : 3 ≤ k) := ZMod (k - 1)

instance (k : ℕ) (hk : 3 ≤ k) : Fintype (PkColor k hk) :=
  letI : NeZero (k - 1) := ⟨by omega⟩
  ZMod.fintype _

private theorem color_card (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (PkColor k hk) = k - 1 :=
  @ZMod.card (k - 1) (inferInstance : Fintype (PkColor k hk))

def Pk (k : ℕ) (hk : 3 ≤ k) : Palette (PkColor k hk) where
  nonempty := ⟨0⟩
  allowed a b c := a ≠ b ∧ b ≠ c ∧ c ≠ a + 1
  decAllowed _ _ _ := inferInstance

theorem Pk_isStarBad (k : ℕ) (hk : 3 ≤ k) : IsStarBad k (Pk k hk) := by
  rintro ⟨c, φ, _, h⟩
  let label (i) := if i < c then φ i c + 1 else φ c i
  have sep (i j) (hij : i < j) (hi : i ≠ c) (hj : j ≠ c) : label i ≠ label j := by
    by_cases hjc : j < c
    · have he : φ i c ≠ φ j c := (h i j c hij hjc (by simp)).2.1
      simpa [label, hjc, hij.trans hjc] using he
    have hcj : c < j := by omega
    by_cases hic : i < c
    · have he : φ c j ≠ φ i c + 1 := (h i c j hic hcj (by simp)).2.2
      simpa [label, hic, hjc] using he.symm
    have he : φ c i ≠ φ c j := (h c i j (by omega) hij (by simp)).1
    simpa [label, hic, hjc] using he
  have hinj : Function.Injective (label ∘ c.succAbove) := by
    intro i j he
    apply c.succAbove_right_injective
    by_contra hne
    have hi := c.succAbove_ne i
    have hj := c.succAbove_ne j
    exact (lt_or_gt_of_ne hne).elim (fun hl => sep _ _ hl hi hj he)
      (fun hl => sep _ _ hl hj hi he.symm)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, color_card k hk] at hc
  omega

private theorem first_count (k : ℕ) (hk : 3 ≤ k) (a : PkColor k hk) :
    (∑ b, ∑ c, if (Pk k hk).allowed a b c then 1 else 0) =
      (k - 1 - 1) + (k - 1 - 2)^2 := by
  let _ : Fact (1 < k - 1) := ⟨by omega⟩
  have ha : a + 1 ≠ a := by
    have h1 : (1 : ZMod (k - 1)) ≠ 0 := one_ne_zero
    exact fun e => h1 (add_left_cancel (e.trans (add_zero a).symm))
  let s := (univ : Finset (PkColor k hk)).erase a
  have hs : a + 1 ∈ s := mem_erase.mpr ⟨ha, mem_univ _⟩
  let f (b : PkColor k hk) := ∑ c, if (Pk k hk).allowed a b c then (1 : ℕ) else 0
  have fa : f a = 0 := by simp [f, Pk]
  have count (b) (hb : b ∈ s) :
      f b = ((univ.erase (a + 1)).erase b).card := by
    have hba := (mem_erase.mp hb).1
    unfold f
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext c
    simp [Pk, hba.symm, eq_comm (a := b) (b := c)]
  have hc := color_card k hk
  change ∑ b, f b = _
  rw [← sum_erase_add _ _ (mem_univ a), fa, add_zero, ← add_sum_erase s f hs, count _ hs,
    erase_idem, card_erase_of_mem (mem_univ _), card_univ, hc]
  have hrest : ∑ b ∈ s.erase (a + 1), f b = (k - 1 - 2)^2 := by
    rw [sum_eq_card_nsmul (b := k - 1 - 2) (fun b hb => by
      obtain ⟨hne, hb'⟩ := mem_erase.mp hb
      rw [count _ hb', card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, hc]
      omega), card_erase_of_mem hs]
    simp [s, hc, sq]
    omega
  rw [hrest]

/-- Rotating the triple and incrementing the moved color preserves the predicate. -/
private theorem rotate_allowed (k : ℕ) (hk : 3 ≤ k) (a b c : PkColor k hk) :
    (Pk k hk).allowed a b c ↔ (Pk k hk).allowed b c (a + 1) := by
  simp only [Pk, ne_eq, add_left_inj]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

theorem Pk_link_counts (k : ℕ) (hk : 3 ≤ k) (t : PkColor k hk) :
    let r := k - 1
    let m := (r - 1) + (r - 2)^2
    (∑ b, ∑ c, if (Pk k hk).allowed t b c then 1 else 0) = m ∧
    (∑ a, ∑ c, if (Pk k hk).allowed a t c then 1 else 0) = m ∧
    (∑ a, ∑ b, if (Pk k hk).allowed a b t then 1 else 0) = m := by
  let f (a b c) := if (Pk k hk).allowed a b c then (1 : ℕ) else 0
  have shift (b c : PkColor k hk) : ∑ a, f a b c = ∑ a, f b c a := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a => ?_
    change f a b c = f b c (a + 1)
    unfold f
    simp only [rotate_allowed k hk a b c]
  have h₁ := first_count k hk t
  have h₂ : ∑ a, ∑ c, f a t c = (k - 1 - 1) + (k - 1 - 2)^2 := by
    rw [sum_comm]
    simp_rw [shift t]
    exact h₁
  refine ⟨h₁, h₂, ?_⟩
  change ∑ a, ∑ b, f a b t = _
  rw [sum_comm]
  exact (sum_congr rfl fun b _ => shift b t).trans h₂

/-- Expand in ℝ so that subtraction is ordinary subtraction also at r = 2. -/
theorem Pk_link_polynomial (k : ℕ) (hk : 3 ≤ k) :
    let r := k - 1
    (((r - 1) + (r - 2)^2 : ℕ) : ℝ) = (r : ℝ)^2 - 3 * (r : ℝ) + 3 := by
  dsimp only
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k - 1),
    Nat.cast_sub (by omega : 2 ≤ k - 1)]
  push_cast
  ring

private theorem link_value (k : ℕ) (hk : 3 ≤ k) :
    (((k - 1 - 1) + (k - 1 - 2)^2 : ℕ) : ℝ) =
      (Fintype.card (PkColor k hk) : ℝ)^2 * rho k := by
  have hr : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  have hn : ((k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  rw [color_card, Pk_link_polynomial k hk, rho]
  field_simp

theorem Pk_uniformDensity (k : ℕ) (hk : 3 ≤ k) : uniformDensity (Pk k hk) = rho k := by
  have hr : (0 : ℝ) < Fintype.card (PkColor k hk) := by
    exact_mod_cast Fintype.card_pos
  rw [uniformDensity_eq, div_eq_iff (by positivity)]
  have hc : (allowedTriples (Pk k hk)).card =
      Fintype.card (PkColor k hk) * ((k - 1 - 1) + (k - 1 - 2)^2) := by
    unfold allowedTriples
    rw [← Nat.cast_id (card _), ← sum_boole]
    simp only [Fintype.sum_prod_type, first_count, sum_const, card_univ, smul_eq_mul]
  rw [hc, Nat.cast_mul, link_value k hk]
  ring

private theorem rho_range (k : ℕ) (hk : 3 ≤ k) : rho k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rho
  -- Work with the numerator after clearing the positive denominator.
  have hh : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
  generalize ((k - 1 : ℕ) : ℝ) = t at hh ⊢
  have ht : 0 < t := by linarith
  constructor <;> field_simp <;> nlinarith [sq_nonneg (t - 2)]

namespace Lower

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n k : ℕ}
variable {P : Palette Ω} {d : ℝ}

private def score (P : Palette Ω) (d : ℝ) (a b c : Ω) : ℝ :=
  (if P.allowed a b c then 1 else 0) - d

private def Balanced (P : Palette Ω) (d : ℝ) : Prop :=
  ∀ t, (∑ b, ∑ c, score P d t b c) = 0 ∧ (∑ a, ∑ c, score P d a t c) = 0 ∧
    (∑ a, ∑ b, score P d a b t) = 0

omit [DecidableEq Ω] in
private theorem center_count (R : Ω → Ω → Prop) [DecidableRel R]
    (h : ((∑ a, ∑ b, if R a b then 1 else 0 : ℕ) : ℝ) = (Fintype.card Ω : ℝ)^2 * d) :
    (∑ a, ∑ b, ((if R a b then (1 : ℝ) else 0) - d)) = 0 := by
  push_cast at h
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h]
  ring

private theorem balanced_Pk (k : ℕ) (hk : 3 ≤ k) : Balanced (Pk k hk) (rho k) := by
  intro t
  obtain ⟨ha, hb, hc⟩ := Pk_link_counts k hk t
  unfold score
  exact ⟨center_count ((Pk k hk).allowed t) (by rw [ha, link_value k hk]),
    center_count (fun a c => (Pk k hk).allowed a t c) (by rw [hb, link_value k hk]),
    center_count (fun a b => (Pk k hk).allowed a b t) (by rw [hc, link_value k hk])⟩

/-- Sym2 includes diagonal pairs. Their colors are unused and contribute the
same multiplicity to every coloring of the distinct pairs. -/
private abbrev Coloring (n : ℕ) (Ω : Type) := Sym2 (Fin n) → Ω

private def pattern (P : Palette Ω) (c : Coloring n Ω) (x y z : Fin n) :=
  P.allowed (c s(x,y)) (c s(x,z)) (c s(y,z))

/-- Require the pattern in the increasing order of the three vertices. -/
private def graph (P : Palette Ω) (c : Coloring n Ω) : Hypergraph3 (Fin n) where
  I x y z := x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (x < y → y < z → pattern P c x y z) ∧ (x < z → z < y → pattern P c x z y) ∧
    (y < x → x < z → pattern P c y x z) ∧ (y < z → z < x → pattern P c y z x) ∧
    (z < x → x < y → pattern P c z x y) ∧ (z < y → y < x → pattern P c z y x)
  swap12 := fun ⟨a,b,e,h₁,h₂,h₃,h₄,h₅,h₆⟩ => ⟨a.symm,e,b,h₃,h₄,h₁,h₂,h₆,h₅⟩
  swap23 := fun ⟨a,b,e,h₁,h₂,h₃,h₄,h₅,h₆⟩ => ⟨b,a,e.symm,h₂,h₁,h₅,h₆,h₃,h₄⟩
  ne12 := fun h => h.1

private theorem increasing (c : Coloring n Ω) {x y z : Fin n} (h : x < y) (g : y < z) :
    (graph P c).I x y z ↔ pattern P c x y z := by
  refine ⟨fun e => e.2.2.2.1 h g, fun e =>
    ⟨h.ne, (h.trans g).ne, g.ne, fun _ _ => e, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    intro _ _ <;> omega

private theorem free (h : IsStarBad k P) (c : Coloring n Ω) : IsStarFree k (graph P c) := by
  rintro ⟨v, f, hv, hf⟩
  let g : Fin (k + 1) → Fin n := Fin.cons v f
  have hg : Function.Injective g :=
    Fin.cons_injective_of_injective (fun ⟨i, hi⟩ => hv i hi) f.injective
  let σ := Tuple.sort g
  let a := σ.symm 0
  let u := g ∘ σ
  have hu : StrictMono u := (Tuple.monotone_sort g).strictMono_of_injective
    (hg.comp σ.injective)
  have ha : u a = v := by simp [u, a, g]
  have leaf (i) (hi : i ≠ a) : ∃ b, u i = f b := by
    obtain ⟨b, hb⟩ := Fin.exists_succ_eq_of_ne_zero
      (show σ i ≠ 0 from fun he => hi (σ.injective (he.trans (σ.apply_symm_apply 0).symm)))
    exact ⟨b, by simp [u, ← hb, g]⟩
  have edge (i j) (hi : i ≠ a) (hj : j ≠ a) (hij : i < j) :
      (graph P c).I (u a) (u i) (u j) := by
    obtain ⟨b, hb⟩ := leaf i hi
    obtain ⟨e, he⟩ := leaf j hj
    have hne : b ≠ e := fun hbe => (hu hij).ne (by rw [hb, he, hbe])
    rw [ha, hb, he]
    exact hf b e hne
  apply h
  refine ⟨a, fun i j => c s(u i, u j), fun i j => congrArg c Sym2.eq_swap, ?_⟩
  intro i j l hij hjl hac
  apply (increasing (P := P) c (hu hij) (hu hjl)).mp
  simp only [mem_insert, mem_singleton] at hac
  rcases hac with rfl | rfl | rfl
  · exact edge j l hij.ne' (hij.trans hjl).ne' hjl
  · exact (graph P c).swap12 (edge i l hij.ne hjl.ne' (hij.trans hjl))
  · exact (graph P c).swap23 ((graph P c).swap12 (edge i j (hij.trans hjl).ne hjl.ne hij))

private def M (P : Palette Ω) (d : ℝ) (c : Coloring n Ω) (x y z : Fin n) : ℝ :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then (if (graph P c).I x y z then 1 else 0) - d else 0

private theorem M_bound (P : Palette Ω) (hd : d ∈ Set.Icc (0 : ℝ) 1) (c : Coloring n Ω)
    (x y z : Fin n) : |M P d c x y z| ≤ 1 := by
  unfold M
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hd.1, hd.2]

private theorem M_sorted (P : Palette Ω) (d : ℝ) (c : Coloring n Ω) {x y z : Fin n}
    (h : x < y) (g : y < z) :
    M P d c x y z = score P d (c s(x,y)) (c s(x,z)) (c s(y,z)) := by
  simp only [M, ite_eq_left (show x ≠ y ∧ x ≠ z ∧ y ≠ z from ⟨h.ne, (h.trans g).ne, g.ne⟩),
    increasing c h g, pattern, score]

private theorem M12 (P : Palette Ω) (d : ℝ) (c : Coloring n Ω) (x y z : Fin n) :
    M P d c x y z = M P d c y x z := by
  have h : (graph P c).I x y z ↔ (graph P c).I y x z :=
    ⟨(graph P c).swap12, (graph P c).swap12⟩
  have g : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (y ≠ x ∧ y ≠ z ∧ x ≠ z) := by omega
  simp only [M, h, g]

private theorem M23 (P : Palette Ω) (d : ℝ) (c : Coloring n Ω) (x y z : Fin n) :
    M P d c x y z = M P d c x z y := by
  have h : (graph P c).I x y z ↔ (graph P c).I x z y :=
    ⟨(graph P c).swap23, (graph P c).swap23⟩
  have g : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (x ≠ z ∧ x ≠ y ∧ z ≠ y) := by omega
  simp only [M, h, g]

/-- Express an entry as a function of its three colors. The last argument
is always the color of yz, even when x is the middle or last vertex. -/
private theorem entry_ordered (hb : Balanced P d) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y < z) :
    ∃ F : Ω → Ω → Ω → ℝ, (∀ t, ∑ a, ∑ b, F a b t = 0) ∧
      ∀ c : Coloring n Ω, M P d c x y z = F (c s(x,y)) (c s(x,z)) (c s(y,z)) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨score P d, fun t => (hb t).2.2, fun c => M_sorted P d c h hyz⟩
  rcases lt_or_gt_of_ne hxz with g | g
  · refine ⟨fun a b t => score P d a t b, fun t => (hb t).2.1, fun c => ?_⟩
    rw [M12, M_sorted P d c h g, Sym2.eq_swap (a := y) (b := x)]
  refine ⟨fun a b t => score P d t a b, fun t => (hb t).1, fun c => ?_⟩
  rw [M12, M23, M_sorted P d c hyz g, Sym2.eq_swap (a := y) (b := x),
    Sym2.eq_swap (a := z) (b := x)]

private theorem entry (hb : Balanced P d) (x y z : Fin n) :
    ∃ F : Ω → Ω → Ω → ℝ, (∀ t, ∑ a, ∑ b, F a b t = 0) ∧
      ∀ c : Coloring n Ω, M P d c x y z = F (c s(x,y)) (c s(x,z)) (c s(y,z)) := by
  by_cases hv : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · rcases lt_or_gt_of_ne hv.2.2 with hl | hl
    · exact entry_ordered hb hv.1 hv.2.1 hl
    obtain ⟨F, he, hf⟩ := entry_ordered hb hv.2.1 hv.1 hl
    refine ⟨fun a b t => F b a t, fun t => sum_comm.trans (he t), fun c => ?_⟩
    rw [M23, hf, Sym2.eq_swap (a := z) (b := y)]
  exact ⟨fun _ _ _ => 0, by simp, fun c => by simp only [M, ite_eq_right hv]⟩

open Function

section Resample

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [Fintype Ω] [DecidableEq Ω] in
private theorem exchange_inv (i : ι) :
    Involutive (fun p : (ι → Ω) × Ω => (update p.1 i p.2, p.1 i)) := by
  rintro ⟨c, a⟩
  simp [update_idem]

omit [DecidableEq Ω] in
/-- Exchanging the color at a coordinate with a spare color is a bijection. -/
private theorem resample (f : (ι → Ω) → ℝ) (i : ι) :
    (∑ c, ∑ a, f (update c i a)) = (Fintype.card Ω : ℝ) * ∑ c, f c := by
  let e := (exchange_inv (Ω := Ω) i).toPerm
  have h := Equiv.sum_comp e (fun p : (ι → Ω) × Ω => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact h

omit [DecidableEq Ω] in
private theorem cancel_two [Nonempty Ω] (f : (ι → Ω) → ℝ) (i j : ι)
    (h : ∀ c, ∑ a, ∑ b, f (update (update c i a) j b) = 0) : ∑ c, f c = 0 := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have he := resample (fun c => ∑ b, f (update c j b)) i
  simp only [h, sum_const_zero, resample] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hc)).resolve_left hc

end Resample

private def C (P : Palette Ω) (d : ℝ) (c : Coloring n Ω) (x x' : Fin n)
    (p : Fin n × Fin n) := M P d c x p.1 p.2 * M P d c x' p.1 p.2

private def B (P : Palette Ω) (d : ℝ) (c : Coloring n Ω) (x x' : Fin n) :=
  ∑ p, C P d c x x' p

private theorem C_bound (P : Palette Ω) (hd : d ∈ Set.Icc (0 : ℝ) 1) (c : Coloring n Ω)
    (x x' : Fin n) (p : Fin n × Fin n) : |C P d c x x' p| ≤ 1 := by
  rw [C, abs_mul]
  exact (mul_le_mul (M_bound P hd c _ _ _) (M_bound P hd c _ _ _) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

/-- For disjoint columns, only the first of the four factors uses xy and xz.
Average out those two colors with all other colors (including yz) fixed. -/
private theorem disjoint_zero (hb : Balanced P d) {x x' y z u v : Fin n}
    (hxx : x ≠ x') (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∑ c : Coloring n Ω, C P d c x x' (y,z) * C P d c x x' (u,v) = 0 := by
  by_cases hv : x ≠ y ∧ x ≠ z ∧ y ≠ z
  case neg => simp [C, M, hv]
  by_cases hv' : x' ≠ y ∧ x' ≠ z ∧ y ≠ z
  case neg => simp [C, M, hv']
  obtain ⟨hxy, hxz, hyz⟩ := hv
  let _ : Nonempty Ω := P.nonempty
  obtain ⟨F, hF, first⟩ := entry hb x y z
  apply cancel_two _ s(x,y) s(x,z)
  intro c
  let recolor (a b : Ω) := update (update c s(x,y) a) s(x,z) b
  have fixed (a b : Ω) (i j : Fin n) (h : s(i,j) ≠ s(x,y)) (g : s(i,j) ≠ s(x,z)) :
      recolor a b s(i,j) = c s(i,j) := by
    simp only [recolor, update_of_ne h, update_of_ne g]
  have other (a b : Ω) (i j l : Fin n)
      (h₁ : recolor a b s(i,j) = c s(i,j)) (h₂ : recolor a b s(i,l) = c s(i,l))
      (h₃ : recolor a b s(j,l) = c s(j,l)) :
      M P d (recolor a b) i j l = M P d c i j l := by
    obtain ⟨G, _, hG⟩ := entry hb i j l
    rw [hG, hG c, h₁, h₂, h₃]
  have hpair : s(x,y) ≠ s(x,z) := by simp only [ne_eq, Sym2.eq_iff]; omega
  have hkeep (a b : Ω) : recolor a b s(y,z) = c s(y,z) := by
    apply fixed <;> simp only [ne_eq, Sym2.eq_iff] <;> omega
  have prod (a b : Ω) :
      C P d (recolor a b) x x' (y,z) * C P d (recolor a b) x x' (u,v) =
        F a b (c s(y,z)) * M P d c x' y z * C P d c x x' (u,v) := by
    have hy : recolor a b s(x,y) = a := by simp only [recolor, update_of_ne hpair, update_self]
    have hz : recolor a b s(x,z) = b := update_self _ _ _
    have h₂ : M P d (recolor a b) x' y z = M P d c x' y z := by
      apply other a b _ _ _ _ _ (hkeep a b) <;> apply fixed <;>
        simp only [ne_eq, Sym2.eq_iff] <;> omega
    have rest (i : Fin n) (hi : i = x ∨ i = x') :
        M P d (recolor a b) i u v = M P d c i u v := by
      apply other <;> apply fixed <;> simp only [ne_eq, Sym2.eq_iff] <;> omega
    simp only [C, first, hy, hz, hkeep, h₂, rest x (.inl rfl), rest x' (.inr rfl)]
  change ∑ a, ∑ b, C P d (recolor a b) x x' (y,z) * C P d (recolor a b) x x' (u,v) = 0
  simp only [prod, ← sum_mul, hF, zero_mul]

/-! ## The off-diagonal second moment -/

private theorem expand_squares {α β : Type} [Fintype α] (t : Finset β) (f : α → β → ℝ) :
    (∑ a, (∑ b ∈ t, f a b)^2) =
      ∑ b ∈ t, ∑ b' ∈ t, ∑ a, f a b * f a b' := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Count intersections with multiplicity. Each of the four tests costs n. -/
private def overlap (p q : Fin n × Fin n) : ℝ :=
  (if p.1 = q.1 then 1 else 0) + (if p.1 = q.2 then 1 else 0) +
  (if p.2 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0)

private theorem first_delta (y : Fin n) :
    (∑ i, ∑ _j : Fin n, if y = i then (1 : ℝ) else 0) = n := by
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private theorem sum_overlap (p : Fin n × Fin n) : ∑ q, overlap p q = 4 * (n : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [overlap, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [first_delta, first_delta]
  ring

private theorem mixed_bound (hb : Balanced P d) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    {x x' : Fin n} (hxx : x ≠ x') (p q : Fin n × Fin n) :
    (∑ c : Coloring n Ω, C P d c x x' p * C P d c x x' q) ≤
      (Fintype.card (Coloring n Ω) : ℝ) * overlap p q := by
  obtain ⟨y,z⟩ := p
  obtain ⟨u,v⟩ := q
  by_cases h : y ≠ u ∧ y ≠ v ∧ z ≠ u ∧ z ≠ v
  · rw [disjoint_zero hb hxx h.1 h.2.1 h.2.2.1 h.2.2.2]
    simp [overlap, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have h1 : 1 ≤ overlap (y,z) (u,v) := by
    simp only [overlap]
    split_ifs <;> norm_num
    omega
  calc
    _ ≤ ∑ _c : Coloring n Ω, overlap (y,z) (u,v) := by
      refine sum_le_sum fun c _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul (C_bound P hd c _ _ _) (C_bound P hd c _ _ _)
        (abs_nonneg _) zero_le_one).trans (by rwa [one_mul])
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

private theorem second_moment (hb : Balanced P d) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    {x x' : Fin n} (hxx : x ≠ x') :
    (∑ c : Coloring n Ω, B P d c x x' ^ 2) ≤
      (Fintype.card (Coloring n Ω) : ℝ) * (4 * n ^ 3) := by
  unfold B
  rw [expand_squares univ (fun c p => C P d c x x' p)]
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => mixed_bound hb hd hxx p q).trans_eq ?_
  simp only [← mul_sum, sum_overlap, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul]
  ring

private theorem diagonal (P : Palette Ω) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (c : Coloring n Ω) (x : Fin n) : |B P d c x x| ≤ (n : ℝ)^2 := by
  unfold B
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => C_bound P hd c x x p).trans_eq ?_)
  simp [sq]

private theorem cauchy {α : Type} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a)^2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private theorem abs_moment (hb : Balanced P d) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    {x x' : Fin n} (hxx : x ≠ x') :
    (∑ c : Coloring n Ω, |B P d c x x'|) ≤
      (Fintype.card (Coloring n Ω) : ℝ) * (2 * n * Real.sqrt n) := by
  have h := cauchy univ (fun c : Coloring n Ω => |B P d c x x'|)
  simp only [sq_abs, card_univ] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (second_moment hb hd hxx)
    (Nat.cast_nonneg _)).trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private def budget (n : ℕ) : ℝ := (n : ℝ)^3 + 2 * n^3 * Real.sqrt n

private theorem good_outcome (hb : Balanced P d) (hd : d ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ c : Coloring n Ω, (∑ x, ∑ x', |B P d c x x'|) ≤ budget n := by
  let _ : Nonempty Ω := P.nonempty
  let bound (x x' : Fin n) : ℝ := (if x = x' then (n : ℝ)^2 else 0) + 2 * n * Real.sqrt n
  have row (x x' : Fin n) :
      (∑ c : Coloring n Ω, |B P d c x x'|) ≤
        (Fintype.card (Coloring n Ω) : ℝ) * bound x x' := by
    by_cases h : x = x'
    · subst x'
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun c _ => (diagonal P hd c x).trans ?_
      simp only [bound, ↓reduceIte]
      exact le_add_of_nonneg_right (by positivity)
    simpa only [bound, ite_eq_right h, zero_add] using abs_moment hb hd h
  have total : (∑ x, ∑ x', bound x x') = budget n := by
    simp [bound, sum_add_distrib, budget]
    ring
  have avg : (∑ c : Coloring n Ω, ∑ x, ∑ x', |B P d c x x'|) ≤
      ∑ _c : Coloring n Ω, budget n := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, ← total, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun x' _ => row x x'
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨c, hc⟩

/-! ## A single coloring works for every rectangle -/

private theorem subsum {α β : Type} [Fintype α] [Fintype β] (s : Finset α) (t : Finset β)
    {f : α → β → ℝ} (h : ∀ a b, 0 ≤ f a b) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) ≤ ∑ a, ∑ b, f a b :=
  (sum_le_sum fun a _ => sum_le_univ_sum_of_nonneg (s := t) (h a)).trans
    (sum_le_univ_sum_of_nonneg fun a => sum_nonneg fun b _ => h a b)

private theorem rectangle {c : Coloring n Ω}
    (hc : (∑ x, ∑ x', |B P d c x x'|) ≤ budget n)
    (X : Finset (Fin n)) (W : Finset (Fin n × Fin n)) :
    |∑ x ∈ X, ∑ p ∈ W, M P d c x p.1 p.2| ≤ (n : ℝ) * Real.sqrt (budget n) := by
  let f (p : Fin n × Fin n) (x : Fin n) := M P d c x p.1 p.2
  have hb : (∑ p, (∑ x ∈ X, f p x)^2) ≤ budget n := by
    rw [expand_squares X f]
    change (∑ x ∈ X, ∑ x' ∈ X, B P d c x x') ≤ budget n
    exact (sum_le_sum fun x _ => sum_le_sum fun x' _ => le_abs_self (B P d c x x')).trans
      ((subsum X X (fun x x' => abs_nonneg (B P d c x x'))).trans hc)
  have hw : (W.card : ℝ) ≤ (n : ℝ)^2 := by
    have h := W.card_le_univ
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
    exact_mod_cast h
  have hw' : (∑ p ∈ W, (∑ x ∈ X, f p x)^2) ≤ budget n :=
    (sum_le_univ_sum_of_nonneg (fun p => sq_nonneg (∑ x ∈ X, f p x))).trans hb
  have hp : 0 ≤ budget n := by unfold budget; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, sum_comm, mul_pow, Real.sq_sqrt hp]
  exact (cauchy W (fun p => ∑ x ∈ X, f p x)).trans
    (mul_le_mul hw hw' (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

private def repeats (x : Fin n) (p : Fin n × Fin n) : ℝ :=
  (if x = p.1 then 1 else 0) + (if x = p.2 then 1 else 0) +
    (if p.1 = p.2 then 1 else 0)

private theorem repeat_sum (X : Finset (Fin n)) (W : Finset (Fin n × Fin n)) :
    (∑ x ∈ X, ∑ p ∈ W, repeats x p) ≤ 3 * (n : ℝ)^2 := by
  have hn (x : Fin n) (p : Fin n × Fin n) : 0 ≤ repeats x p := by
    unfold repeats
    split_ifs <;> norm_num
  refine (subsum X W hn).trans_eq ?_
  simp only [Fintype.sum_prod_type, repeats, sum_add_distrib, sum_ite_eq, mem_univ,
    ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, first_delta]
  ring

private theorem pointwise (P : Palette Ω) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (c : Coloring n Ω) (x : Fin n) (p : Fin n × Fin n) :
    M P d c x p.1 p.2 + d - repeats x p ≤
      if (graph P c).I x p.1 p.2 then 1 else 0 := by
  by_cases h : x ≠ p.1 ∧ x ≠ p.2 ∧ p.1 ≠ p.2
  · simp only [M, ite_eq_left h, repeats, ite_eq_right h.1, ite_eq_right h.2.1,
      ite_eq_right h.2.2, add_zero, sub_add_cancel, sub_zero, le_refl]
  have hr : 1 ≤ repeats x p := by
    unfold repeats
    split_ifs <;> norm_num
    omega
  rw [M, ite_eq_right h]
  split <;> linarith [hd.2]

private theorem discrepancy {μ : ℝ} {c : Coloring n Ω}
    (hc : (∑ x, ∑ x', |B P d c x x'|) ≤ budget n) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hμ : (n : ℝ) * Real.sqrt (budget n) + 3 * (n : ℝ)^2 ≤ μ * n^3) :
    SatisfiesDotDash (graph P c) d μ := by
  intro X W
  have h := sum_le_sum (s := X) fun x _ => sum_le_sum (s := W) fun p _ => pointwise P hd c x p
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  apply le_trans _ h
  linarith only [(abs_le.mp (rectangle hc X W)).1, repeat_sum X W, hμ]

/-- It suffices to have n ≥ 1, μ n ≥ 6 and μ² √n ≥ 12. The two
error terms then each cost at most half the discrepancy allowance. -/
private theorem eventually_small (μ : ℝ) (hμ : 0 < μ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) * Real.sqrt (budget n) + 3 * (n : ℝ)^2 ≤ μ * n^3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (max (6 / μ) ((12 / μ^2)^2)))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN.le.trans (Nat.cast_le.mpr hn)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  obtain ⟨h₂, h₃⟩ := max_le_iff.mp h₂
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hs := Real.sq_sqrt hn₀
  have ht := Real.sqrt_nonneg (n : ℝ)
  have hs₁ : 1 ≤ Real.sqrt n := le_of_sq_le_sq (by rw [one_pow, hs]; exact h₁) ht
  have hs₂ : 12 / μ^2 ≤ Real.sqrt n := le_of_sq_le_sq (by rw [hs]; exact h₃) ht
  have hb : 4 * (1 + 2 * Real.sqrt n) ≤ μ^2 * n := by
    have htwelve := (div_le_iff₀ (sq_pos_of_pos hμ)).mp hs₂
    have hm := mul_le_mul_of_nonneg_right htwelve ht
    rw [mul_right_comm, ← sq, hs] at hm
    linarith
  have he : (n : ℝ) * Real.sqrt (budget n) ≤ μ * n^3 / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hp : 0 ≤ budget n := by unfold budget; positivity
    rw [mul_pow, Real.sq_sqrt hp]
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg hn₀ 5)]
  have hr := mul_le_mul_of_nonneg_right ((div_le_iff₀ hμ).mp h₂) (sq_nonneg (n : ℝ))
  linarith only [hr, he]

end Lower

open Lower in
theorem exists_starFree_dotDash (k : ℕ) (hk : 3 ≤ k) (μ : ℝ) (hμ : 0 < μ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Hypergraph3 (Fin n),
      IsStarFree k H ∧ SatisfiesDotDash H (rho k) μ := by
  obtain ⟨N, hN⟩ := eventually_small μ hμ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := good_outcome (balanced_Pk k hk) (rho_range k hk) n
  exact ⟨graph (Pk k hk) c, free (Pk_isStarBad k hk) c, discrepancy hc (rho_range k hk) (hN n hn)⟩

theorem rho_le_piDotDash (k : ℕ) (hk : 3 ≤ k) : rho k ≤ piDotDash k := by
  apply le_csSup (s := admissible k SatisfiesDotDash) ⟨1, fun _ hd => hd.1.2⟩
  refine ⟨rho_range k hk, fun μ hμ N => ?_⟩
  obtain ⟨M, hM⟩ := exists_starFree_dotDash k hk μ hμ
  exact ⟨max M N, le_max_right _ _, hM _ (le_max_left _ _)⟩

end UniformStars
