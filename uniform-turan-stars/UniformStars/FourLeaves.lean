module

public import UniformStars.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-!
# Four leaves

Sections 4–5 and Appendix A. The finite calculation uses signed integer
arithmetic and a proved radix encoding, checked by kernel reduction.
-/

@[expose] public section

open Finset
namespace UniformStars

/-! ## Appendix A. Pair types and the integer score -/

def gArr (m : Fin 64) : ℤ :=
  (![10, 2, 15, 8, 6, -16, 4, -7, -10, -20, 2, -12, -18, -35, -1, -19,
    15, 14, 18, 12, -4, -6, 6, -3, -4, -8, 10, -4, -5, -21, 2, -10,
    18, 3, 14, 7, 4, -13, 7, -2, 2, -16, 11, -10, -8, -40, 14, -10,
    20, 12, 28, 21, 9, -11, 20, 3, 11, -15, 15, 0, -3, -17, 11, -4] : Fin 64 → ℤ) m

def hArr (m : Fin 64) : ℤ :=
  (![14, -4, -2, -11, 15, -7, -6, -18, 16, 12, 5, 1, 23, -1, 2, 0,
    14, -3, 3, -18, 18, 9, 13, 6, 18, 11, 19, 7, 29, 9, 18, 10,
    -2, -24, -10, -20, -7, -16, -6, -17, -2, -8, -2, -2, -5, -13, 0, -10,
    0, -12, -6, -25, 9, -2, 3, -7, 15, 0, 8, -2, 7, 6, 9, 2] : Fin 64 → ℤ) m

def LArr (m : Fin 64) : ℤ :=
  (![0, 0, 0, 0, 18, 27, 15, 24, 0, 0, 0, 0, 20, 27, 15, 16,
    0, 0, 0, 0, 18, 22, 18, 30, 0, 0, 0, 0, 20, 19, 23, 20,
    0, 0, 0, 0, 14, 24, 16, 20, 0, 0, 0, 0, 6, 11, 5, 10,
    0, 0, 0, 0, 18, 23, 18, 23, 0, 0, 0, 0, 19, 24, 11, 18] : Fin 64 → ℤ) m

def RArr (m : Fin 64) : ℤ :=
  (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 2, 4, 3, 10, 10, 10, 7, 7, 8, 6, 2, 9, 8, 12, 10,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 6, 3, 5, 2, 9, 8, 11, 3, 6, 5, 4, 10, 8, 6, 9] : Fin 64 → ℤ) m

def flip64 (m : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (2 * (m.val &&& 21) + (m.val &&& 42) / 2)

def rev64 (m : Fin 64) : Fin 64 :=
  flip64 (Fin.ofNat 64 (4 * (m.val &&& 3) + (m.val &&& 12) / 4 + (m.val &&& 48)))

def mass64 (m : Fin 64) : ℤ :=
  if m.val &&& 3 = 0 then 0 else if m.val &&& 3 = 3 then 4 else 3

def M0 : Fin 64 := 48
def M1 : Fin 64 := 47
def M2 : Fin 64 := 31

/-- The nine triples (Mₛ, Mₜ, Mₜ₋ₛ), listed by their first coordinate. -/
def isCoherent (a b c : Fin 64) : Bool :=
  (a == M0 && ((b == M0 && c == M0) || (b == M1 && c == M1) || (b == M2 && c == M2))) ||
  (a == M1 && ((b == M0 && c == M2) || (b == M1 && c == M0) || (b == M2 && c == M1))) ||
  (a == M2 && ((b == M0 && c == M1) || (b == M1 && c == M2) || (b == M2 && c == M0)))

set_option maxRecDepth 4096 in
theorem four_leaves_support : ∀ m : Fin 64, 0 ≤ LArr m ∧ 0 ≤ RArr m ∧
    (LArr m > 0 → (m.val &&& 4) ≠ 0) ∧ (RArr m > 0 → (m.val &&& 16) ≠ 0) := by
  decide +kernel

namespace Four

abbrev Test := Fin 64 → ℤ
abbrev Eval := Test → ℤ

def unitTest : Test := fun _ => 1
def atType (a : Fin 64) : Eval := fun f => f a
def bit (k : ℕ) (m : Fin 64) : ℤ := if m.val &&& k = 0 then 0 else 1
def massB (m : Fin 64) : ℤ := mass64 (Fin.ofNat 64 (m.val / 4))

/-- Multilinear form of the score. At three point evaluations this is W.
For a whole slice the last two arguments evaluate radix polynomials. -/
def scoreForm (a b c : Eval) : ℤ :=
  4800 * a (bit 1) * b (bit 16) * c (bit 4) -
  1600 * a unitTest * b unitTest * c unitTest +
  4 * a gArr * b gArr * c unitTest +
  6 * a hArr * b hArr * c unitTest +
  3 * a LArr * b LArr * c (fun m => 2 - massB m) +
  3 * a RArr * b RArr * c (fun m => 2 - mass64 m) +
  12 * a LArr * b RArr * c (fun m => 1 - 2 * bit 16 m)

def reindex (f : Fin 64 → Fin 64) (a : Eval) : Eval := fun g => a (fun m => g (f m))

def bothForm (a b c : Eval) : ℤ :=
  scoreForm a b c + scoreForm (reindex rev64 a) (reindex rev64 b) (reindex rev64 c)

def totalForm (a b c : Eval) : ℤ :=
  let x := reindex flip64 a
  let y := reindex flip64 b
  let z := reindex flip64 c
  bothForm a b c + bothForm b a z + bothForm x c b +
    bothForm c x y + bothForm y z a + bothForm z y x

end Four

open Four

def score64 (a b c : Fin 64) : ℤ := scoreForm (atType a) (atType b) (atType c)
def total64 (a b c : Fin 64) : ℤ := totalForm (atType a) (atType b) (atType c)

namespace Four

/- For fixed a, sum the score with coefficient
   2^(1536*(63-b) + 24*(63-c)) at (b,c). Each summand in scoreForm is a
   product of three one-variable functions. Thus evaluating the form on
   two packed vectors computes the entire slice (total_pack below). -/
def pack (d : ℕ) (f : Test) : ℕ → ℤ
  | 0 => 0
  | n+1 => (2^d : ℕ) * pack d f n + f (Fin.ofNat 64 n)

def plane (d : ℕ) : Eval := fun f => pack d f 64

def mask : ℤ := plane 1536 (fun _ => plane 24 (fun _ => 8388608))

def adjust (a : Fin 64) : ℤ :=
  if a == M0 || a == M1 || a == M2 then
    plane 1536 (fun b => plane 24 (fun c => if isCoherent a b c then 216 else 0))
  else 0

def baseline : ℤ := plane 1536 (fun _ => plane 24 (fun _ => 8388823))

/-- Bit 23 is clear exactly when the biased entry is below 2^23.
The bias is 2^23 + 215, with 216 subtracted on coherent entries.
Thus an incoherent score must be at most -216. We check the coherent
equalities separately. -/
def checkSlice (a : Fin 64) : Bool :=
  let x := baseline + totalForm (atType a) (plane 1536) (plane 24) - adjust a
  (x.toNat &&& mask.toNat) == 0

section Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Each row consists of 64 signed polynomial coefficients, biased into
[0,2^24). A mask tests bit 23 in every entry. The row radix in the
second application is 2^(24*64). -/

private def Fits (d : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ z < (2^d : ℕ)

private theorem pack_fits {d : ℕ} {f : Test} (h : ∀ i, Fits d (f i)) (n : ℕ) :
    Fits (d*n) (pack d f n) := by
  unfold Fits
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := h (Fin.ofNat 64 n)
    rw [pack, Nat.mul_succ, pow_add, Nat.cast_mul]
    refine ⟨add_nonneg (mul_nonneg (by positivity) ih.1) h₁, ?_⟩
    have ht := mul_le_mul_of_nonneg_left (show pack d f n + 1 ≤ (2^(d*n) : ℕ) by
      exact ih.2) (show (0 : ℤ) ≤ (2^d : ℕ) by positivity)
    linarith

private theorem unpack {d : ℕ} {f g : Test} (hf : ∀ i, Fits d (f i))
    (hg : ∀ i, Fits d (g i)) (n : ℕ)
    (h : (pack d f n).toNat &&& (pack d g n).toNat = 0)
    (i : Fin 64) (hi : i.val < n) : (f i).toNat &&& (g i).toNat = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have splitDigit (u : Test) (hu : ∀ j, Fits d (u j)) :
        (pack d u (n+1)).toNat / 2^d = (pack d u n).toNat ∧
        (pack d u (n+1)).toNat % 2^d = (u (Fin.ofNat 64 n)).toNat := by
      obtain ⟨hx, hy⟩ := hu (Fin.ofNat 64 n)
      have hz := (pack_fits hu n).1
      have hv : (u (Fin.ofNat 64 n)).toNat < 2^d := by omega
      rw [pack, Int.toNat_add (mul_nonneg (by positivity) hz) hx, Int.toNat_mul
        (by positivity) hz, Int.toNat_natCast, Nat.add_comm, Nat.add_mul_div_left _ _
          (by positivity), Nat.div_eq_of_lt hv, zero_add, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hv]
      exact ⟨rfl, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · apply ih _ hi
      rw [← (splitDigit f hf).1, ← (splitDigit g hg).1, ← Nat.and_div_two_pow, h, Nat.zero_div]
    · have he : Fin.ofNat 64 n = i := by
        subst n
        exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [← he, ← (splitDigit f hf).2, ← (splitDigit g hg).2, ← Nat.and_mod_two_pow,
        h, Nat.zero_mod]

private theorem plane_add (d : ℕ) (f g : Test) :
    plane d (fun i => f i + g i) = plane d f + plane d g := by
  suffices ∀ n, pack d (fun i => f i + g i) n = pack d f n + pack d g n from this 64
  intro n
  induction n <;> simp [pack, *, mul_add]
  ring

private theorem plane_sub (d : ℕ) (f g : Test) :
    plane d (fun i => f i - g i) = plane d f - plane d g := by
  suffices ∀ n, pack d (fun i => f i - g i) n = pack d f n - pack d g n from this 64
  intro n
  induction n <;> simp [pack, *, mul_sub]
  ring

private theorem plane_left (d : ℕ) (k : ℤ) (f : Test) :
    plane d (fun i => k * f i) = k * plane d f := by
  suffices ∀ n, pack d (fun i => k * f i) n = k * pack d f n from this 64
  intro n
  induction n <;> simp [pack, *]
  ring

private theorem plane_right (d : ℕ) (k : ℤ) (f : Test) :
    plane d (fun i => f i * k) = plane d f * k := by
  simp only [mul_comm _ k, plane_left]

private theorem total_pack (a : Fin 64) :
    plane 1536 (fun b => plane 24 (fun c => total64 a b c)) =
      totalForm (atType a) (plane 1536) (plane 24) := by
  simp only [total64, totalForm, bothForm, scoreForm, reindex, atType,
    plane_add, plane_sub, plane_left, plane_right]

private theorem mulB {x y p q : ℤ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x*y| ≤ p*q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem addB {x y p q : ℤ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x+y| ≤ p+q :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem subB {x y p q : ℤ} (hx : |x| ≤ p) (hy : |y| ≤ q) : |x-y| ≤ p+q :=
  (abs_sub _ _).trans (add_le_add hx hy)

private theorem arr_bounds : ∀ i : Fin 64,
    |gArr i| ≤ 40 ∧ |hArr i| ≤ 40 ∧ |LArr i| ≤ 40 ∧ |RArr i| ≤ 40 ∧
    |2 - massB i| ≤ 2 ∧ |2 - mass64 i| ≤ 2 := by decide +kernel

private theorem score_bound (a b c : Fin 64) : |score64 a b c| ≤ 100000 := by
  obtain ⟨ga, ha, la, ra, _⟩ := arr_bounds a
  obtain ⟨gb, hb, lb, rb, _⟩ := arr_bounds b
  obtain ⟨_, _, _, _, mb, ma⟩ := arr_bounds c
  have hb' (k m) : |bit k m| ≤ 1 := by unfold bit; split <;> decide
  have hc : |1 - 2 * bit 16 c| ≤ 1 := by unfold bit; split <;> decide
  have hn (n : ℕ) : |(n : ℤ)| ≤ n := (abs_of_nonneg (by positivity)).le
  simp only [score64, scoreForm, atType, unitTest, mul_one]
  exact (addB (addB (addB (addB (addB
    (subB (mulB (mulB (mulB (hn 4800) (hb' 1 a)) (hb' 16 b)) (hb' 4 c)) (hn 1600))
    (mulB (mulB (hn 4) ga) gb)) (mulB (mulB (hn 6) ha) hb))
    (mulB (mulB (mulB (hn 3) la) lb) mb))
    (mulB (mulB (mulB (hn 3) ra) rb) ma))
    (mulB (mulB (mulB (hn 12) la) rb) hc)).trans (by decide)

private theorem total_bound (a b c : Fin 64) : |total64 a b c| ≤ 1200000 := by
  have h (i j k) := addB (score_bound i j k) (score_bound (rev64 i) (rev64 j) (rev64 k))
  let x := flip64 a
  let y := flip64 b
  let z := flip64 c
  exact addB (addB (addB (addB (addB (h a b c) (h b a z)) (h x c b)) (h c x y))
    (h y z a)) (h z y x)

private theorem adjust_eq (a : Fin 64) :
    adjust a = plane 1536 (fun b => plane 24 (fun c => if isCoherent a b c then 216 else 0)) := by
  unfold adjust
  split
  · rfl
  next h =>
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    have p0 (d) : plane d (fun _ => 0) = 0 := by
      simpa using plane_left d 0 unitTest
    simp [isCoherent, h.1.1, h.1.2, h.2, p0]

private theorem slice_sound (a b c : Fin 64) (h : checkSlice a = true)
    (hbad : isCoherent a b c = false) : total64 a b c ≤ -216 := by
  let f (j k : Fin 64) := 8388823 + total64 a j k - if isCoherent a j k then 216 else 0
  have hf (j k) : Fits 24 (f j k) := by
    have hb := abs_le.mp (total_bound a j k)
    unfold Fits f
    split <;> constructor <;> omega
  have hg (_ : Fin 64) : Fits 24 8388608 := by unfold Fits; decide
  have hp (j) : Fits 1536 (plane 24 (f j)) := pack_fits (hf j) 64
  have hq (_ : Fin 64) : Fits 1536 (plane 24 (fun _ => 8388608)) := pack_fits hg 64
  have he : plane 1536 (fun j => plane 24 (f j)) =
      baseline + totalForm (atType a) (plane 1536) (plane 24) - adjust a := by
    simp only [f, plane_sub, plane_add, total_pack, baseline, adjust_eq]
  unfold checkSlice at h
  rw [beq_iff_eq, ← he] at h
  have hu := unpack (hf b) hg 64 (unpack hp hq 64 h b b.isLt) c c.isLt
  have hn := hf b c
  have hl : (f b c).toNat < 2^23 := by
    by_contra! hlo
    have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo
      (show (f b c).toNat < 2^(23+1) by unfold Fits at hn; omega)
    have hz := congrArg (fun n : ℕ => n.testBit 23) hu
    simp only [Nat.testBit_and, ht, Bool.true_and, Nat.zero_testBit] at hz
    revert hz
    decide
  simp only [f, hbad, Bool.false_eq_true, ite_false] at hl
  omega

private theorem coherent_cases (a b c : Fin 64) (h : isCoherent a b c = true) :
    (a = M0 ∧ ((b = M0 ∧ c = M0) ∨ (b = M1 ∧ c = M1) ∨ (b = M2 ∧ c = M2))) ∨
    (a = M1 ∧ ((b = M0 ∧ c = M2) ∨ (b = M1 ∧ c = M0) ∨ (b = M2 ∧ c = M1))) ∨
    (a = M2 ∧ ((b = M0 ∧ c = M1) ∨ (b = M1 ∧ c = M2) ∨ (b = M2 ∧ c = M0))) := by
  simpa only [isCoherent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using h

private theorem allSlices : ∀ a, checkSlice a = true := by decide +kernel

end Certificate

end Four

set_option maxRecDepth 4096 in
/-- The full 64³ certificate, including the sharp gap off the nine zeroes. -/
theorem four_leaves_finite_cert : ∀ a b c : Fin 64,
    if isCoherent a b c then total64 a b c = 0 else total64 a b c ≤ -216 := by
  intro a b c
  split
  next h =>
    rcases coherent_cases a b c h with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ | ⟨rfl, hh⟩ <;>
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  next h => exact slice_sound a b c (allSlices a) (Bool.eq_false_iff.mpr h)

/-! ## The kernel inequality for transitive-triangle-free digraphs -/

noncomputable section

section Kernel
variable {V : Type*} {E : V → V → Prop}

open scoped Classical in
def kernelS (E : V → V → Prop) (i j : V) : ℝ :=
  if i = j ∨ (¬ E i j ∧ ¬ E j i) then 0 else if E i j ∧ E j i then 1 else 3/4

private theorem kernel_symm (E : V → V → Prop) (i j : V) :
    kernelS E i j = kernelS E j i := by
  unfold kernelS
  split_ifs <;> first | rfl | grind

private theorem no_triangle (hl : ∀ v, ¬ E v v) (ht : ¬ HasTransitiveClique 3 E)
    {a b c : V} (hab : E a b) (hac : E a c) (hbc : E b c) : False := by
  let f : Fin 3 → V := ![a,b,c]
  have hf : ∀ i j, i < j → E (f i) (f j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact hab | exact hac | exact hbc | contradiction
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hl _ (he ▸ hf i j h : E (f j) (f j))).elim
    · exact h
    · exact (hl _ (he ▸ hf j i h : E (f j) (f j))).elim
  exact ht ⟨⟨f, hinj⟩, hf⟩

/-- Every in- and out-neighborhood in the support has size at most one.
If a pair has both arcs, those neighborhoods coincide at either endpoint. -/
private theorem clique_shape (hl : ∀ v, ¬ E v v) (ht : ¬ HasTransitiveClique 3 E)
    {S : Finset V} (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b ∨ E b a) :
    S.card ≤ 2 ∨ (S.card ≤ 3 ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ (E a b ∧ E b a)) := by
  classical
  let O (a : V) := S.filter (E a)
  let I (a : V) := S.filter (fun b => E b a)
  have ho (a) : (O a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc'
    obtain ⟨hb, hab⟩ := mem_filter.mp hb
    obtain ⟨hc', hac⟩ := mem_filter.mp hc'
    by_contra h
    exact (hc b hb c hc' h).elim (no_triangle hl ht hab hac) (no_triangle hl ht hac hab)
  have hi (a) : (I a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc'
    obtain ⟨hb, hba⟩ := mem_filter.mp hb
    obtain ⟨hc', hca⟩ := mem_filter.mp hc'
    by_contra h
    rcases hc b hb c hc' h with hbc | hcb
    · exact no_triangle hl ht hbc hba hca
    · exact no_triangle hl ht hcb hca hba
  have cover (a) (ha : a ∈ S) : S ⊆ insert a (O a ∪ I a) := by
    intro b hb
    by_cases h : b = a
    · simp [h]
    simp only [mem_insert, mem_union, O, I, mem_filter, hb, true_and]
    exact Or.inr (hc a ha b hb (Ne.symm h))
  by_cases hs : S.card ≤ 2
  · exact Or.inl hs
  right
  constructor
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have h := (card_le_card (cover a ha)).trans (card_insert_le _ _)
    have h' := (card_union_le (O a) (I a)).trans (Nat.add_le_add (ho a) (hi a))
    omega
  · rintro a ha b hb ⟨hab,hba⟩
    apply hs
    apply le_trans _ (card_le_two (a := a) (b := b))
    apply card_le_card
    intro c hc'
    rcases mem_insert.mp (cover a ha hc') with he | hu
    · exact mem_insert.mpr (.inl he)
    apply mem_insert.mpr
    right
    apply mem_singleton.mpr
    rcases mem_union.mp hu with h | h
    · exact card_le_one.mp (ho a) c h b (mem_filter.mpr ⟨hb,hab⟩)
    · exact card_le_one.mp (hi a) c h b (mem_filter.mpr ⟨hb,hba⟩)

variable [Fintype V]

private def kdeg (E : V → V → Prop) (v : V → ℝ) (a : V) : ℝ :=
  ∑ b, v b * kernelS E a b

private theorem kswap (E : V → V → Prop) (v u : V → ℝ) :
    ∑ i, v i * kdeg E u i = ∑ i, u i * kdeg E v i := by
  simp only [kdeg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [kernel_symm E j i, mul_left_comm]

private theorem kmerge {v : V → ℝ} (hv : ∀ i, 0 ≤ v i)
    {S : Finset V} (hz : ∀ i ∉ S, v i = 0) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (hab : ¬ E a b) (hba : ¬ E b a) (hle : kdeg E v a ≤ kdeg E v b) :
    ∃ (T : Finset V) (u : V → ℝ), T ⊂ S ∧ (∀ i, 0 ≤ u i) ∧ (∀ i ∉ T, u i = 0) ∧
      (∑ i, u i) = ∑ i, v i ∧ (∑ i, v i * kdeg E v i) ≤ ∑ i, u i * kdeg E u i := by
  classical
  let u := fun i => v i + (if i = b then v a else 0) - (if i = a then v a else 0)
  have va : u a = 0 := by simp [u, hne]
  have move (g : V → ℝ) : ∑ i, u i * g i =
      (∑ i, v i * g i) + v a * g b - v a * g a := by
    simp [u, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib]
  have hd (x : V) (hxa : kernelS E x a = 0) (hxb : kernelS E x b = 0) :
      kdeg E u x = kdeg E v x := by
    unfold kdeg
    rw [move, hxa, hxb, mul_zero, add_zero, sub_zero]
  have ha' := hd a (by simp [kernelS]) (by simp [kernelS, hab, hba])
  have hb' := hd b (by simp [kernelS, hab, hba]) (by simp [kernelS])
  refine ⟨S.erase a, u, erase_ssubset ha, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases he : i = a
    · rw [he, va]
    simp only [u, ite_eq_right he, sub_zero]
    exact add_nonneg (hv i) (ite_nonneg (hv a) le_rfl)
  · intro i hi
    by_cases he : i = a
    · rwa [he]
    have hiS : i ∉ S := fun h => hi (mem_erase.mpr ⟨he, h⟩)
    have hib : i ≠ b := fun h => hiS (h ▸ hb)
    simp [u, hz i hiS, he, hib]
  · simp [u, sum_add_distrib, sum_sub_distrib]
  · rw [move, ha', hb', kswap E v u, move]
    linarith only [mul_le_mul_of_nonneg_left hle (hv a)]

private theorem ksmall {v : V → ℝ} (hv : ∀ i, 0 ≤ v i)
    {S : Finset V} (hz : ∀ i ∉ S, v i = 0)
    (hs : S.card ≤ 2 ∨ (S.card ≤ 3 ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ (E a b ∧ E b a))) :
    ∑ i, v i * kdeg E v i ≤ 1/2 * (∑ i, v i)^2 := by
  classical
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) v
  have h₁ : ∑ i ∈ S, v i = ∑ i, v i := sum_subset (subset_univ _) fun i _ => hz i
  have h₂ : ∑ i ∈ S, v i ^ 2 = ∑ i, v i ^ 2 :=
    sum_subset (subset_univ _) fun i _ hi => by simp [hz i hi]
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, h₁, h₂] at cs
  have hb (t : ℝ) (hk : ∀ i ∈ S, ∀ j ∈ S, kernelS E i j ≤ t) :
      ∑ i, v i * kdeg E v i ≤ t * ((∑ i, v i)^2 - ∑ i, v i ^ 2) := by
    calc
      _ ≤ ∑ i, v i * (((∑ j, v j) - v i) * t) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ S
        · apply mul_le_mul_of_nonneg_left _ (hv i)
          have he : (∑ j, v j) - v i = ∑ j, (v j - if j = i then v i else 0) := by
            simp [sum_sub_distrib]
          rw [he, sum_mul]
          refine sum_le_sum fun j _ => ?_
          by_cases hij : j = i
          · simp [hij, kernelS]
          rw [ite_eq_right hij, sub_zero]
          by_cases hj : j ∈ S
          · exact mul_le_mul_of_nonneg_left (hk i hi j hj) (hv j)
          · simp [hz j hj]
        · simp [hz i hi]
      _ = _ := by simp only [← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib, sq]; ring
  have hn : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs with hs | ⟨hs, hk⟩
  · have hh := hb 1 (by intros; unfold kernelS; split_ifs <;> norm_num)
    have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right hc hn]
  · have hh := hb (3/4) (by
      intro i hi j hj
      simp only [kernelS, ite_eq_right (hk i hi j hj)]
      split <;> norm_num)
    have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right hc hn]

/-- Lemma 2. Transfer all the mass at a nonadjacent pair to the endpoint
with larger kernel degree. The weights may vanish and need no normalization. -/
theorem t3_free_kernel_nonneg (hl : ∀ v, ¬ E v v) (ht : ¬ HasTransitiveClique 3 E)
    {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) :
    0 ≤ ∑ i, ∑ j, m i * m j * (1/2 - kernelS E i j) := by
  suffices bound : ∀ S : Finset V, ∀ v : V → ℝ, (∀ i, 0 ≤ v i) → (∀ i ∉ S, v i = 0) →
      ∑ i, v i * kdeg E v i ≤ 1/2 * (∑ i, v i)^2 by
    have h := bound univ m hm (fun i hi => (hi (mem_univ i)).elim)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    simp only [kdeg, mul_sum, ← mul_assoc] at h
    simp only [← mul_sum, ← sum_mul]
    linarith
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro v hv hz
    by_cases hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b ∨ E b a
    · exact ksmall hv hz (clique_shape hl ht hc)
    push Not at hc
    obtain ⟨a, ha, b, hb, hne, hab, hba⟩ := hc
    obtain ⟨T, u, hT, hu, huT, hsum, hmass⟩ :=
      (le_total (kdeg E v a) (kdeg E v b)).elim
        (kmerge hv hz ha hb hne hab hba)
        (kmerge hv hz hb ha hne.symm hba hab)
    exact hmass.trans (by rw [← hsum]; exact ih T hT u hu huT)

end Kernel

/-! ## Reading the six bits -/

namespace Four

def encode (a a' b b' c c' : Bool) : Fin 64 :=
  Fin.ofNat 64 (a.toNat + 2*a'.toNat + 4*b.toNat + 8*b'.toNat + 16*c.toNat + 32*c'.toNat)

def arcMass (u v : Bool) : ℤ := if u && v then 4 else if u || v then 3 else 0

private theorem encoding : ∀ a a' b b' c c' : Bool,
    let t := encode a a' b b' c c'
    encode a' a b' b c' c = flip64 t ∧ encode b' b a' a c' c = rev64 t ∧
    bit 1 t = (if a then 1 else 0) ∧ bit 4 t = (if b then 1 else 0) ∧
    bit 16 t = (if c then 1 else 0) ∧ mass64 t = arcMass a a' ∧ massB t = arcMass b b' := by
  decide +kernel

end Four

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Palette Ω} {w : Ω → ℝ}

def pairType (P : Palette Ω) (i j : Ω) : Fin 64 :=
  encode (decide (Arel P i j)) (decide (Arel P j i)) (decide (Brel P i j))
    (decide (Brel P j i)) (decide (Crel P i j)) (decide (Crel P j i))

theorem pairType_swap (P : Palette Ω) (i j : Ω) : pairType P j i = flip64 (pairType P i j) :=
  (encoding _ _ _ _ _ _).1

theorem pairType_reverse (P : Palette Ω) (i j : Ω) :
    pairType (reversePalette P) i j = rev64 (pairType P i j) := by
  simp only [pairType, reverse_Arel, reverse_Brel, reverse_Crel]
  exact (encoding _ _ _ _ _ _).2.1

namespace Four

private theorem read_type (P : Palette Ω) (i j : Ω) :
    bit 1 (pairType P i j) = (if Arel P i j then 1 else 0) ∧
    bit 4 (pairType P i j) = (if Brel P i j then 1 else 0) ∧
    bit 16 (pairType P i j) = (if Crel P i j then 1 else 0) ∧
    mass64 (pairType P i j) = arcMass (decide (Arel P i j)) (decide (Arel P j i)) ∧
    massB (pairType P i j) = arcMass (decide (Brel P i j)) (decide (Brel P j i)) := by
  simpa only [pairType, decide_eq_true_eq] using
    (encoding (decide (Arel P i j)) (decide (Arel P j i)) (decide (Brel P i j))
      (decide (Brel P j i)) (decide (Crel P i j)) (decide (Crel P j i))).2.2

private theorem arc_kernel {V : Type*} {E : V → V → Prop} (hl : ∀ v, ¬ E v v)
    (a b : V) [Decidable (E a b)] [Decidable (E b a)] :
    kernelS E a b = (arcMass (decide (E a b)) (decide (E b a)) : ℝ) / 4 := by
  by_cases he : a = b
  · subst b
    simp [kernelS, hl, arcMass]
  by_cases h : E a b <;> by_cases h' : E b a <;> norm_num [kernelS, he, h, h', arcMass]

private theorem out_kernel (h : IsStarBad 4 P) (a : Ω ⊕ Ω)
    (m : Ω ⊕ Ω → ℝ) (hm : ∀ v, 0 ≤ m v) (hs : ∀ v, m v ≠ 0 → TwoLayerAdj P a v) :
    0 ≤ ∑ u, ∑ v, m u * m v * (1/2 - kernelS (TwoLayerAdj P) u v) := by
  let E := TwoLayerAdj P
  let D := fun u v => E a u ∧ E a v ∧ E u v
  have hl : ∀ v, ¬ D v v := fun v hd => twoLayer_loopless h (by decide) v hd.2.2
  have ht : ¬ HasTransitiveClique 3 D := by
    rintro ⟨f, hf⟩
    obtain ⟨ha, hb, hab⟩ := hf 0 1 (by decide)
    obtain ⟨_, hc, hbc⟩ := hf 1 2 (by decide)
    have hac := (hf 0 2 (by decide)).2.2
    apply h
    apply starGood_of_twoLayer ![a, f 0, f 1, f 2]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact ha | exact hb | exact hc | exact hab | exact hac | exact hbc
  refine le_trans (t3_free_kernel_nonneg hl ht hm) (le_of_eq ?_)
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases hu : m u = 0
  · simp [hu]
  by_cases hv : m v = 0
  · simp [hv]
  have de (x y) (hx : m x ≠ 0) (hy : m y ≠ 0) : D x y ↔ TwoLayerAdj P x y :=
    ⟨fun hh => hh.2.2, fun hh => ⟨hs x hx, hs y hy, hh⟩⟩
  have h₁ := de u v hu hv
  have h₂ := de v u hv hu
  unfold kernelS
  split_ifs <;> first | rfl | grind

def Q (a b c : Fin 64) : ℝ :=
  (1/2 - (massB c : ℝ)/4) * LArr a * LArr b +
  (1/2 - (mass64 c : ℝ)/4) * RArr a * RArr b +
  (1 - 2 * (bit 16 c : ℝ)) * LArr a * RArr b

private theorem cross_kernel (P : Palette Ω) (j l : Ω) :
    kernelS (TwoLayerAdj P) (.inl j) (.inr l) = (bit 16 (pairType P j l) : ℝ) := by
  rw [(read_type P j l).2.2.1]
  by_cases hc : Crel P j l <;> simp [kernelS, TwoLayerAdj, hc]

/-- The cross-layer copies are distinct even for j = l. Both cross sums
therefore use C, with no diagonal subtraction. -/
theorem Q_nonneg (h : IsStarBad 4 P) (hw : ∀ j, 0 ≤ w j) (i : Ω) :
    0 ≤ ∑ j, ∑ l, w j * w l * Q (pairType P i j) (pairType P i l) (pairType P j l) := by
  let m : Ω ⊕ Ω → ℝ := Sum.elim (fun j => w j * LArr (pairType P i j))
    (fun j => w j * RArr (pairType P i j))
  have hm : ∀ v, 0 ≤ m v := by
    rintro (j | j)
    · exact mul_nonneg (hw j) (by exact_mod_cast (four_leaves_support (pairType P i j)).1)
    · exact mul_nonneg (hw j) (by exact_mod_cast (four_leaves_support (pairType P i j)).2.1)
  have hs : ∀ v, m v ≠ 0 → TwoLayerAdj P (.inl i) v := by
    rintro (j | j) hj
    · change Brel P i j
      by_contra hn
      have hb := (read_type P i j).2.1
      rw [ite_eq_right hn] at hb
      obtain ⟨hp, _, ht, _⟩ := four_leaves_support (pairType P i j)
      have he : LArr (pairType P i j) = 0 := by
        by_contra hne
        simp [bit, ht (lt_of_le_of_ne hp (Ne.symm hne))] at hb
      exact hj (by simp [m, he])
    · change Crel P i j
      by_contra hn
      have hb := (read_type P i j).2.2.1
      rw [ite_eq_right hn] at hb
      obtain ⟨_, hp, _, ht⟩ := four_leaves_support (pairType P i j)
      have he : RArr (pairType P i j) = 0 := by
        by_contra hne
        simp [bit, ht (lt_of_le_of_ne hp (Ne.symm hne))] at hb
      exact hj (by simp [m, he])
  let F (u v) := m u * m v * (1/2 - kernelS (TwoLayerAdj P) u v)
  have hx : (∑ j, ∑ l, F (.inr j) (.inl l)) = ∑ j, ∑ l, F (.inl j) (.inr l) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    unfold F
    rw [kernel_symm, mul_comm (m (.inr l))]
  have hv : 0 ≤ ∑ u, ∑ v, F u v := out_kernel h (.inl i) m hm hs
  simp only [Fintype.sum_sum_type, sum_add_distrib, hx] at hv
  refine hv.trans (le_of_eq ?_)
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have hl := twoLayer_loopless h (by decide)
  have hB : kernelS (TwoLayerAdj P) (.inl j) (.inl l) = (massB (pairType P j l) : ℝ)/4 := by
    rw [(read_type P j l).2.2.2.2]
    exact @arc_kernel _ _ hl (.inl j) (.inl l) (inferInstanceAs (Decidable (Brel P j l)))
      (inferInstanceAs (Decidable (Brel P l j)))
  have hA : kernelS (TwoLayerAdj P) (.inr j) (.inr l) = (mass64 (pairType P j l) : ℝ)/4 := by
    rw [(read_type P j l).2.2.2.1]
    exact @arc_kernel _ _ hl (.inr j) (.inr l) (inferInstanceAs (Decidable (Arel P j l)))
      (inferInstanceAs (Decidable (Arel P l j)))
  simp only [F, m, Sum.elim_inl, Sum.elim_inr, Q, hB, hA, cross_kernel]
  ring

/-! ## Averages and symmetrization -/

section Average
variable {α : Type*} [Fintype α] {v : α → ℝ}

def avg (v : α → ℝ) (f : α → α → α → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, v i * v j * v l * f i j l

private theorem avg_add (v : α → ℝ) (f g : α → α → α → ℝ) :
    avg v (fun i j l => f i j l + g i j l) = avg v f + avg v g := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_sub (v : α → ℝ) (f g : α → α → α → ℝ) :
    avg v (fun i j l => f i j l - g i j l) = avg v f - avg v g := by
  simp only [avg, mul_sub, sum_sub_distrib]

private theorem avg_mul (v : α → ℝ) (r : ℝ) (f : α → α → α → ℝ) :
    avg v (fun i j l => r * f i j l) = r * avg v f := by
  simp only [avg, mul_sum, mul_left_comm r]

private theorem avg_const (hs : ∑ i, v i = 1) (r : ℝ) :
    avg v (fun _ _ _ => r) = r := by
  simp only [avg, ← sum_mul, ← mul_sum, hs, one_mul, mul_one]

private theorem avg_swap (v : α → ℝ) (f : α → α → α → ℝ) :
    avg v (fun i j l => f j i l) = avg v f := by
  unfold avg
  rw [sum_comm]
  simp only [mul_comm]

private theorem avg_last (v : α → ℝ) (f : α → α → α → ℝ) :
    avg v (fun i j l => f i l j) = avg v f := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_comm, mul_left_comm]

private theorem avg_six (v : α → ℝ) (f : α → α → α → ℝ) :
    avg v (fun i j l => f i j l + f i l j + f j i l + f j l i + f l i j + f l j i) =
      6 * avg v f := by
  simp only [avg_add]
  rw [avg_last v f, avg_swap v f, avg_swap v (fun i j l => f i l j),
    avg_last v (fun i j l => f j i l), avg_last v (fun i j l => f j l i),
    avg_swap v (fun i j l => f i l j), avg_last v f, avg_swap v f]
  ring

private theorem avg_square (hv : ∀ i, 0 ≤ v i) (f : α → α → ℝ) :
    0 ≤ avg v (fun i j l => f i j * f i l) := by
  have h : avg v (fun i j l => f i j * f i l) = ∑ i, v i * (∑ j, v j * f i j)^2 := by
    simp only [avg, sq, mul_sum, mul_comm, mul_left_comm]
  rw [h]
  exact sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)

end Average

private def scoreAt (P : Palette Ω) (i j l : Ω) : ℝ :=
  score64 (pairType P i j) (pairType P i l) (pairType P j l)

private theorem score_expand (P : Palette Ω) (i j l : Ω) :
    scoreAt P i j l =
      4800 * (if Arel P i j ∧ Brel P j l ∧ Crel P i l then 1 else 0) - 1600 +
      4 * ((gArr (pairType P i j) : ℝ) * gArr (pairType P i l)) +
      6 * ((hArr (pairType P i j) : ℝ) * hArr (pairType P i l)) +
      12 * Q (pairType P i j) (pairType P i l) (pairType P j l) := by
  have hit : (4800 : ℤ) * bit 1 (pairType P i j) * bit 16 (pairType P i l) *
      bit 4 (pairType P j l) =
      4800 * (if Arel P i j ∧ Brel P j l ∧ Crel P i l then 1 else 0) := by
    rw [(read_type P i j).1, (read_type P i l).2.2.1, (read_type P j l).2.1]
    split_ifs <;> first | norm_num; done | grind
  simp only [scoreAt, score64, scoreForm, atType, unitTest, hit, Q]
  push_cast
  ring

private theorem score_lower (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    4800 * (density P w - 1/3) ≤ avg w (scoreAt P) := by
  have hQ : 0 ≤ avg w (fun i j l =>
      Q (pairType P i j) (pairType P i l) (pairType P j l)) := by
    simpa only [avg, mul_sum, mul_assoc] using
      (sum_nonneg (s := univ) fun i _ => mul_nonneg (hw i) (Q_nonneg h hw i))
  have hproj : density P w ≤ avg w (fun i j l =>
      if Arel P i j ∧ Brel P j l ∧ Crel P i l then 1 else 0) := by
    simpa only [avg, mul_ite, mul_one, mul_zero] using density_le_proj P hw
  have hg := avg_square hw (fun i j => (gArr (pairType P i j) : ℝ))
  have hh := avg_square hw (fun i j => (hArr (pairType P i j) : ℝ))
  rw [show scoreAt P = _ from funext fun i => funext fun j => funext fun l => score_expand P i j l]
  simp only [avg_add, avg_sub, avg_mul, avg_const hs]
  linarith only [hg, hh, hQ, hproj]

private theorem total_expand (P : Palette Ω) (i j l : Ω) :
    (total64 (pairType P i j) (pairType P i l) (pairType P j l) : ℝ) =
      let f := fun x y z => scoreAt P x y z + scoreAt (reversePalette P) x y z
      f i j l + f i l j + f j i l + f j l i + f l i j + f l j i := by
  simp only [scoreAt, pairType_reverse, pairType_swap P i j, pairType_swap P i l,
    pairType_swap P j l, total64, totalForm, bothForm, Int.cast_add]
  rfl

end Four

/-- Averaging over the six orders and the two palette orientations. -/
theorem four_leaves_weighted_sum (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) :
    57600 * (density P w - 1/3) ≤ ∑ i, ∑ j, ∑ l, w i * w j * w l *
      (total64 (pairType P i j) (pairType P i l) (pairType P j l) : ℝ) := by
  let f := fun x y z => scoreAt P x y z + scoreAt (reversePalette P) x y z
  have hr := score_lower (reverse_isStarBad h) hw hs
  rw [reverse_density] at hr
  simp only [total_expand]
  refine le_trans ?_ (avg_six w f).symm.le
  unfold f
  rw [avg_add]
  linarith only [score_lower h hw hs, hr]

/-- The probability of an incoherent ordered triple. -/
def incoherentMass (P : Palette Ω) (w : Ω → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, if isCoherent (pairType P i j) (pairType P i l) (pairType P j l)
    then 0 else w i * w j * w l

private theorem gap_bound (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    57600 * (density P w - 1/3) ≤ -216 * incoherentMass P w := by
  refine (four_leaves_weighted_sum h hw hs).trans ?_
  simp only [incoherentMass, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  have ht := four_leaves_finite_cert (pairType P i j) (pairType P i l) (pairType P j l)
  split at ht
  next he => simp [he, ht]
  next he =>
    rw [ite_eq_right he, mul_comm (-216 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht)
      (mul_nonneg (mul_nonneg (hw i) (hw j)) (hw l))

/-- The four-leaf upper bound for arbitrary probability weights. -/
theorem four_leaves_upper (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    density P w ≤ 1/3 := by
  have hn : 0 ≤ incoherentMass P w :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun l _ =>
      ite_nonneg le_rfl (mul_nonneg (mul_nonneg (hw i) (hw j)) (hw l))
  linarith only [gap_bound h hw hs, hn]

theorem four_leaves_upper_rho (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) : density P w ≤ rho 4 := by
  rw [rho_four]
  exact four_leaves_upper h hw hs

theorem four_leaves_incoherent_bound (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {δ : ℝ} (hd : density P w = 1/3 - δ) :
    incoherentMass P w ≤ 800/3 * δ := by
  linarith only [gap_bound h hw hs, hd]

/-! ## Balance of the three label classes -/

namespace Four

private theorem sum3 (f : ZMod 3 → ℝ) : ∑ c, f c = f 0 + f 1 + f 2 := by
  have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

end Four

/-- Equation (12), with the deviation from the balanced vector displayed. -/
theorem four_leaves_balance_identity (b : ZMod 3 → ℝ) (hb : b 0 + b 1 + b 2 = 1) :
    (∑ c, b c ^ 2 * (1 - b c)) + 3 * b 0 * b 1 * b 2 =
      1/3 - 1/2 * ∑ c, (b c - 1/3) ^ 2 := by
  have he : b 2 = 1 - b 0 - b 1 := by linarith
  rw [sum3, sum3, he]
  ring

namespace Four

section Classes
variable {α : Type*} [Fintype α]

def classMass (v : α → ℝ) (s : α → ZMod 3) (c : ZMod 3) : ℝ :=
  ∑ i, if s i = c then v i else 0

abbrev compatible (x y z : ZMod 3) : Prop := x ≠ y ∧ y ≠ z ∧ z ≠ x + 1

def idealMass (v : α → ℝ) (s : α → ZMod 3) : ℝ :=
  ∑ i, ∑ j, ∑ l, if compatible (s i) (s j) (s l) then v i * v j * v l else 0

private theorem push_class (v : α → ℝ) (s : α → ZMod 3) (f : ZMod 3 → ℝ) :
    ∑ c, classMass v s c * f c = ∑ i, v i * f (s i) := by
  simp only [classMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem class_sum {v : α → ℝ} (hs : ∑ i, v i = 1) (s : α → ZMod 3) :
    classMass v s 0 + classMass v s 1 + classMass v s 2 = 1 := by
  simpa only [sum3, mul_one, hs] using push_class v s (fun _ => 1)

private theorem ideal_classes (v : α → ℝ) (s : α → ZMod 3) :
    idealMass v s =
      ∑ x, ∑ y, ∑ z, if compatible x y z then
        classMass v s x * classMass v s y * classMass v s z else 0 := by
  let F (x y z : ZMod 3) : ℝ := if compatible x y z then 1 else 0
  let b := classMass v s
  have hp :
      (∑ x, b x * ∑ y, b y * ∑ z, b z * F x y z) =
      ∑ i, v i * ∑ j, v j * ∑ l, v l * F (s i) (s j) (s l) := by
    simp only [b, push_class]
  simpa only [b, F, idealMass, mul_sum, mul_ite, mul_one, mul_zero, mul_assoc] using hp.symm

private theorem ideal_balance {v : α → ℝ} (hs : ∑ i, v i = 1) (s : α → ZMod 3) :
    idealMass v s = 1/3 - 1/2 * ∑ c, (classMass v s c - 1/3)^2 := by
  rw [← four_leaves_balance_identity _ (class_sum hs s), ideal_classes]
  generalize hb : classMass v s = b
  have he := class_sum hs s
  rw [hb] at he
  have h₂ : b 2 = 1 - b 0 - b 1 := by linarith
  simp (config := { decide := true }) only [sum3, compatible, h₂, ite_true, ite_false]
  ring

end Classes

/-- Decode a pair relative to the root. The default outside the three
distinguished types is arbitrary. -/
def label (a : Fin 64) : ZMod 3 := if a = M1 then 1 else if a = M2 then 2 else 0

private theorem coherent_bits (a b c : Fin 64) (h : isCoherent a b c = true) :
    (bit 1 c = 1 → label a ≠ label b) ∧ (bit 4 c = 1 → label a ≠ label b) ∧
    (bit 16 c = 1 → label b ≠ label a + 1) := by
  rcases coherent_cases a b c h with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ | ⟨rfl, hh⟩ <;>
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private abbrev goodPair (P : Palette Ω) (o i j : Ω) : Bool :=
  isCoherent (pairType P o i) (pairType P o j) (pairType P i j)

private def rooted (P : Palette Ω) (o i : Ω) : ZMod 3 := label (pairType P o i)

private theorem compatible_of_good (P : Palette Ω) (o i j l : Ω)
    (h : P.allowed i j l) (hij : goodPair P o i j) (hjl : goodPair P o j l)
    (hil : goodPair P o i l) : compatible (rooted P o i) (rooted P o j) (rooted P o l) := by
  refine ⟨(coherent_bits _ _ _ hij).1 ?_, (coherent_bits _ _ _ hjl).2.1 ?_,
    (coherent_bits _ _ _ hil).2.2 ?_⟩
  · rw [(read_type P i j).1, ite_eq_left (show Arel P i j from ⟨l, h⟩)]
  · rw [(read_type P j l).2.1, ite_eq_left (show Brel P j l from ⟨i, h⟩)]
  · rw [(read_type P i l).2.2.1, ite_eq_left (show Crel P i l from ⟨j, h⟩)]

private def err (P : Palette Ω) (o i j : Ω) : ℝ := if goodPair P o i j then 0 else 1

private theorem root_exists (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ o, avg w (fun i j _ => err P o i j) ≤ incoherentMass P w := by
  let cost (o : Ω) := ∑ i, ∑ j, w i * w j * err P o i j
  have hn := P.nonempty
  obtain ⟨o, _, ho⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨o, ?_⟩
  calc
    _ = cost o := by simp only [avg, cost, ← sum_mul, ← mul_sum, hs, mul_one]
    _ = ∑ i, w i * cost o := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ i, w i * cost i := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ho i hi) (hw i)
    _ = _ := by
      simp only [incoherentMass, cost, err, goodPair, mul_sum, mul_ite, mul_zero, mul_one,
        mul_assoc]

private def extraMass (P : Palette Ω) (w : Ω → ℝ) (s : Ω → ZMod 3) : ℝ :=
  ∑ i, ∑ j, ∑ l, if P.allowed i j l ∧ ¬ compatible (s i) (s j) (s l)
    then w i * w j * w l else 0

/-- An allowed triple outside the ideal has a bad rooted pair in at
least one of the three positions. Each position has the same marginal. -/
private theorem extra_bound (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) (o : Ω) :
    extraMass P w (rooted P o) ≤ 3 * avg w (fun i j _ => err P o i j) := by
  let e := err P o
  have hn (i j) : 0 ≤ e i j := ite_nonneg le_rfl zero_le_one
  calc
    _ ≤ avg w (fun i j l => e i j + e i l + e j l) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
      have hp := mul_nonneg (mul_nonneg (hw i) (hw j)) (hw l)
      split
      next h =>
        refine le_mul_of_one_le_right hp ?_
        have hwit : ¬ (goodPair P o i j ∧ goodPair P o j l ∧ goodPair P o i l) :=
          fun hg => h.2 (compatible_of_good P o i j l h.1 hg.1 hg.2.1 hg.2.2)
        by_cases hij : goodPair P o i j
        · by_cases hjl : goodPair P o j l
          · have hil : ¬ goodPair P o i l := fun ht => hwit ⟨hij,hjl,ht⟩
            simp [e, err, hij, hjl, hil]
          · have he : e j l = 1 := ite_eq_right hjl
            linarith only [he, hn i j, hn i l]
        · have he : e i j = 1 := ite_eq_right hij
          linarith only [he, hn i l, hn j l]
      next => exact mul_nonneg hp (add_nonneg (add_nonneg (hn i j) (hn i l)) (hn j l))
    _ = _ := by
      rw [avg_add, avg_add, avg_swap w (fun i _ l => e i l), avg_last w (fun i j _ => e i j)]
      unfold e
      ring

def differenceMass (P : Palette Ω) (w : Ω → ℝ) (s : Ω → ZMod 3) : ℝ :=
  ∑ i, ∑ j, ∑ l, if P.allowed i j l ↔ ¬ compatible (s i) (s j) (s l)
    then w i * w j * w l else 0

/-- Count the excess twice in the signed difference to recover the
symmetric difference. -/
private theorem compare_ideal (P : Palette Ω) (hw : ∀ i, 0 ≤ w i) (s : Ω → ZMod 3) :
    density P w ≤ idealMass w s + extraMass P w s ∧
    differenceMass P w s = idealMass w s - density P w + 2 * extraMass P w s := by
  constructor
  · simp only [density, idealMass, extraMass, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
    have hp := mul_nonneg (mul_nonneg (hw i) (hw j)) (hw l)
    split_ifs <;> first | linarith only [hp] | tauto
  · simp only [differenceMass, density, idealMass, extraMass, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    split_ifs <;> first | ring1 | tauto

end Four

/-- Stability at density 1/3 - δ, with the constants of Section 5.
The labeling includes colors of weight zero. -/
theorem four_leaves_stability (h : IsStarBad 4 P) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {δ : ℝ} (hd : density P w = 1/3 - δ) :
    ∃ s : Ω → ZMod 3,
      (∑ c : ZMod 3, ((∑ i, if s i = c then w i else 0) - 1/3)^2) ≤ 1602 * δ ∧
      (∑ i, ∑ j, ∑ l, if P.allowed i j l ↔ ¬ (s i ≠ s j ∧ s j ≠ s l ∧ s l ≠ s i + 1)
        then w i * w j * w l else 0) ≤ 1601 * δ := by
  obtain ⟨o, ho⟩ := root_exists P hw hs
  let s := rooted P o
  have hex : extraMass P w s ≤ 800 * δ := by
    linarith only [extra_bound P hw o, ho, four_leaves_incoherent_bound h hw hs hd]
  obtain ⟨hle, he⟩ := compare_ideal P hw s
  have hb := ideal_balance hs s
  have hn : 0 ≤ ∑ c, (classMass w s c - 1/3)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨s, ?_, ?_⟩
  · change (∑ c, (classMass w s c - 1/3)^2) ≤ 1602 * δ
    linarith only [hd, hex, hle, hb]
  · change differenceMass P w s ≤ 1601 * δ
    linarith only [hd, hex, he, hb, hn]

/-- Positive weights turn the two zero-error estimates into pointwise equality. -/
theorem four_leaves_equality (h : IsStarBad 4 P) (hw : IsPosWeight w)
    (hs : ∑ i, w i = 1) (hd : density P w = 1/3) :
    ∃ s : Ω → ZMod 3, (∀ c, (∑ i, if s i = c then w i else 0) = 1/3) ∧
      ∀ i j l, P.allowed i j l ↔ (s i ≠ s j ∧ s j ≠ s l ∧ s l ≠ s i + 1) := by
  obtain ⟨s, hb, he⟩ := four_leaves_stability h (fun i => (hw i).le) hs
    (δ := 0) (by rw [sub_zero, hd])
  rw [mul_zero] at hb he
  refine ⟨s, ?_, ?_⟩
  · intro c
    have hn := (single_le_sum (f := fun d => (classMass w s d - 1/3)^2)
      (fun _ _ => sq_nonneg _) (mem_univ c)).trans hb
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  · let d (i j l : Ω) := if P.allowed i j l ↔ ¬ compatible (s i) (s j) (s l)
      then w i * w j * w l else 0
    have hn (i j l) : 0 ≤ d i j l :=
      ite_nonneg (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (hw l).le) le_rfl
    intro i j l
    have hz : d i j l ≤ 0 := calc
      _ ≤ ∑ z, d i j z := single_le_sum (fun z _ => hn i j z) (mem_univ l)
      _ ≤ ∑ y, ∑ z, d i y z := single_le_sum
        (fun y _ => sum_nonneg fun z _ => hn i y z) (mem_univ j)
      _ ≤ ∑ x, ∑ y, ∑ z, d x y z := single_le_sum
        (fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => hn x y z) (mem_univ i)
      _ ≤ 0 := he
    have hm : ¬ (P.allowed i j l ↔ ¬ compatible (s i) (s j) (s l)) := by
      intro hbad
      unfold d at hz
      rw [ite_eq_left hbad] at hz
      exact (mul_pos (mul_pos (hw i) (hw j)) (hw l)).not_ge hz
    change P.allowed i j l ↔ compatible (s i) (s j) (s l)
    tauto

end
end UniformStars
