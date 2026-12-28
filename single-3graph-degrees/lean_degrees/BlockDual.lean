import Model
import Mathlib.Data.Nat.Find

/-! Rank duality for ordered blocks of arbitrary sizes. Only the bounds and
monotonicity of the block starts on the high colors are needed. -/
namespace Jewel.Block
variable {C : Type} {N q : ℕ} {s : ℕ → ℕ} {T : Rel C}

structure Starts (N q : ℕ) (s : ℕ → ℕ) : Prop where
  bounds : ∀ {i}, q ≤ i → i < N → q ≤ s i ∧ s i ≤ i
  mono : ∀ {i j}, q ≤ i → i ≤ j → j < N → s i ≤ s j

def P (N q : ℕ) (s : ℕ → ℕ) : Rel ℕ := fun a b c =>
  a < N ∧ b < N ∧ c < N ∧ a < b ∧ (q ≤ b → q ≤ c → a < s b)

/-- The extra bound on the recursive call follows from the block-start
bounds at every high index below N. See level_succ for the recurrence. -/
def L (T : Rel C) (q : ℕ) (s : ℕ → ℕ) : ℕ → C → Prop
  | 0, _ => True
  | i+1, b => ∃ a c, T a b c ∧ (L T q s i a ∨
      ∃ (_ : q ≤ i) (_ : s i ≤ i), L T q s (s i) a ∧ L T q s q c)
termination_by i _ => i
decreasing_by all_goals omega

theorem level_zero (T : Rel C) (q : ℕ) (s : ℕ → ℕ) (b : C) : L T q s 0 b := by
  rw [L]
  trivial

theorem level_succ (hs : Starts N q s) {i : ℕ} (hi : i < N) (b : C) :
    L T q s (i+1) b ↔ ∃ a c, T a b c ∧ (L T q s i a ∨
      (q ≤ i ∧ L T q s (s i) a ∧ L T q s q c)) := by
  rw [L]
  constructor
  · rintro ⟨a,c,e,h|⟨h,_,u,v⟩⟩
    · exact ⟨a,c,e,.inl h⟩
    · exact ⟨a,c,e,.inr ⟨h,u,v⟩⟩
  · rintro ⟨a,c,e,h|⟨h,u,v⟩⟩
    · exact ⟨a,c,e,.inl h⟩
    · exact ⟨a,c,e,.inr ⟨h,(hs.bounds h hi).2,u,v⟩⟩

/-- The level sets decrease, including at the first high color. -/
theorem nested (hs : Starts N q s) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    {b : C} (hb : L T q s j b) : L T q s i b := by
  induction j using Nat.strong_induction_on generalizing i b with
  | ind j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl|hlt
    · exact hb
    cases j with
    | zero => omega
    | succ k =>
      apply ih k (by omega) (by omega) (by omega)
      obtain ⟨a,c,e,u⟩ := (level_succ hs hj b).mp hb
      cases k with
      | zero => exact level_zero _ _ _ _
      | succ k =>
        refine (level_succ hs (by omega : k < N) b).mpr ⟨a,c,e,?_⟩
        rcases u with h | ⟨hq,ha,hc⟩
        · exact .inl (ih (k+1) (by omega) (by omega) (by omega) h)
        rcases Nat.eq_or_lt_of_le hq with hq|hq
        · have eq : s (k+1) = k+1 := by
            have := hs.bounds (le_of_eq hq) hj
            omega
          rw [eq] at ha
          exact .inl (ih (k+1) (by omega) (by omega) (by omega) ha)
        · have ub := (hs.bounds (Nat.le_of_lt hq) hj).2
          exact .inr ⟨by omega, ih (s (k+1)) (by omega)
            (hs.mono (by omega) (by omega) hj) (by omega) ha,hc⟩

open Classical in
noncomputable def rank (T : Rel C) (N q : ℕ) (s : ℕ → ℕ) (b : C) :=
  Nat.findGreatest (fun i => L T q s i b) N

theorem rank_le (b : C) : rank T N q s b ≤ N := by
  classical
  exact Nat.findGreatest_le (P := fun i => L T q s i b) N

theorem rank_threshold (hs : Starts N q s) {i : ℕ} (hi : i ≤ N) (b : C) :
    i ≤ rank T N q s b ↔ L T q s i b := by
  classical
  refine ⟨fun h => nested hs h (rank_le b) ?_, fun h => Nat.le_findGreatest hi h⟩
  exact Nat.findGreatest_spec (P := fun i => L T q s i b) (Nat.zero_le N) (level_zero T q s b)

theorem rank_lt (hs : Starts N q s) (empty : ¬∃ b, L T q s N b) (b : C) :
    rank T N q s b < N := by
  exact lt_of_not_ge fun h => empty ⟨b,(rank_threshold hs le_rfl b).mp h⟩

theorem rank_hom (hs : Starts N q s) (empty : ¬∃ b, L T q s N b) (a b c : C)
    (e : T a b c) : P N q s (rank T N q s a) (rank T N q s b) (rank T N q s c) := by
  have hb := rank_lt hs empty b
  have no : ¬L T q s (rank T N q s b + 1) b := fun h =>
    Nat.not_succ_le_self _ ((rank_threshold hs hb b).mpr h)
  rw [level_succ hs hb] at no
  refine ⟨rank_lt hs empty a,hb,rank_lt hs empty c,?_,?_⟩
  · exact lt_of_not_ge fun h => no ⟨a,c,e,.inl ((rank_threshold hs (Nat.le_of_lt hb) a).mp h)⟩
  intro hq hc
  have ub := (hs.bounds hq hb).2
  exact lt_of_not_ge fun h => no ⟨a,c,e,.inr ⟨hq,
    (rank_threshold hs (by omega : s (rank T N q s b) ≤ N) a).mp h,
    (rank_threshold hs (by omega : q ≤ N) c).mp hc⟩⟩

theorem level_le_image (hs : Starts N q s) {f : C → ℕ}
    (hom : ∀ a b c, T a b c → P N q s (f a) (f b) (f c))
    {i : ℕ} (hi : i ≤ N) {b : C} (hb : L T q s i b) : i ≤ f b := by
  induction i using Nat.strong_induction_on generalizing b with
  | ind i ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      obtain ⟨a,c,e,h⟩ := (level_succ hs hi b).mp hb
      obtain ⟨_,_,_,lt,rule⟩ := hom a b c e
      rcases h with ha | ⟨hq,ha,hc⟩
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih i (by omega) (by omega) ha) lt)
      obtain ⟨lb,ub⟩ := hs.bounds hq hi
      have la := ih (s i) (by omega) (by omega) ha
      have lc := ih q (by omega) (by omega) hc
      have high : q ≤ f b := by omega
      by_contra h
      have sm := hs.mono high (by omega : f b ≤ i) hi
      have := rule high lc
      omega

/-- A map to the finite block palette exists precisely when the last level
is empty. As in the four-color case, the natural-number encoding checks
bounds explicitly on all three entries of every word. -/
theorem rank_duality (hs : Starts N q s) (hN : 0 < N) (T : Rel C) :
    (¬∃ b, L T q s N b) ↔ ∃ f : C → ℕ, ∀ a b c, T a b c → P N q s (f a) (f b) (f c) := by
  refine ⟨fun h => ⟨rank T N q s,rank_hom hs h⟩,?_⟩
  rintro ⟨f,hom⟩ ⟨b,hb⟩
  have lb := level_le_image hs hom le_rfl hb
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨a,c,e,_⟩ := (level_succ hs (Nat.lt_succ_self n) b).mp hb
    exact (Nat.not_lt_of_ge lb) (hom a b c e).2.1

/-- The bounded version also constrains the images of isolated colors. -/
theorem rank_duality_fin (hs : Starts N q s) (hN : 0 < N) (T : Rel C) :
    (∃ f : C → Fin N, ∀ a b c, T a b c → P N q s (f a) (f b) (f c)) ↔
      ¬∃ b, L T q s N b := by
  constructor
  · rintro ⟨f,hf⟩
    exact (rank_duality hs hN T).mpr ⟨fun b => (f b).val,hf⟩
  intro h
  exact ⟨fun b => ⟨rank T N q s b,rank_lt hs h b⟩,rank_hom hs h⟩

end Jewel.Block
