import BlockDual
import Realize

/-! The binary witnesses of Section 5.1 and their mixed products (Section 4).
Only the final graph realization uses the external KKLT hypothesis. -/

namespace Jewel

variable {I : Type} {D : I → Type} {C : Type}

/-- The distinguished coordinate is unprimed. Each other coordinate has
its own color set, with a bit recording the order of the endpoints. -/
abbrev Mixed (D : I → Type) (i : I) :=
  D i × ((j : {j : I // j ≠ i}) → D j.val × Bool)

def mixedProduct (Q : (j : I) → Rel (D j)) (i : I) : Rel (Mixed D i) :=
  fun a b c => Q i a.1 b.1 c.1 ∧
    ∀ j : {j : I // j ≠ i}, Cubic.sym (Q j.val) (a.2 j) (b.2 j) (c.2 j)

/-- Sufficiency in KKLT Theorem 16 for any nonempty finite family of
palettes. Only the color sets are required to be nonempty. -/
def KKLT16_General : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I] (D : I → Type)
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] (Q : (i : I) → Rel (D i))
    (C : Type) [Finite C] [Nonempty C] (P : Rel C),
    (∀ i, ¬ Cubic.HomExists (mixedProduct Q i) P ∧
          ¬ Cubic.HomExists (mixedProduct Q i) (Cubic.rev P)) →
      ∃ (n : ℕ) (G : Rel (Fin n)), Cubic.Simple G ∧ ¬ Good G P ∧ ∀ i, Good G (Q i)

theorem mixed_diagonal (Q : (j : I) → Rel (D j)) (i : I)
    (h : ∀ j, j ≠ i → Cubic.HomExists (Q i) (Cubic.sym (Q j))) :
    Cubic.HomExists (Q i) (mixedProduct Q i) := by
  have maps (j : {j : I // j ≠ i}) := h j.val j.property
  unfold Cubic.HomExists at maps
  choose f hf using maps
  exact ⟨fun a => (a, fun j => f j a), fun a b c e => ⟨e, fun j => hf j a b c e⟩⟩

namespace Block
open Cubic (HomExists rev sym)

variable {N q : ℕ} {s : ℕ → ℕ} {T : Rel C}

def palette (N q : ℕ) (s : ℕ → ℕ) : Rel (Fin N) := fun a b c => P N q s a b c

inductive BTree where
  | leaf
  | fork (l r : BTree)

namespace BTree

/-- The extra point is the new root. The sum keeps even two identical
subtrees disjoint. -/
def Node : BTree → Type
  | leaf => Unit
  | fork l r => Option (Node l ⊕ Node r)

def root : (t : BTree) → t.Node
  | leaf => ()
  | fork _ _ => none

instance (t : BTree) : Nonempty t.Node := ⟨t.root⟩

instance (t : BTree) : Finite t.Node := by
  induction t with
  | leaf => exact inferInstanceAs (Finite Unit)
  | fork l r hl hr => exact inferInstanceAs (Finite (Option (Node l ⊕ Node r)))

def left {l r : BTree} (x : Node l) : Node (fork l r) := some (.inl x)
def right {l r : BTree} (x : Node r) : Node (fork l r) := some (.inr x)

/-- One word per internal node, in left child, parent, right child order. -/
inductive Word : (t : BTree) → Rel t.Node where
  | top (l r : BTree) : Word (fork l r) (left l.root) (fork l r).root (right r.root)
  | inLeft {l r : BTree} {a b c : Node l} : Word l a b c →
      Word (fork l r) (left a) (left b) (left c)
  | inRight {l r : BTree} {a b c : Node r} : Word r a b c →
      Word (fork l r) (right a) (right b) (right c)

def Rooted (t : BTree) (T : Rel C) (b : C) : Prop :=
  ∃ f : t.Node → C, f t.root = b ∧ ∀ x y z, t.Word x y z → T (f x) (f y) (f z)

theorem rooted_leaf (T : Rel C) (b : C) : leaf.Rooted T b :=
  ⟨fun _ => b, rfl, by intro x y z e; cases e⟩

theorem rooted_fork {l r : BTree} {b : C} :
    (fork l r).Rooted T b ↔ ∃ a c, T a b c ∧ l.Rooted T a ∧ r.Rooted T c := by
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact ⟨_, _, hf _ _ _ (.top l r),
      ⟨fun x => f (left x), rfl, fun _ _ _ e => hf _ _ _ (.inLeft e)⟩,
      ⟨fun x => f (right x), rfl, fun _ _ _ e => hf _ _ _ (.inRight e)⟩⟩
  · rintro ⟨a, c, h, ⟨f, rfl, hf⟩, ⟨g, rfl, hg⟩⟩
    let combine : Option (Node l ⊕ Node r) → C := fun x => x.elim b (Sum.elim f g)
    refine ⟨combine, rfl, ?_⟩
    intro x y z e
    cases e with
    | top => exact h
    | inLeft e => exact hf _ _ _ e
    | inRight e => exact hg _ _ _ e

theorem hom_iff_rooted (t : BTree) (T : Rel C) :
    HomExists t.Word T ↔ ∃ b, t.Rooted T b := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, f, rfl, hf⟩
  · rintro ⟨_, f, _, hf⟩
    exact ⟨f, hf⟩

end BTree

open BTree

/-- All ordered choices of witnesses. As in L, the guard on s i makes
the recursion total even outside the range controlled by Starts. -/
def witnesses (q : ℕ) (s : ℕ → ℕ) : ℕ → List BTree
  | 0 => [leaf]
  | i+1 =>
    (witnesses q s i).map (fun l => fork l leaf) ++
    if _ : q ≤ i ∧ s i ≤ i then
      (witnesses q s (s i)).flatMap fun l => (witnesses q s q).map (fork l)
    else []
termination_by i => i
decreasing_by all_goals omega

theorem mem_witnesses_succ (hs : Starts N q s) {i : ℕ} (hi : i < N) (t : BTree) :
    t ∈ witnesses q s (i+1) ↔
      (∃ l ∈ witnesses q s i, fork l leaf = t) ∨
      (q ≤ i ∧ ∃ l ∈ witnesses q s (s i), ∃ r ∈ witnesses q s q, fork l r = t) := by
  rw [witnesses, List.mem_append, List.mem_map]
  by_cases hq : q ≤ i
  · simp [hq, (hs.bounds hq hi).2]
  · simp [hq]

/-- Indexing by list membership removes any repeated shapes, but still
allows both members of an ordered pair of tests to be the same tree. -/
abbrev Witness (N q : ℕ) (s : ℕ → ℕ) := {t : BTree // t ∈ witnesses q s N}

instance : Finite (Witness N q s) := (witnesses q s N).finite_toSet.to_subtype

instance : Nonempty (Witness N q s) := by
  induction N with
  | zero => exact ⟨⟨leaf, by simp [witnesses]⟩⟩
  | succ i ih =>
    obtain ⟨⟨l, hl⟩⟩ := ih
    refine ⟨⟨fork l leaf, ?_⟩⟩
    rw [witnesses, List.mem_append]
    exact .inl (List.mem_map.mpr ⟨l, hl, rfl⟩)

theorem witness_has_word (hs : Starts N q s) (hN : 0 < N) (t : Witness N q s) :
    ∃ a b c, t.val.Word a b c := by
  obtain ⟨t, ht⟩ := t
  cases N with
  | zero => omega
  | succ i =>
    rcases (mem_witnesses_succ hs (Nat.lt_succ_self i) t).mp ht with
      ⟨l, _, rfl⟩ | ⟨_, l, _, r, _, rfl⟩
    · exact ⟨_, _, _, .top l leaf⟩
    · exact ⟨_, _, _, .top l r⟩

/-- The root image is prescribed at every level, including the singleton
leaf at level zero. -/
theorem level_iff_rooted (hs : Starts N q s) {i : ℕ} (hi : i ≤ N) (b : C) :
    L T q s i b ↔ ∃ t ∈ witnesses q s i, t.Rooted T b := by
  induction i using Nat.strong_induction_on generalizing b with
  | ind i ih =>
    cases i with
    | zero =>
      exact ⟨fun _ => ⟨leaf, by simp [witnesses], rooted_leaf T b⟩,
        fun _ => level_zero T q s b⟩
    | succ i =>
      rw [level_succ hs hi]
      constructor
      · rintro ⟨a, c, e, ha | ⟨hq, ha, hc⟩⟩
        · obtain ⟨l, hl, fl⟩ := (ih i (by omega) (by omega) a).mp ha
          exact ⟨fork l leaf, (mem_witnesses_succ hs hi _).mpr (.inl ⟨l, hl, rfl⟩),
            rooted_fork.mpr ⟨a, c, e, fl, rooted_leaf T c⟩⟩
        · have := (hs.bounds hq hi).2
          obtain ⟨l, hl, fl⟩ := (ih (s i) (by omega) (by omega) a).mp ha
          obtain ⟨r, hr, fr⟩ := (ih q (by omega) (by omega) c).mp hc
          exact ⟨fork l r, (mem_witnesses_succ hs hi _).mpr (.inr ⟨hq, l, hl, r, hr, rfl⟩),
            rooted_fork.mpr ⟨a, c, e, fl, fr⟩⟩
      · rintro ⟨t, ht, f⟩
        rcases (mem_witnesses_succ hs hi t).mp ht with
          ⟨l, hl, rfl⟩ | ⟨hq, l, hl, r, hr, rfl⟩
        · obtain ⟨a, c, e, fl, _⟩ := rooted_fork.mp f
          exact ⟨a, c, e, .inl ((ih i (by omega) (by omega) a).mpr ⟨l, hl, fl⟩)⟩
        · have := (hs.bounds hq hi).2
          obtain ⟨a, c, e, fl, fr⟩ := rooted_fork.mp f
          exact ⟨a, c, e, .inr ⟨hq,
            (ih (s i) (by omega) (by omega) a).mpr ⟨l, hl, fl⟩,
            (ih q (by omega) (by omega) c).mpr ⟨r, hr, fr⟩⟩⟩

theorem level_iff_witness (hs : Starts N q s) (T : Rel C) :
    (∃ b, L T q s N b) ↔ ∃ t : Witness N q s, HomExists t.val.Word T := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨t, ht, f⟩ := (level_iff_rooted hs le_rfl b).mp hb
    exact ⟨⟨t, ht⟩, (hom_iff_rooted t T).mpr ⟨b, f⟩⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    obtain ⟨b, f⟩ := (hom_iff_rooted t T).mp h
    exact ⟨b, (level_iff_rooted hs le_rfl b).mpr ⟨t, ht, f⟩⟩

theorem witness_duality (hs : Starts N q s) (hN : 0 < N) (T : Rel C) :
    HomExists T (palette N q s) ↔ ∀ t : Witness N q s, ¬ HomExists t.val.Word T := by
  rw [← not_exists, ← level_iff_witness hs]
  exact rank_duality_fin hs hN T

theorem hom_rev_iff {A : Type} (U : Rel A) (T : Rel C) :
    HomExists (rev U) T ↔ HomExists U (rev T) := by
  constructor <;> rintro ⟨f, hf⟩ <;> exact ⟨f, fun a b c e => hf c b a e⟩

namespace BTree

/-- Both tags of all three entries of the chosen word are available.
This does not require the three entries to be distinct. -/
def Version (a b c : C) (y : C × Bool) : Prop := y.1 = a ∨ y.1 = b ∨ y.1 = c

theorem sym_middle {a b c : C} (h : T a b c) {y : C × Bool} (hy : Version a b c y) :
    ∃ x z, sym T x y z ∧ Version a b c x ∧ Version a b c z := by
  obtain ⟨d, tag⟩ := y
  change d = a ∨ d = b ∨ d = c at hy
  rcases hy with ha | hb | hc <;> subst d <;> cases tag
  · exact ⟨(b, false), (c, true), ⟨a, b, c, h, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩,
      by simp [Version]⟩
  · exact ⟨(c, false), (b, true), ⟨a, b, c, h, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))⟩,
      by simp [Version]⟩
  · exact ⟨(a, false), (c, false), ⟨a, b, c, h, .inl ⟨rfl, rfl, rfl⟩⟩,
      by simp [Version]⟩
  · exact ⟨(c, true), (a, true), ⟨a, b, c, h, .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))⟩,
      by simp [Version]⟩
  · exact ⟨(a, true), (b, false), ⟨a, b, c, h, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩,
      by simp [Version]⟩
  · exact ⟨(b, true), (a, false), ⟨a, b, c, h, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))⟩,
      by simp [Version]⟩

/-- In the reversed orientation, exchange the two child images at each fork. -/
theorem rooted_sym (t : BTree) {a b c : C} (h : T a b c)
    {y : C × Bool} (hy : Version a b c y) :
    t.Rooted (sym T) y ∧ t.Rooted (rev (sym T)) y := by
  induction t generalizing y with
  | leaf => exact ⟨rooted_leaf _ _, rooted_leaf _ _⟩
  | fork l r hl hr =>
    obtain ⟨x, z, e, hx, hz⟩ := sym_middle h hy
    exact ⟨rooted_fork.mpr ⟨x, z, e, (hl hx).1, (hr hz).1⟩,
      rooted_fork.mpr ⟨z, x, e, (hl hz).2, (hr hx).2⟩⟩

theorem into_sym (t : BTree) {a b c : C} (h : T a b c) :
    HomExists t.Word (sym T) ∧ HomExists (rev t.Word) (sym T) := by
  obtain ⟨f, g⟩ := rooted_sym t h (y := (b, false)) (.inr (.inl rfl))
  exact ⟨(hom_iff_rooted t _).mpr ⟨_, f⟩,
    (hom_rev_iff _ _).mpr ((hom_iff_rooted t _).mpr ⟨_, g⟩)⟩

end BTree

/-- Disjoint union of the first palette and the reverse of the second. -/
def pair {A B : Type} (U : Rel A) (V : Rel B) : Rel (A ⊕ B)
  | .inl x, .inl y, .inl z => U x y z
  | .inr x, .inr y, .inr z => V z y x
  | _, _, _ => False

theorem pair_hom_iff {A B : Type} (U : Rel A) (V : Rel B) (T : Rel C) :
    HomExists (pair U V) T ↔ HomExists U T ∧ HomExists V (rev T) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨⟨fun x => f (.inl x), fun x y z e => hf (.inl x) (.inl y) (.inl z) e⟩,
      ⟨fun x => f (.inr x), fun x y z e => hf (.inr z) (.inr y) (.inr x) e⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨Sum.elim f g, ?_⟩
    rintro (x|x) (y|y) (z|z) e
    · exact hf x y z e
    all_goals first | exact False.elim e | exact hg z y x e

abbrev Idx (N q : ℕ) (s : ℕ → ℕ) := Witness N q s × Witness N q s

abbrev Colors (i : Idx N q s) := i.1.val.Node ⊕ i.2.val.Node

def Q (i : Idx N q s) : Rel (Colors i) := pair i.1.val.Word i.2.val.Word

theorem Q_into_sym (i : Idx N q s) {a b c : C} (h : T a b c) :
    HomExists (Q i) (sym T) :=
  (pair_hom_iff _ _ _).mpr ⟨(i.1.val.into_sym h).1,
    (hom_rev_iff _ _).mp (i.2.val.into_sym h).2⟩

theorem Q_exclusions (hs : Starts N q s) (hN : 0 < N) (i : Idx N q s) :
    ¬ HomExists (Q i) (palette N q s) ∧ ¬ HomExists (Q i) (rev (palette N q s)) := by
  have avoid := (witness_duality hs hN (palette N q s)).mp ⟨id, fun _ _ _ e => e⟩
  exact ⟨fun h => avoid i.1 ((pair_hom_iff _ _ _).mp h).1,
    fun h => avoid i.2 ((pair_hom_iff _ _ _).mp h).2⟩

theorem block_diagonal (hs : Starts N q s) (hN : 0 < N) (i : Idx N q s) :
    HomExists (Q i) (mixedProduct Q i) := by
  apply mixed_diagonal
  intro j _
  obtain ⟨a, b, c, e⟩ := witness_has_word hs hN j.1
  exact Q_into_sym i (T := Q j) (a := .inl a) (b := .inl b) (c := .inl c) e

/-- The obstruction for every ordered pair is independent of KKLT. -/
theorem block_mixed_obstruction (hs : Starts N q s) (hN : 0 < N) (i : Idx N q s) :
    ¬ HomExists (mixedProduct Q i) (palette N q s) ∧
    ¬ HomExists (mixedProduct Q i) (rev (palette N q s)) := by
  obtain ⟨f, hf⟩ := block_diagonal hs hN i
  have lift {U : Rel (Fin N)} : HomExists (mixedProduct Q i) U → HomExists (Q i) U := by
    rintro ⟨g, hg⟩
    exact ⟨g ∘ f, fun a b c e => hg _ _ _ (hf a b c e)⟩
  obtain ⟨hp, hr⟩ := Q_exclusions hs hN i
  exact ⟨hp ∘ lift, hr ∘ lift⟩

/-- If both orientations contain a witness, their maps combine to carry
one of the given pair colorings to T, with no finiteness assumption on C. -/
theorem two_orientations {V : Type} {G : Rel V} (hs : Starts N q s) (hN : 0 < N)
    (good : ∀ i : Idx N q s, Good G (Q i)) (bad : ¬ Good G T) :
    HomExists T (palette N q s) ∨ HomExists (rev T) (palette N q s) := by
  rw [witness_duality hs hN T, witness_duality hs hN (rev T)]
  by_contra! h
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := h
  obtain ⟨f, hf⟩ := (pair_hom_iff l.val.Word r.val.Word T).mpr ⟨hl, hr⟩
  exact bad (transfer (good (l, r)) f hf)

theorem realize (kk : Jewel.KKLT16_General) {N q : ℕ} {s : ℕ → ℕ}
    (hs : Starts N q s) (hN : 0 < N) :
    ∃ (n : ℕ) (G : Rel (Fin n)), Cubic.Simple G ∧ ¬ Good G (palette N q s) ∧
      ∀ (C : Type) (T : Rel C), ¬ Good G T →
        Cubic.HomExists T (palette N q s) ∨
        Cubic.HomExists (Cubic.rev T) (palette N q s) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨n, G, simple, bad, good⟩ :=
    kk (Idx N q s) Colors Q (Fin N) (palette N q s) (block_mixed_obstruction hs hN)
  exact ⟨n, G, simple, bad, fun _ T => two_orientations (T := T) hs hN good⟩

end Block
end Jewel
