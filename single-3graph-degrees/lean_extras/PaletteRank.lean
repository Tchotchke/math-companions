import Model
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose

/-! Tree ranks for arbitrary color types. In Model, Tree h has h+1 levels of
internal nodes. Its root is 1, and 0 is unused. -/

namespace Jewel

variable {C D : Type} {T : Rel C} {h : ℕ}

def HomExists (T : Rel C) (U : Rel D) : Prop :=
  ∃ f : C → D, ∀ x y z, T x y z → U (f x) (f y) (f z)

/-- The active colors of S h. -/
def finS (h : ℕ) : Rel (Fin (h+1)) := fun i j k => S h i.val j.val k.val

/-- The root color supports a complete tree with n levels of internal nodes. -/
def rooted (T : Rel C) : ℕ → C → Prop
  | 0, _ => True
  | n+1, b => ∃ x z, T x b z ∧ rooted T n x ∧ rooted T n z

private theorem restrict_root {m n : ℕ} (le : m ≤ n) {b : C} (hb : rooted T n b) :
    rooted T m b := by
  induction m generalizing n b with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x,z,e,hx,hz⟩ := hb
      exact ⟨x,z,e,ih (by omega : m ≤ n) hx,ih (by omega : m ≤ n) hz⟩

/-- Expose n levels in heap order, leaving d further levels at every leaf.
The new labels on the last level use their unique parent and parity. -/
private theorem expose (T : Rel C) (b : C) (n d : ℕ) :
    rooted T (d+n) b ↔ ∃ f : ℕ → C, f 1 = b ∧
      (∀ i, 0 < i → i < 2^n → T (f (2*i)) (f i) (f (2*i+1))) ∧
      ∀ i, 2^n ≤ i → i < 2^(n+1) → rooted T d (f i) := by
  induction n generalizing d with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => b,rfl,fun i hi hu => by simp at hu; omega,fun _ _ _ => h⟩
    · rintro ⟨f,hf,_,hl⟩
      rw [← hf]
      exact hl 1 (by decide) (by decide)
  | succ n ih =>
    rw [show d + (n+1) = d+1+n by omega, ih]
    simp only [Nat.pow_succ]
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    constructor
    · rintro ⟨f,hf,he,hl⟩
      have : Nonempty C := ⟨b⟩
      simp only [rooted] at hl
      choose! l r hr using hl
      let g := fun i : ℕ =>
        if i < 2^n*2 then f i else if i%2 = 0 then l (i/2) else r (i/2)
      have old (i : ℕ) (hi : i < 2^n*2) : g i = f i := ite_eq_left hi
      have left (i : ℕ) (hi : 2^n ≤ i) : g (2*i) = l i := by
        unfold g
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2*i/2 = i by omega]
      have right (i : ℕ) (hi : 2^n ≤ i) : g (2*i+1) = r i := by
        unfold g
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2*i+1)/2 = i by omega]
      refine ⟨g,(old 1 (by omega)).trans hf,?_,?_⟩
      · intro i hi hu
        rw [old i hu]
        by_cases low : i < 2^n
        · rw [old _ (by omega), old _ (by omega)]
          exact he i hi low
        rw [left i (by omega), right i (by omega)]
        exact (hr i (by omega) hu).1
      · intro i hi hu
        have ht := (hr (i/2) (by omega) (by omega)).2
        unfold g
        rw [ite_eq_right (by omega)]
        split
        · exact ht.1
        · exact ht.2
    · rintro ⟨f,hf,he,hl⟩
      refine ⟨f,hf,fun i hi hu => he i hi (by omega),?_⟩
      intro i hi hu
      exact ⟨_,_,he i (by omega) hu,hl _ (by omega) (by omega),hl _ (by omega) (by omega)⟩

theorem tree_criterion (T : Rel C) (h : ℕ) :
    HomExists (Tree h) T ↔ ∃ b, rooted T (h+1) b := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f 1, ?_⟩
    rw [← Nat.zero_add (h+1), expose]
    exact ⟨f,rfl,fun i hi hu => hf _ _ _ ⟨hi,hu,rfl,rfl⟩,fun _ _ _ => trivial⟩
  · rintro ⟨b,hb⟩
    rw [← Nat.zero_add (h+1), expose] at hb
    obtain ⟨f,_,he,_⟩ := hb
    refine ⟨f,?_⟩
    rintro _ i _ ⟨hi,hu,rfl,rfl⟩
    exact he i hi hu

open Classical in
noncomputable def treeRank (T : Rel C) (h : ℕ) (b : C) : ℕ :=
  Nat.findGreatest (fun n => rooted T n b) h

open Classical in
theorem treeRank_le (T : Rel C) (h : ℕ) (b : C) : treeRank T h b ≤ h :=
  Nat.findGreatest_le _

theorem treeRank_threshold (T : Rel C) (h : ℕ) (b : C) (n : ℕ) :
    n ≤ treeRank T h b ↔ n ≤ h ∧ rooted T n b := by
  classical
  constructor
  · intro hn
    refine ⟨Nat.le_trans hn (treeRank_le _ _ _),restrict_root hn ?_⟩
    exact Nat.findGreatest_spec (P := fun n => rooted T n b) (Nat.zero_le h)
      (show rooted T 0 b from trivial)
  · rintro ⟨hn,hb⟩
    exact Nat.le_findGreatest (P := fun n => rooted T n b) hn hb

theorem tree_rank_hom (no : ¬ HomExists (Tree h) T) (x y z : C) (e : T x y z) :
    S h (treeRank T h x) (treeRank T h y) (treeRank T h z) := by
  refine ⟨treeRank_le _ _ _,treeRank_le _ _ _,treeRank_le _ _ _,?_⟩
  let m := min (treeRank T h x) (treeRank T h z)
  have hx := (treeRank_threshold T h x m).mp (min_le_left _ _)
  have hz := (treeRank_threshold T h z m).mp (min_le_right _ _)
  have hy : rooted T (m+1) y := ⟨x,z,e,hx.2,hz.2⟩
  have lt : m < h := by
    apply lt_of_le_of_ne hx.1
    intro eq
    exact no ((tree_criterion T h).mpr ⟨y,eq ▸ hy⟩)
  exact (treeRank_threshold T h y (m+1)).mpr ⟨lt,hy⟩

private theorem root_bound {f : C → ℕ} (hf : ∀ x y z, T x y z → S h (f x) (f y) (f z))
    {n : ℕ} {b : C} (hb : rooted T n b) : n ≤ f b := by
  induction n generalizing b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨x,z,e,hx,hz⟩ := hb
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_min (ih hx) (ih hz)) (hf _ _ _ e).2.2.2)

/-- Lemma 16. The obstruction to mapping into S h is the numbered tree of height h+1. -/
theorem tree_rank_duality (T : Rel C) (h : ℕ) :
    HomExists T (S h) ↔ ¬ HomExists (Tree h) T := by
  refine ⟨?_,fun no => ⟨treeRank T h,tree_rank_hom no⟩⟩
  rintro ⟨f,hf⟩ ht
  obtain ⟨b,hb⟩ := (tree_criterion T h).mp ht
  have lo := root_bound hf hb
  obtain ⟨x,z,e,_,_⟩ := hb
  exact Nat.not_succ_le_self h (Nat.le_trans lo (hf x b z e).2.1)

/-- The same duality with the codomain restricted to exactly h+1 colors. -/
theorem tree_rank_duality_fin (T : Rel C) (h : ℕ) :
    HomExists T (finS h) ↔ ¬ HomExists (Tree h) T := by
  constructor
  · rintro ⟨f,hf⟩
    exact (tree_rank_duality T h).mp ⟨fun x => (f x).val,hf⟩
  · intro no
    exact ⟨fun x => ⟨treeRank T h x,Nat.lt_succ_of_le (treeRank_le _ _ _)⟩,tree_rank_hom no⟩

end Jewel
