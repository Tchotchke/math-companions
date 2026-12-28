import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
open Finset
namespace Jewel
variable {k t : ℕ} {X : Type}
def Blocks (s r : X → ℤ) (k t : ℕ) (B : ℕ → Finset X) :=
  (∀ i, i < k → t ≤ (B i).card) ∧
  ∀ i j, i < j → j < k → ∀ x ∈ B i, ∀ y ∈ B j, s x < s y ∧ r x < r y

def Before (s r : X → ℤ) (t : ℕ) (u : X) (n : ℕ) :=
  ∃ B, Blocks s r n t B ∧ ∀ i, i < n → ∀ x ∈ B i, s x < s u ∧ r x < r u

open Classical in
noncomputable def level (s r : X → ℤ) (t k : ℕ) (u : X) :=
  Nat.findGreatest (Before s r t u) k

def Chain (s r : X → ℤ) (k t : ℕ) := ∃ B, Blocks s r k t B

private theorem level_spec (s r : X → ℤ) (u : X) :
    Before s r t u (level s r t k u) := by
  classical
  unfold level
  apply Nat.findGreatest_spec (Nat.zero_le k)
  exact ⟨fun _ => ∅, ⟨by simp, by simp⟩, by simp⟩

private theorem lt_level {s r : X → ℤ} (no : ¬Chain s r k t) (u : X) :
    level s r t k u < k := by
  classical
  have le : level s r t k u ≤ k := Nat.findGreatest_le _
  apply lt_of_le_of_ne le
  intro eq
  have h := level_spec (t:=t) (k:=k) s r u
  rw [eq] at h
  obtain ⟨B,g,_⟩ := h
  exact no ⟨B,g⟩

private theorem small {s r : X → ℤ} (ht : 0 < t) (no : ¬ Chain s r k t)
    {u v : X} (A : Finset X) (hr : ∀ x ∈ A, (s u < s x ∧ r u < r x) ∧ s x < s v ∧ r x < r v)
    (h : level s r t k u = level s r t k v) : A.card < t := by
  classical
  by_contra! ha
  let n := level s r t k v
  have hp : Before s r t u n := by
    dsimp [n]
    rw [← h]
    exact level_spec s r _
  obtain ⟨B,⟨bc,br⟩,bp⟩ := hp
  obtain ⟨a,am⟩ := card_pos.mp (ht.trans_le ha)
  have nx : Before s r t v (n+1) := by
    refine ⟨fun l => if l < n then B l else A, ⟨?_,?_⟩,?_⟩
    · intro l _
      dsimp only
      split
      · exact bc _ (by assumption)
      · exact ha
    · intro l j lj jn
      have ln : l < n := by omega
      dsimp only
      simp only [ln, ↓reduceIte]
      by_cases jl : j < n
      · simp only [jl, ↓reduceIte]
        exact br _ _ lj jl
      simp only [jl, ↓reduceIte]
      exact fun x hx z hz => ⟨lt_trans (bp l ln x hx).1 (hr z hz).1.1,
        lt_trans (bp l ln x hx).2 (hr z hz).1.2⟩
    · intro l _
      dsimp only
      by_cases ln : l < n
      · simp only [ln, ↓reduceIte]
        exact fun x hx => ⟨lt_trans (lt_trans (bp l ln x hx).1 (hr a am).1.1) (hr a am).2.1,
          lt_trans (lt_trans (bp l ln x hx).2 (hr a am).1.2) (hr a am).2.2⟩
      simp only [ln, ↓reduceIte]
      exact fun x hx => (hr x hx).2
  have big : n+1 ≤ n := Nat.le_findGreatest (lt_level no v) nx
  omega

set_option maxHeartbeats 1000000
theorem chunks [Fintype X] (s r : X → ℤ) (si : Function.Injective s) (ri : Function.Injective r)
    (ht : 0 < t) (sz : k*k*(5*t) < Fintype.card X) :
    Chain s r k t ∨ Chain s (fun v => -r v) k t := by
  classical
  by_contra! h
  let col (u : X) : Fin k × Fin k :=
    (⟨_,lt_level h.1 u⟩,⟨_,lt_level h.2 u⟩)
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card col (n:=5*t)
    (by simpa using sz)
  let A := univ.filter (fun x => col x = c)
  have hn : A.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hc)
  let box (u v : X) := A.filter (fun x => s u < s x ∧ s x < s v ∧
    ((r u < r x ∧ r x < r v) ∨ (r v < r x ∧ r x < r u)))
  have bound (u v : X) (hu : u ∈ A) (hv : v ∈ A) : (box u v).card < t := by
    have eq : col u = col v := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    by_cases f : r u < r v
    · refine small ht h.1 _ ?_ (congrArg (fun z => z.1.val) eq)
      intro x hx
      have hx' := (mem_filter.mp hx).2
      omega
    · refine small ht h.2 _ ?_ (congrArg (fun z => z.2.val) eq)
      intro x hx
      have hx' := (mem_filter.mp hx).2
      omega
  obtain ⟨a,ha,la⟩ := A.exists_min_image s hn
  obtain ⟨b,hb,lb⟩ := A.exists_max_image s hn
  obtain ⟨d,hd,ld⟩ := A.exists_min_image r hn
  obtain ⟨e,he,le⟩ := A.exists_max_image r hn
  let G := box a b ∪ box a d ∪ box d b ∪ box a e ∪ box e b
  have cov : A ⊆ insert a (insert b (insert d (insert e G))) := by
    intro x hx
    simp only [mem_insert]
    by_cases u : x = a ∨ x = b ∨ x = d ∨ x = e
    · rcases u with u|u|u|u <;> simp [u]
    right; right; right; right
    have sa := la x hx
    have sb := lb x hx
    have rd := ld x hx
    have re := le x hx
    have ne (z : X) (hz : x ≠ z) : s x ≠ s z ∧ r x ≠ r z :=
      ⟨fun f => hz (si f),fun f => hz (ri f)⟩
    have na := ne a (fun f => u (.inl f))
    have nb := ne b (fun f => u (.inr (.inl f)))
    have nd := ne d (fun f => u (.inr (.inr (.inl f))))
    have nh := ne e (fun f => u (.inr (.inr (.inr f))))
    simp only [G, mem_union, box, mem_filter, hx, true_and]
    by_cases high : r a < r x ∧ r b < r x
    · by_cases z : s x < s e
      · exact .inl (.inr ⟨by omega, z, .inl ⟨high.1,by omega⟩⟩)
      · exact .inr ⟨by omega, by omega, .inr ⟨high.2,by omega⟩⟩
    left; left
    by_cases low : r x < r a ∧ r x < r b
    · by_cases z : s x < s d
      · exact .inl (.inr ⟨by omega, z, .inr ⟨by omega,low.1⟩⟩)
      · exact .inr ⟨by omega, by omega, .inl ⟨by omega,low.2⟩⟩
    exact .inl (.inl ⟨by omega, by omega, by omega⟩)
  have s1 := card_le_card cov
  have s2 : (insert a (insert b (insert d (insert e G)))).card ≤ G.card + 4 := by
    have h1 := card_insert_le e G
    have h2 := card_insert_le d (insert e G)
    have h3 := card_insert_le b (insert d (insert e G))
    have h4 := card_insert_le a (insert b (insert d (insert e G)))
    omega
  have g1 := card_union_le (box a b) (box a d)
  have g2 := card_union_le (box a b ∪ box a d) (box d b)
  have g3 := card_union_le (box a b ∪ box a d ∪ box d b) (box a e)
  have g4 := card_union_le (box a b ∪ box a d ∪ box d b ∪ box a e) (box e b)
  have ca := bound a b ha hb
  have cb := bound a d ha hd
  have cd := bound d b hd hb
  have ce := bound a e ha he
  have cf := bound e b he hb
  have big : 5*t < A.card := hc
  unfold G at s1 s2
  omega
end Jewel
