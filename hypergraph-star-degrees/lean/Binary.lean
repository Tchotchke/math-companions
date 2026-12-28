import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card

open Finset
namespace Spine

def Omits {d : ℕ} (S : Finset (Fin d → Bool)) : Prop :=
  ∀ i j : Fin d, i ≠ j → ∃ a b : Bool, ∀ s ∈ S, s i = a → s j ≠ b

private def front {d : ℕ} (b : Bool) (u : Fin d → Bool) : Fin (d+1) → Bool :=
  Fin.cons b u

private def sectionAt {d : ℕ} (b : Bool) (S : Finset (Fin (d+1) → Bool)) :=
  univ.filter (fun u : Fin d → Bool => front b u ∈ S)

private lemma mem_section {d : ℕ} {S : Finset (Fin (d+1) → Bool)}
    {u : Fin d → Bool} {b : Bool} : u ∈ sectionAt b S ↔ front b u ∈ S := by
  simp [sectionAt]

private lemma card_section {d : ℕ} (S : Finset (Fin (d+1) → Bool)) (b : Bool) :
    (sectionAt b S).card = (S.filter fun s => s 0 = b).card := by
  apply card_bij (fun u _ => front b u)
  · intro u hu
    exact mem_filter.mpr ⟨mem_section.mp hu, by simp [front]⟩
  · intro u _ v _ h
    funext i
    simpa [front] using congrFun h i.succ
  · intro s hs
    obtain ⟨hm, h⟩ := mem_filter.mp hs
    have he : front b (Fin.tail s) = s := by rw [← h]; exact Fin.cons_self_tail s
    exact ⟨Fin.tail s, mem_section.mpr (by rwa [he]), he⟩

theorem binary_bound {d : ℕ} (S : Finset (Fin d → Bool)) (h : Omits S) :
    S.card ≤ d+1 := by
  induction d with
  | zero =>
    apply card_le_one.mpr
    exact fun _ _ _ _ => funext (fun i => Fin.elim0 i)
  | succ d ih =>
    let A := sectionAt false S
    let B := sectionAt true S
    have hun : (A ∪ B).card ≤ d+1 := by
      apply ih
      intro i j hij
      obtain ⟨a,b,hp⟩ := h i.succ j.succ (by simpa)
      refine ⟨a,b,?_⟩
      intro u hu
      rcases mem_union.mp hu with h'|h'
      · simpa [front] using hp _ (mem_section.mp h')
      · simpa [front] using hp _ (mem_section.mp h')
    have hint : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      funext i
      obtain ⟨a,b,hp⟩ := h 0 i.succ (Fin.succ_ne_zero i).symm
      have miss : ∀ w ∈ A ∩ B, w i ≠ b := by
        intro w hw
        have hw' : front a w ∈ S := by
          cases a
          · exact mem_section.mp (mem_inter.mp hw).1
          · exact mem_section.mp (mem_inter.mp hw).2
        simpa [front] using hp _ hw'
      have h1 := miss u hu
      have h2 := miss v hv
      cases b <;> cases he : u i <;> cases he' : v i <;> simp_all only
    have he : A.card + B.card = S.card := by
      unfold A B
      rw [card_section, card_section]
      simpa using card_filter_add_card_filter_not (s := S) (fun s => s 0 = false)
    have := card_union_add_card_inter A B
    omega
end Spine
