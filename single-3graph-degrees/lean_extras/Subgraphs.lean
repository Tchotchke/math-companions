import Density81
import Deletions
import NoOrder81

namespace Gate
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev F17 := graph.toFinset
abbrev core81 := Fminus.toFinset

/-- The 26 entries of Corollary 1, in the printed order. -/
def removed : List Triple := [
  (1,3,9),(1,6,9),(1,8,9),(1,8,16),(1,9,11),(1,16,17),
  (2,8,10),(2,9,15),(2,9,16),(2,10,15),(2,11,12),(2,13,17),(2,14,17),
  (3,5,12),(4,6,9),(4,12,17),(5,6,7),(5,6,9),(5,6,14),(5,8,16),
  (5,9,15),(6,10,17),(7,10,15),(8,12,15),(8,12,17),(11,13,16)]

theorem graph_data : graph.Nodup ∧ graph.length = 107 ∧
    Fminus.Nodup ∧ Fminus.length = 81 ∧ removed.Nodup ∧ removed.length = 26 ∧
    graph.filter (fun t => decide (t ∉ removed)) = Fminus ∧
    (∀ t ∈ graph, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 17) := by
  decide +kernel

theorem all_vertices : ∀ i : Fin 17, ∃ t ∈ Fminus,
    i.val+1 = t.1 ∨ i.val+1 = t.2.1 ∨ i.val+1 = t.2.2 := by decide +kernel

theorem card17 : F17.card = 107 :=
  (List.toFinset_card_of_nodup graph_data.1).trans graph_data.2.1

theorem card81 : core81.card = 81 :=
  (List.toFinset_card_of_nodup graph_data.2.2.1).trans graph_data.2.2.2.1

theorem exact_deletions : core81 = F17 \ removed.toFinset := by
  ext e
  simp only [core81, F17, mem_sdiff, List.mem_toFinset]
  rw [← graph_data.2.2.2.2.2.2.1, List.mem_filter, decide_eq_true_eq]

theorem sub17 : core81 ⊆ F17 := exact_deletions ▸ sdiff_subset

theorem no_color_above {H : Finset Triple} (lo : core81 ⊆ H) :
    ¬ Good H.toList P := by
  intro g
  apply noP81
  exact restrictGood (fun _ h => mem_toList.mpr (lo (List.mem_toFinset.mpr h))) g

theorem color_below {H : Finset Triple} (lt : H ⊂ core81) : Good H.toList P := by
  obtain ⟨e,he,ne⟩ := exists_of_ssubset lt
  refine restrictGood ?_ (Deletions.every e (List.mem_toFinset.mp he))
  intro t ht
  have h := mem_toList.mp ht
  exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (lt.1 h),
    bne_iff_ne.mpr (ne_of_mem_of_not_mem h ne)⟩

theorem sub_list {H : Finset Triple} (sub : H ⊆ F17) : H.toList ⊆ graph :=
  fun _ he => List.mem_toFinset.mp (sub (mem_toList.mp he))

end Gate
