import TuranK5.Pattern26
import TuranK5.Expansion

namespace TuranK5

def label26 (M : Nat) (x : Fin (N*M)) : Fin 26 :=
  ⟨project weight_sum M x, project_lt weight_sum M x⟩

theorem label26_count (M : Nat) (i : Fin 26) :
    ((List.finRange (N*M)).map (fun x => (label26 M x).val)).count i.val = weight i.val * M := by
  change ((List.finRange (N*M)).map (project weight_sum M)).count i.val = _
  rw [project_list]
  exact blocks_multiplicity _ _ _ List.nodup_range (List.mem_range.mpr i.isLt)

def blowup26 (M : Nat) : Graph (N*M) := expand weight_sum M present

theorem blowup26_k5_free (M : Nat) : IsK5Free (blowup26 M) := by
  intro a b c d e ab bc cd de
  exact pattern26_k5_free (project_mono weight_sum M ab) (project_mono weight_sum M bc)
    (project_mono weight_sum M cd) (project_mono weight_sum M de) (project_lt weight_sum M e)

theorem blowup26_edgeCount (M : Nat) :
    6 * edgeCount (blowup26 M) + 102126306867 * M^2 = 13323806380311147 * M^3 := by
  rw [← quadratic26, ← cubic26]
  exact expansion_count weight_sum M present no_diagonal

end TuranK5
