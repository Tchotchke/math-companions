import TuranK5.Map
import TuranK5.Count

namespace TuranK5

theorem blocks_length (w : Nat → Nat) (M : Nat) (l : List Nat) :
    (blocks w M l).length = singles w l * M := by
  induction l with
  | nil => simp [blocks, singles]
  | cons i l ih => simp [blocks, singles, Nat.add_mul] at ih ⊢; exact ih

theorem blocks_mem {w : Nat → Nat} {M : Nat} {l : List Nat} {i : Nat}
    (h : i ∈ blocks w M l) : i ∈ l := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  exact (List.mem_replicate.mp h).2.symm ▸ hj

theorem blocks_ordered (w : Nat → Nat) (M : Nat) {l : List Nat}
    (h : l.Pairwise (· < ·)) : (blocks w M l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    change List.Pairwise _ (List.replicate (w i * M) i ++ blocks w M l)
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)),
      ih h₂, ?_⟩
    intro x hx y hy
    rw [(List.mem_replicate.mp hx).2]
    exact Nat.le_of_lt (h₁ y (blocks_mem hy))

theorem blocks_multiplicity (w : Nat → Nat) (M i : Nat) {l : List Nat}
    (h : l.Nodup) (hi : i ∈ l) : (blocks w M l).count i = w i * M := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,h⟩ := List.nodup_cons.mp h
    change (List.replicate (w j * M) j ++ blocks w M l).count i = _
    rw [List.count_append, List.count_replicate]
    by_cases he : j = i
    · subst i
      simp [List.count_eq_zero_of_not_mem (fun hh => hj (blocks_mem hh) :
        j ∉ blocks w M l)]
    · simp [he, ih h ((List.mem_cons.mp hi).resolve_left (Ne.symm he))]

/-- A consecutive interval of vertices for every label, with total size L times M. -/
def project {s L : Nat} {w : Nat → Nat} (h : singles w (List.range s) = L)
    (M : Nat) (x : Fin (L*M)) : Nat :=
  (blocks w M (List.range s))[x.val]'(by rw [blocks_length,h]; exact x.isLt)

variable {s L : Nat} {w : Nat → Nat} (h : singles w (List.range s) = L) (M : Nat)

theorem project_lt (x : Fin (L*M)) : project h M x < s :=
  List.mem_range.mp (blocks_mem (List.getElem_mem _))

theorem project_mono {x y : Fin (L*M)} (xy : x < y) : project h M x ≤ project h M y :=
  List.pairwise_iff_getElem.mp (blocks_ordered w M List.pairwise_lt_range)
    x.val y.val _ _ xy

theorem project_list : (List.finRange (L*M)).map (project h M) =
    blocks w M (List.range s) := by
  apply List.ext_getElem (by simp [blocks_length,h])
  intro i hi hj
  rw [List.getElem_map, List.getElem_finRange]
  rfl

def expand (f : Nat → Nat → Nat → Bool) : Graph (L*M) :=
  ⟨fun x y z => f (project h M x) (project h M y) (project h M z)⟩

theorem expansion_count (f : Nat → Nat → Nat → Bool)
    (hd : ∀ i ∈ List.range s, f i i i = false) :
    let g := fun i j k => (f i j k).toNat
    6 * edgeCount (expand h M f) + quadratic w g (List.range s) * M^2 =
      cubic w g (List.range s) * M^3 := by
  have eqn := blocks_count w (fun i j k => (f i j k).toNat) M (List.range s)
    (fun i hi => by simp [hd i hi])
  rw [← project_list h M, triples_map] at eqn
  exact eqn

end TuranK5
