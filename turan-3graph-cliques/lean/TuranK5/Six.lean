import TuranK5.SixCheck
import TuranK5.Family
import TuranK5.Expansion

namespace TuranK5.Six

private def drop (m i : Nat) := if i < 12+2*m then i else i-2

private theorem drop_order {m i j : Nat} (hj : (j-12)/2 ≠ m) (h : i ≤ j) :
    drop m i ≤ drop m j := by
  unfold drop
  split <;> split <;> omega

private theorem drop_lt {m i n : Nat} (hm : m < 7) (hn : 6 ≤ n)
    (hi : i < 12+2*(n+1)) : drop m i < 12+2*n := by
  unfold drop
  split <;> omega

private theorem skip_drop {m i : Nat} (hi : (i-12)/2 ≠ m) : skipPair m (drop m i) = i := by
  unfold skipPair drop
  repeat' first | omega | split

/-- Among the first seven pairs there is always one unused pair. Repeatedly
remove such a pair until the six-pair check applies. -/
theorem free (n : Nat) (hn : 6 ≤ n) {a b c d e f : Nat}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (ef : e ≤ f)
    (hf : f < 12+2*n) : ¬ twenty a b c d e f := by
  induction n generalizing a b c d e f with
  | zero => omega
  | succ n ih =>
    by_cases small : n < 6
    · exact basis ab bc cd de ef (by omega)
    let l := [(a-12)/2,(b-12)/2,(c-12)/2,(d-12)/2,(e-12)/2,(f-12)/2]
    have missing : ∃ m ∈ List.range 7, m ∉ l := by
      apply Classical.byContradiction
      intro neg
      have sub : List.range 7 ⊆ l :=
        fun i hi => Classical.byContradiction fun h => neg ⟨i,hi,h⟩
      have len := List.nodup_range.length_le_of_subset sub
      simp [l] at len
    obtain ⟨m,hm,miss⟩ := missing
    simp only [l,List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
    obtain ⟨ha,hb,hc,hd,he,hf'⟩ := miss
    have ih' := ih (by omega) (drop_order (Ne.symm hb) ab) (drop_order (Ne.symm hc) bc)
      (drop_order (Ne.symm hd) cd) (drop_order (Ne.symm he) de) (drop_order (Ne.symm hf') ef)
      (drop_lt (List.mem_range.mp hm) (by omega) hf)
    intro h
    apply ih'
    have eqv (i j k u v w : Nat) :
        twenty (skipPair m i) (skipPair m j) (skipPair m k)
          (skipPair m u) (skipPair m v) (skipPair m w) ↔ twenty i j k u v w := by
      simp only [twenty, AllTen, skip_edge]
    apply (eqv _ _ _ _ _ _).mp
    rw [skip_drop (Ne.symm ha),skip_drop (Ne.symm hb),skip_drop (Ne.symm hc),
      skip_drop (Ne.symm hd),skip_drop (Ne.symm he),skip_drop (Ne.symm hf')]
    exact h

def L : Nat := 2214519650
def missingMass : Nat := 1737635166814747052261833052

set_option maxRecDepth 4096 in
theorem total : singles wt (List.range 612) = L := by decide +kernel

def graph (M : Nat) : Graph (L*M) := expand total M edge

theorem seed_free (M : Nat) : IsKkFree 6 (graph M) := by
  intro v hv clique
  have mono (i j : Fin 6) (hij : i < j) :=
    project_mono total M (hv i j hij)
  apply free 300 (by decide) (mono 0 1 (by decide)) (mono 1 2 (by decide))
    (mono 2 3 (by decide)) (mono 3 4 (by decide)) (mono 4 5 (by decide))
    (project_lt total M (v 5))
  have h (i j k : Fin 6) (ij : i < j) (jk : j < k) :
      edge (project total M (v i)) (project total M (v j)) (project total M (v k)) = true :=
    clique i j k ij jk
  unfold twenty AllTen
  repeat' first | constructor | exact h _ _ _ (by decide) (by decide)

theorem seed_family : Family 5 L missingMass (quadratic wt rule (List.range 612)) := by
  intro M
  refine ⟨graph M, seed_free M, ?_⟩
  have hc : 6 * edgeCount (graph M) + quadratic wt rule (List.range 612) * M^2 =
      mass 300 * M^3 := expansion_count total M edge (fun i _ => diagonal i)
  rw [hc, seed_mass, ← Nat.add_mul,
    show 9122584625779702863795291948 + missingMass = L^3 by decide]
  grind

theorem improved_five : Improved 5 := by
  refine ⟨L,missingMass*5^3,quadratic wt rule (List.range 612)*5^2,by decide,?_,by decide⟩
  rw [Nat.mul_comm 5 L]
  exact seed_family.scale 5

end TuranK5.Six
