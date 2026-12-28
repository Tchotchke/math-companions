import Minimal81
import Mathlib.Logic.Equiv.Fintype

/-! A subgraph can lose vertices as well as edges. Isolated labels have no
effect on the density, since embeddings extend in every host of order ≥ 18. -/
namespace Gate
open Finset
noncomputable section

def Supported (H : Finset Triple) (V : Finset ℕ) :=
  ∀ t ∈ H, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V

def FreeOn (V : Finset ℕ) (H : Finset Triple) {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ f : ℕ → Fin n, Set.InjOn f (↑V : Set ℕ) ∧
    ∀ e ∈ H, {f e.1, f e.2.1, f e.2.2} ∈ E

def piUniformOn (V : Finset ℕ) (H : Finset Triple) : ℝ :=
  sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧ ∀ μ > 0, ∀ N : ℕ, ∃ n ≥ N,
    ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧ FreeOn V H E ∧ Uniform E d μ}

variable {H : Finset Triple} {V : Finset ℕ}

private theorem host_labels {n : ℕ} (hn : 18 ≤ n) :
    ∃ f : ℕ → Fin n, Set.InjOn f (Set.Icc 1 17) := by
  refine ⟨fun i => ⟨i % n, Nat.mod_lt _ (by omega)⟩,?_⟩
  intro i hi j hj h
  have e : i % n = j % n := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt (hi.2.trans_lt hn),Nat.mod_eq_of_lt (hj.2.trans_lt hn)] at e
  exact e

theorem freeOn_iff {n : ℕ} (hn : 18 ≤ n) (sub : V ⊆ Icc 1 17)
    (supp : Supported H V) (E : Finset (Finset (Fin n))) :
    FreeOn V H E ↔ Free H E := by
  have inc : (↑V : Set ℕ) ⊆ Set.Icc 1 17 := fun _ hi => mem_Icc.mp (sub hi)
  constructor
  · rintro no ⟨f,inj,edges⟩
    exact no ⟨f,inj.mono inc,edges⟩
  rintro no ⟨f,inj,edges⟩
  obtain ⟨u,hu⟩ := host_labels hn
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : V => u i) (fun i : V => f i)
    (fun i j e => Subtype.ext (hu (inc i.property) (inc j.property) e))
    (fun i j e => Subtype.ext (inj i.property j.property e))
  have eq (i : ℕ) (hi : i ∈ V) : σ (u i) = f i := hσ ⟨i,hi⟩
  apply no
  refine ⟨fun i => σ (u i),fun _ ha _ hb e => hu ha hb (σ.injective e),?_⟩
  intro t ht
  obtain ⟨a,b,c⟩ := supp t ht
  dsimp only
  rw [eq _ a,eq _ b,eq _ c]
  exact edges t ht

theorem isolated_labels (sub : V ⊆ Icc 1 17) (supp : Supported H V) :
    piUniformOn V H = piUniform H := by
  unfold piUniformOn piUniform
  congr 1
  ext d
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,fun μ hμ N => ?_⟩
    obtain ⟨n,hn,E,he,hf,hu⟩ := h μ hμ (max N 18)
    exact ⟨n,le_trans (le_max_left _ _) hn,E,he,
      (freeOn_iff (le_trans (le_max_right _ _) hn) sub supp E).mp hf,hu⟩
  · rintro ⟨hd,h⟩
    refine ⟨hd,fun μ hμ N => ?_⟩
    obtain ⟨n,hn,E,he,hf,hu⟩ := h μ hμ (max N 18)
    exact ⟨n,le_trans (le_max_left _ _) hn,E,he,
      (freeOn_iff (le_trans (le_max_right _ _) hn) sub supp E).mpr hf,hu⟩

theorem empty_density : piUniform ∅ = 0 := by
  unfold piUniform
  convert Real.sSup_empty using 2
  apply Set.eq_empty_of_forall_notMem
  rintro d ⟨_,h⟩
  obtain ⟨n,hn,E,_,hf,_⟩ := h 1 zero_lt_one 18
  obtain ⟨f,inj⟩ := host_labels hn
  exact hf ⟨f,inj,by simp⟩

theorem vertex_deletion_omits_edge (lt : V ⊂ Icc 1 17) (sub : H ⊆ core81)
    (supp : Supported H V) : H ⊂ core81 := by
  obtain ⟨i,hi,hv⟩ := exists_of_ssubset lt
  obtain ⟨lo,hi⟩ := mem_Icc.mp hi
  obtain ⟨t,ht,eq⟩ := all_vertices ⟨i-1,by omega⟩
  have e : (⟨i-1,by omega⟩ : Fin 17).val+1 = i := Nat.sub_add_cancel lo
  rw [e] at eq
  refine ⟨sub,fun rev => hv ?_⟩
  obtain ⟨x,y,z⟩ := supp t (rev (List.mem_toFinset.mpr ht))
  rcases eq with rfl | rfl | rfl <;> assumption

theorem proper_subgraph_gap
    (lamaison : ∀ G : Finset Triple, G ⊆ F17 → G.Nonempty → PaletteTheorem G)
    (sub : V ⊆ Icc 1 17) (supp : Supported H V) (lt : H ⊂ core81) :
    piUniformOn V H < 168184667 / 10^9 ∧ (168184667 : ℝ) / 10^9 < piUniform core81 := by
  rw [isolated_labels sub supp]
  obtain ⟨_,gap,above⟩ := corollary_1_minimal lamaison
  refine ⟨?_,above⟩
  rcases eq_empty_or_nonempty H with rfl | h
  · rw [empty_density]
    norm_num
  exact gap H h lt

end
end Gate
