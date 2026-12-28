import Specialization

/-! Theorem A and Theorem C for individual finite simple 3-graphs.
All external mathematical inputs are parameters of the theorems. -/
namespace Jewel
noncomputable section
open Polynomial Filter

def Lamaison : Prop := ∀ (n : ℕ) (F : Rel (Fin n)), Cubic.Simple F → PaletteTheorem F

/-- Unbounded integral irreducible specializations of a primitive pencil.
Only the degree-preserving, linear-in-the-parameter case is used. -/
def LinearHIT : Prop :=
  ∀ (U D : ℚ[X]) (d : ℕ), 2 ≤ d → IsCoprime U D → D.natDegree = d →
    (∀ q : ℕ, 0 < q → (U + q • D).natDegree = d) →
    ∀ Q₀ : ℕ, ∃ q : ℕ, Q₀ ≤ q ∧ Irreducible (U + q • D)

def HasEdge {V : Type} (F : Rel V) := ∃ a b c, F a b c

/-- In particular, the graphs are in the paper's one-edge-or-more convention. -/
theorem block_realization (lam : Lamaison) (kk : KKLT16_General)
    {q m : ℕ} [NeZero m] {n : Fin m → ℕ} (hq : 0 < q) (hn : ∀ i, 0 < n i) :
    ∃ (v : ℕ) (F : Rel (Fin v)), Cubic.Simple F ∧ HasEdge F ∧ piUniform F = Block.lag q n := by
  have hN : 0 < Block.total q n := hq.trans_le (Nat.le_add_right _ _)
  obtain ⟨v,F,hs,hbad,hmaps⟩ := Block.realize kk (Block.layout_starts q n) hN
  refine ⟨v,F,hs,?_,?_⟩
  · by_contra h
    apply hbad
    refine ⟨fun i => (i.val:ℤ),fun _ _ => ⟨0,hN⟩,?_,fun _ _ => rfl,?_⟩
    · intro i j h
      exact Fin.ext (Int.ofNat_injective h)
    · exact fun a b c he => False.elim (h ⟨a,b,c,he⟩)
  · rw [show piUniform F = _ from lam v F hs,Block.clone_eq]
    exact (Block.weightedSpectrum hq hn hbad hmaps).csSup_eq

namespace Recovery

def pairs (d : ℕ) := d / 2 - 1
def count (d : ℕ) := d % 2 + pairs d + 1
def blocks (d : ℕ) : Fin (count d) → ℕ := sizes (d%2) (pairs d)

theorem count_eq {d : ℕ} (hd : 2 ≤ d) : count d = (d+1)/2 := by
  unfold count pairs; omega

/-- Equation (7) in zero-based indexing. -/
theorem blocks_eq (d : ℕ) (j : Fin (count d)) :
    blocks d j = if d%2 = 0 then count d + 1 - j.val else count d - j.val := by
  unfold blocks sizes count
  split <;> omega

theorem pencil (e k q : ℕ) : U e k + q • D e k = G e k q := by
  rw [G,nsmul_eq_mul,C_eq_natCast]

theorem good_parameters (hit : LinearHIT) {d : ℕ} (hd : 2 ≤ d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, 0 < φ i ∧ Irreducible (G (d%2) (pairs d) (φ i)) := by
  have he : d%2 ≤ 1 := by omega
  have eq : 2*(pairs d+1)+d%2 = d := by unfold pairs; omega
  have good := hit _ _ d hd (critical_coprime he (pairs d)) ((D_top he _).1.trans eq)
    (fun q hq => by rw [pencil,(G_top he _ hq).1,eq])
  apply Nat.exists_strictMono_subsequence
    (P := fun q => 0 < q ∧ Irreducible (G (d%2) (pairs d) q))
  intro N
  obtain ⟨q,hq,hi⟩ := good (N+1)
  rw [pencil] at hi
  exact ⟨q,hq,by omega,hi⟩

end Recovery
open Recovery

theorem theorem_A (lam : Lamaison) (kk : KKLT16_General) (hit : LinearHIT)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (n : ℕ → ℕ) (F : ∀ i, Rel (Fin (n i))),
      (∀ i, Cubic.Simple (F i) ∧ HasEdge (F i)) ∧
      StrictMono (fun i => piUniform (F i)) ∧
      Tendsto (fun i => piUniform (F i)) atTop (nhds (1/2)) ∧
      ∀ i, (minpoly ℚ (piUniform (F i))).natDegree = d := by
  have he : d%2 ≤ 1 := by omega
  have hn := sizes_pos he (pairs d)
  obtain ⟨φ,hφ,hg⟩ := good_parameters hit hd
  choose n F hs hem hv using fun i => block_realization lam kk (hg i).1 hn
  refine ⟨n,F,fun i => ⟨hs i,hem i⟩,?_,?_,?_⟩
  · intro i j hij
    simp only [hv]
    exact Block.lag_mono hn (hg i).1 (hφ hij)
  · simp only [hv]
    exact (Block.lag_limit hn).comp hφ.tendsto_atTop
  · intro i
    obtain ⟨t,_,_,hr,deg,_⟩ := minimizing_weight he (pairs d) (hg i).1
    rw [hv,deg,root_degree (hg i).2 hr,(G_top he _ (hg i).1).1]
    unfold pairs
    omega

/-- The explicit four-color value, independent of all three external inputs. -/
theorem theorem_C_four :
    let l := Block.lag 1 ![2,1]
    0 < l ∧ 4*l^3 + 152*l^2 + 288*l - 117 = 0 ∧
      ∀ x : ℝ, 0 < x → 4*x^3 + 152*x^2 + 288*x - 117 = 0 → x = l :=
  four_color

theorem theorem_C_full (lam : Lamaison) (kk : KKLT16_General) (q : ℕ) (hq : 0 < q) :
    ∃ (n : ℕ) (F : Rel (Fin n)), Cubic.Simple F ∧ HasEdge F ∧
      piUniform F = Block.lag q ![2,1] ∧
      (minpoly ℚ (piUniform F)).natDegree = if q = 8 ∨ q = 63 then 2 else 3 := by
  have hn : ∀ i : Fin 2, 0 < (![2,1] : Fin 2 → ℕ) i := by rw [← cubic_sizes]; exact sizes_pos (by decide) 0
  obtain ⟨n,F,hs,he,hv⟩ := block_realization lam kk hq hn
  exact ⟨n,F,hs,he,hv,by rw [hv]; exact cubic_degree hq⟩

end
end Jewel
