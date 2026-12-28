import Transfer
import Clones

namespace Jewel.Cubic
noncomputable section

abbrev Idx := Bool × Bool
abbrev Colors := Fin 9 ⊕ Fin 9
abbrev Others (i : Idx) := {j : Idx // j ≠ i}
abbrev Mixed (i : Idx) := Colors × (Others i → Colors × Bool)
def Q (i : Idx) := treePair i.1 i.2

def productAt (i : Idx) : Rel (Mixed i) := fun a b c =>
  Q i a.1 b.1 c.1 ∧ ∀ j : Others i, sym (Q j.val) (a.2 j) (b.2 j) (c.2 j)

theorem diagonal (i : Idx) : HomExists (Q i) (productAt i) := by
  have target (j : Others i) : HomExists (Q i) (sym (Q j.val)) :=
    E1 i.1 i.2 j.val.1 j.val.2
  unfold HomExists at target
  choose f hf using target
  exact ⟨fun a => (a,fun j => f j a),fun a b c h => ⟨h,fun j => hf j a b c h⟩⟩

theorem mixed_obstruction (i : Idx) :
    ¬HomExists (productAt i) four ∧ ¬HomExists (productAt i) (rev four) := by
  obtain ⟨f,hf⟩ := diagonal i
  have lift {T : Rel (Fin 4)} : HomExists (productAt i) T → HomExists (Q i) T := by
    rintro ⟨g,hg⟩
    exact ⟨fun a => g (f a), fun a b c e => hg _ _ _ (hf _ _ _ e)⟩
  exact ⟨(pair_no_four i.1 i.2).1 ∘ lift,(pair_no_four i.1 i.2).2 ∘ lift⟩

def Simple {V : Type} (G : Rel V) :=
  ∀ x y z, G x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G y x z ∧ G x z y

/-- Sufficiency direction of KKLT Theorem 16 for the four specified palettes. -/
def KKLT16 : Prop :=
  (∀ i, ¬ HomExists (productAt i) four ∧ ¬ HomExists (productAt i) (rev four)) →
    ∃ (n : ℕ) (G : Rel (Fin n)), Simple G ∧ ¬ Good G four ∧ ∀ i, Good G (Q i)

theorem cubic_single (kk : KKLT16)
    (lam : ∀ (n : ℕ) (G : Rel (Fin n)), Simple G → PaletteTheorem G) :
    ∃ (n : ℕ) (G : Rel (Fin n)), Simple G ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ critical t = 0 ∧ piUniform G = scalar t) ∧
      minpoly ℚ (piUniform G) = valuePoly ∧ (minpoly ℚ (piUniform G)).natDegree = 3 := by
  obtain ⟨n,G,hs,hn,hg⟩ := kk mixed_obstruction
  have hp : ¬ Good G P := hn ∘ (good_four_iff G).mpr
  have hb := (bothTrees_iff G).mpr (fun s t => hg (s,t))
  obtain ⟨⟨t,a,b,c,_,e⟩,poly,deg⟩ := weighted_spectrum_cubic hp hb
  refine ⟨n,G,hs,?_⟩
  rw [show piUniform G = _ from lam n G hs,clone_eq hp hb]
  exact ⟨⟨t,a,b,c,e⟩,poly,deg⟩

end
end Jewel.Cubic
