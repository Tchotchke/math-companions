import PaletteMax
import PaletteClones

/-! Tree palette duality and the maximum for every height (Lemmas 16 and 18).
The conclusion uses the unweighted spectrum from Density. The external
identification of that supremum with a uniform Turán density is separate. -/

namespace Jewel

noncomputable section

/-- The homogeneous bound also allows multiplicity zero at individual colors. -/
theorem finS_clone_bound {h : ℕ} (k : Fin (h+1) → ℕ) : den (clone (finS h) k) ≤ a h := by
  rw [den, clone_count, clone_card]
  have hk (i) : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
  exact div_le_of_le_mul₀ (pow_nonneg (Finset.sum_nonneg fun i _ => hk i) 3)
    (a_bounds h).1 (weighted_finS_bound hk)

theorem finS_blowups_lub (h : ℕ) : IsLUB (blowups (finS h)) (a h) := by
  constructor
  · rintro _ ⟨k,_,rfl⟩
    exact finS_clone_bound k
  · intro u hu
    obtain ⟨w,hw,eq⟩ := (weighted_finS_max h).1
    exact eq ▸ clone_upper hu hw

/-- Positive integer multiplicities suffice to approach the exact weighted maximum. -/
theorem finS_blowups_sup (h : ℕ) : sSup (blowups (finS h)) = a h :=
  (finS_blowups_lub h).sSup_eq

/-- Allowing zero copies of some colors gives the same supremum. -/
theorem finS_nonempty_blowups_sup (h : ℕ) :
    sSup {d | ∃ k : Fin (h+1) → ℕ, 0 < Fintype.card (CopiesOf k) ∧
      den (clone (finS h) k) = d} = a h := by
  apply IsLUB.sSup_eq
  constructor
  · rintro _ ⟨k,_,rfl⟩
    exact finS_clone_bound k
  · intro u hu
    apply (finS_blowups_lub h).2
    rintro _ ⟨k,hk,rfl⟩
    exact hu ⟨k,copies_pos hk,rfl⟩

variable {V : Type} {F : Rel V} {h : ℕ}

private theorem bad_finS (bad : ¬ Good F (S h)) : ¬ Good F (finS h) :=
  fun g => bad (transfer g Fin.val (fun _ _ _ e => e))

/-- Every palette missing F maps into the finite rank palette. Pushing its
weights onto ranks gives an upper bound, attained by the rank palette itself. -/
theorem tree_weighted_max (g : Good F (Tree h)) (bad : ¬ Good F (S h)) :
    IsGreatest (weightedSpectrum F) (a h) := by
  constructor
  · obtain ⟨w,hw,he⟩ := (weighted_finS_max h).1
    exact ⟨_,inferInstance,finS h,w,hw,bad_finS bad,he⟩
  · rintro _ ⟨D,inst,T,w,hw,hn,rfl⟩
    have no : ¬ HomExists (Tree h) T := by
      rintro ⟨f,hf⟩
      exact hn (transfer g f hf)
    obtain ⟨f,hf⟩ := (tree_rank_duality_fin T h).mpr no
    exact (weighted_le_push hf hw).trans ((weighted_finS_max h).2
      ⟨pushWeight f w,push_probability f hw,rfl⟩)

/-- The unweighted upper bound follows from uniform weights. For the lower
bound, every unweighted blowup of the rank palette still fails to color F. -/
theorem tree_palette {V : Type} {F : Rel V} {h : ℕ} (g : Good F (Tree h))
    (bad : ¬ Good F (S h)) : sSup (spectrum F) = a h := by
  have sub := blowups_subset_spectrum (bad_finS bad)
  have upper : a h ∈ upperBounds (spectrum F) :=
    fun _ hx => (tree_weighted_max g bad).2 (uniform_inclusion F hx)
  have lub : IsLUB (spectrum F) (a h) :=
    ⟨upper,fun _ hu => (finS_blowups_lub h).2 (fun _ hx => hu (sub hx))⟩
  exact lub.sSup_eq

end
end Jewel
