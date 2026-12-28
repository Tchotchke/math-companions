import Subgraphs
import FiberLift
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Choose

namespace Gate
open Finset
noncomputable section

/- All subgraphs are represented by edge sets on the original 17 labels.
   The palette language uses a list only for testing membership. -/
def Free (H : Finset Triple) {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ f : ℕ → Fin n, Set.InjOn f (Set.Icc 1 17) ∧
    ∀ e ∈ H, {f e.1, f e.2.1, f e.2.2} ∈ E

def Uniform {n : ℕ} (E : Finset (Finset (Fin n))) (d μ : ℝ) : Prop :=
  ∀ U : Finset (Fin n), d * (Nat.choose U.card 3 : ℝ) - μ * (n : ℝ)^3 ≤
    ((E.filter (fun e => e ⊆ U)).card : ℝ)

def piUniform (H : Finset Triple) : ℝ :=
  sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧ ∀ μ > 0, ∀ N : ℕ, ∃ n ≥ N,
    ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) ∧ Free H E ∧ Uniform E d μ}

/-- Lamaison's Theorem 1.1, only for the specified graph. -/
def PaletteTheorem (H : Finset Triple) := piUniform H = sSup (spectrum H.toList)

theorem labeled_count : (Icc core81 F17).card = 2^26 := by
  rw [card_Icc_finset sub17, card17, card81]

theorem sizes_realized (i : Fin 27) :
    ∃ H : Finset Triple, core81 ⊆ H ∧ H ⊆ F17 ∧ H.card = 81+i.val :=
  exists_subsuperset_card_eq sub17 (by rw [card81]; omega) (by rw [card17]; omega)

variable {H : Finset Triple}

theorem palette_iff (sub : H ⊆ F17) (pos : H.Nonempty) :
    sSup (spectrum H.toList) = (35 + 13 * √13) / 486 ↔ ¬ Good H.toList P := by
  refine ⟨?_, fun bad => palette_value bad (sub_list sub)⟩
  intro eq g
  have u := colorable_gap (sub_list sub) (by rw [length_toList]; exact card_pos.mpr pos)
    (by rw [length_toList,← card17]; exact card_le_card sub) g
  exact u.1.ne eq

theorem density_iff (sub : H ⊆ F17) (pos : H.Nonempty)
    (bridge : PaletteTheorem H) :
    piUniform H = (35 + 13 * √13) / 486 ↔ ¬ Good H.toList P := by
  rw [show piUniform H = _ from bridge, palette_iff sub pos]

theorem density_gap (sub : H ⊆ F17) (pos : H.Nonempty)
    (small : H.card ≤ 80) (g : Good H.toList P) (bridge : PaletteTheorem H) :
    piUniform H < 168184667 / 10^9 := by
  have u := colorable_gap (sub_list sub) (by rw [length_toList]; exact card_pos.mpr pos)
    (by rw [length_toList,← card17]; exact card_le_card sub) g
  rw [show piUniform H = _ from bridge]
  exact u.2 (by rwa [length_toList])

theorem corollary_1_minimal
    (lamaison : ∀ H : Finset Triple, H ⊆ F17 → H.Nonempty → PaletteTheorem H) :
    (∀ H : Finset Triple, core81 ⊆ H → H ⊆ F17 →
      piUniform H = (35 + 13 * √13) / 486) ∧
    (∀ H : Finset Triple, H.Nonempty → H ⊂ core81 →
      piUniform H < 168184667 / 10^9) ∧
    168184667 / 10^9 < piUniform core81 := by
  have pos : core81.Nonempty := card_pos.mp (by rw [card81]; decide)
  have eq (H : Finset Triple) (lo : core81 ⊆ H) (hi : H ⊆ F17) :
      piUniform H = (35 + 13 * √13) / 486 :=
    (density_iff hi (pos.mono lo) (lamaison H hi (pos.mono lo))).mpr (no_color_above lo)
  refine ⟨eq,?_,?_⟩
  · intro H nh lt
    have sub := Subset.trans lt.1 sub17
    have small := card_lt_card lt
    rw [card81] at small
    exact density_gap sub nh (by omega) (color_below lt) (lamaison H sub nh)
  rw [eq core81 (Subset.refl _) sub17]
  exact cutoff_lt

theorem density_iff_F17 (sub : H ⊆ F17) (pos : H.Nonempty)
    (bridge : PaletteTheorem H) (parent : PaletteTheorem F17) :
    piUniform H = piUniform F17 ↔ ¬ Good H.toList P := by
  have eq := (density_iff (Subset.refl F17) (pos.mono sub) parent).mpr (no_color_above sub17)
  rw [eq, density_iff sub pos bridge]

theorem density_cubic80 (sub : H ⊆ F17) (pos : H.Nonempty)
    (small : H.card ≤ 80) (g : Good H.toList P) (bridge : PaletteTheorem H) :
    piUniform H ≤ Fiber.peak (241/320) ∧ Fiber.peak (241/320) < 168184667 / 10^9 ∧
    (168184667 : ℝ) / 10^9 < (35 + 13 * √13) / 486 := by
  refine ⟨?_,Fiber.peak80_lt,cutoff_lt⟩
  rw [show piUniform H = _ from bridge, ← cubic_max80.1.csSup_eq]
  exact colorable_cubic80 (sub_list sub) (by rw [length_toList]; exact card_pos.mpr pos)
    (by rwa [length_toList]) g

/-- These 27 graphs are pairwise nonisomorphic, since even their edge sets
cannot be in bijection. -/
theorem distinct_sizes
    (lamaison : ∀ H : Finset Triple, H ⊆ F17 → H.Nonempty → PaletteTheorem H) :
    ∃ G : Fin 27 → Finset Triple,
      (∀ i, core81 ⊆ G i ∧ G i ⊆ F17 ∧ (G i).card = 81+i.val ∧
        piUniform (G i) = (35 + 13 * √13) / 486) ∧
      ∀ i j, i ≠ j → ¬ Nonempty (↥(G i) ≃ ↥(G j)) := by
  choose G lo hi sz using sizes_realized
  refine ⟨G, fun i => ⟨lo i,hi i,sz i,(corollary_1_minimal lamaison).1 _ (lo i) (hi i)⟩,?_⟩
  rintro i j ne ⟨e⟩
  have eq := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_coe, sz, sz] at eq
  exact ne (Fin.ext (Nat.add_left_cancel eq))

end
end Gate
