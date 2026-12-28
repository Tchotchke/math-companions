import Density81
import FiberOpt

/-! Corollary 1, upper bounds for P-colorable subgraphs. The orientation and
height map below reduce each obstructing palette to the fiber estimate. -/

noncomputable section
namespace Gate
namespace Fiber
variable {C : Type}

open Classical in
def level (T : Rel C) (x : C) : Fin 3 :=
  if middle T x then (if deep T x then 2 else 1) else 0

theorem level_hom {T : Rel C} (disj : ¬ overlap T) (short : ¬ walk T) :
    ∀ x y z, T x y z → P (level T x) (level T y) (level T z) := by
  intro x y z h
  have my : middle T y := ⟨x,z,h⟩
  have mz : ¬ middle T z := by
    rintro ⟨a,b,e⟩
    exact disj ⟨a,z,b,x,y,e,h⟩
  by_cases mx : middle T x
  · have dy : deep T y := ⟨x,z,mx,h⟩
    have dx : ¬ deep T x := by
      rintro ⟨u,v,⟨a,b,e⟩,f⟩
      exact short ⟨a,u,b,x,v,y,z,e,f,h⟩
    simp [P, level, mx, my, mz, dx, dy]
  · by_cases dy : deep T y <;> simp [P, level, mx, my, mz, dy]

/-- Choose the orientation in which the height map is a homomorphism. -/
theorem orient [Fintype C] {T : Rel C} {H : List Triple} (sub : H ⊆ graph)
    (bad : ¬ Good H T) :
    ∃ U : Rel C, den U = den T ∧ ¬ Good H U ∧ ¬ overlap U ∧ ¬ walk U := by
  have no : ¬ Good graph T := fun h => bad (restrictGood sub h)
  by_cases h : overlap T
  · exact ⟨rev T,reverseDen T,fun g => bad (revGood g),fun z => no (overlapsGood h z),
      fun w => no (revGood (walkGood w))⟩
  · exact ⟨T,rfl,bad,h,fun w => no (walkGood w)⟩

end Fiber

open Fiber

/-- Every value in the spectrum obeys the missing mass inequality for some
point of the simplex, with the original list length as denominator. -/
theorem spectrum_missing_mass {H : List Triple} (sub : H ⊆ graph) (pos : 0 < H.length)
    (g : Good H P) {d : ℝ} (hd : d ∈ spectrum H) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
      least a b c / (H.length : ℝ) ≤ mass a b c - d := by
  obtain ⟨C,inst,T,hn,bad,rfl⟩ := hd
  obtain ⟨U,eq,badU,disj,short⟩ := orient sub bad
  rw [← eq]
  let φ := level U
  exact ⟨propn φ 0, propn φ 1, propn φ 2, propn_nonneg φ _, propn_nonneg φ _,
    propn_nonneg φ _, propn_sum φ hn, missing_mass φ g badU pos hn (level_hom disj short)⟩

/-- A common cap for all palettes, so the gap survives taking the supremum. -/
theorem colorable_bound {H : List Triple} (sub : H ⊆ graph) (pos : 0 < H.length)
    (g : Good H P) {N : ℝ} (hN : 5 ≤ N) (cap : (H.length : ℝ) ≤ N) :
    sSup (spectrum H) ≤ peak ((3+1/N)/4) := by
  apply Real.sSup_le
  · intro d hd
    obtain ⟨a,b,c,ha,hb,hc,tot,loss⟩ := spectrum_missing_mass sub pos g hd
    exact optimize ha hb hc tot (by exact_mod_cast pos) cap hN loss
  · obtain ⟨lo,hi⟩ := coeff_bounds hN
    exact le_trans (by norm_num) (peak_lower (by linarith) hi)

/-- The maximum is attained at the radical expression root (241/320). -/
theorem cubic_max80 :
    IsGreatest ((fun y : ℝ => y*(1-y)*(1-241/320*y)) '' Set.Icc 0 1) (peak (241/320)) ∧
      168184666547 / 10^12 < peak (241/320) ∧ peak (241/320) < 168184666548 / 10^12 :=
  ⟨Fiber.maximum (by norm_num) (by norm_num), peak80_interval⟩

theorem colorable_cubic80 {H : List Triple} (sub : H ⊆ graph) (pos : 0 < H.length)
    (small : H.length ≤ 80) (g : Good H P) :
    sSup (spectrum H) ≤ sSup ((fun y : ℝ => y*(1-y)*(1-241/320*y)) '' Set.Icc 0 1) := by
  rw [cubic_max80.1.csSup_eq, show (241:ℝ)/320 = (3+1/80)/4 by norm_num]
  exact colorable_bound sub pos g (by norm_num) (by exact_mod_cast small)

theorem colorable_gap {H : List Triple} (sub : H ⊆ graph) (pos : 0 < H.length)
    (small : H.length ≤ 107) (g : Good H P) :
    sSup (spectrum H) < target ∧
      (H.length ≤ 80 → sSup (spectrum H) < 168184667 / 10^9) := by
  constructor
  · exact lt_of_le_of_lt
      (colorable_bound sub pos g (N := 107) (by norm_num) (by exact_mod_cast small))
      (peak_lt (by norm_num) (by norm_num))
  · intro h80
    have h := colorable_cubic80 sub pos h80 g
    rw [cubic_max80.1.csSup_eq] at h
    exact h.trans_lt peak80_lt

end Gate
