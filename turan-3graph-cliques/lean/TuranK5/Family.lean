import TuranK5.Extremal
import TuranK5.Estimate

namespace TuranK5

/-- A family on L*M vertices of clique number at most a.
D counts missing ordered mass and B is the correction for collisions. -/
def Family (a L D B : Nat) : Prop :=
  ∀ M, ∃ H : Graph (L*M), IsKkFree (a+1) H ∧
    6 * edgeCount H + B * M^2 + D * M^3 = (L*M)^3

variable {a b L R D E B F : Nat}

theorem Family.join (h : Family a L D B) (g : Family b R E F) :
    Family (a+b) (L+R) (D+E) (B+F+6*L*R) := by
  intro M
  rw [Nat.add_mul]
  obtain ⟨H,hH,cH⟩ := h M
  obtain ⟨G,hG,cG⟩ := g M
  refine ⟨_, combine_free hH hG, ?_⟩
  have eqn := combine_count true H G
  simp only [Bool.toNat_true] at eqn
  grind

theorem Family.scale (h : Family a L D B) (t : Nat) :
    Family a (L*t) (D*t^3) (B*t^2) := by
  intro M
  rw [Nat.mul_assoc]
  obtain ⟨H,hH,cH⟩ := h (t*M)
  exact ⟨H,hH,by grind⟩

def threshold (L B p q : Nat) : Nat := L * (q * B + 7 * p * L^3 + 1)

def Beats (k n p q : Nat) : Prop :=
  ∃ H : Graph n, IsKkFree k H ∧ p * choose3 n < q * edgeCount H

theorem Beats.ex_bound {k n p q : Nat} (h : Beats k n p q) :
    p * choose3 n < q * ex n k := by
  obtain ⟨H,fr,hH⟩ := h
  exact Nat.lt_of_lt_of_le hH (Nat.mul_le_mul_left _ (le_ex fr))

theorem density_of_cube {n p q e : Nat} (h : p * n^3 < q * (6 * e)) :
    p * choose3 n < q * e := by
  apply Nat.lt_of_mul_lt_mul_left (a := 6)
  rw [Nat.mul_left_comm, Nat.mul_left_comm 6 q]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (choose3_bound n)) h

theorem Family.large (h : Family a L D B) (ha : 2 ≤ a) (hl : 0 < L)
    (p q : Nat) (gap : p*L^3 + q*D < q*L^3)
    (n : Nat) (hn : threshold L B p q ≤ n) : Beats (a+1) n p q := by
  let M := n / L
  have hm : q * B + 7 * p * L^3 < M := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.mul_comm]
    exact hn
  have hD : D ≤ L^3 := by
    have : q*D < q*L^3 := by omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
  obtain ⟨H,hH,cH⟩ := h M
  have hc : (L^3-D)*M^3 ≤ 6 * edgeCount H + B*M^2 := by
    apply Nat.le_of_add_le_add_right (b := D*M^3)
    rw [← Nat.add_mul, Nat.sub_add_cancel hD,cH]
    exact Nat.le_of_eq (by grind)
  have gap' : p*L^3 < q*(L^3-D) := by rw [Nat.mul_sub]; omega
  have he := density_of_cube (estimate _ _ _ _ _ _ _ _ gap' hm (Nat.lt_mul_div_succ n hl) hc)
  obtain ⟨G,hG,cG⟩ := pad_graph H hH (by omega) (n%L)
  have padded : Beats (a+1) (L*M+n%L) p q :=
    ⟨G,hG, by rw [cG, Nat.div_add_mod]; exact he⟩
  simpa only [M, Nat.div_add_mod] using padded

/-- The leading term strictly improves on the conjectured missing fraction 4/a². -/
def Improved (a : Nat) : Prop :=
  ∃ L D B, 0 < L ∧ Family a (a*L) D B ∧ D < 4*a*L^3

theorem Improved.step (h : Improved a) : Improved (a+2) := by
  obtain ⟨L,D,B,hl,hf,gap⟩ := h
  have empty : Family 2 (2*L) ((2*L)^3) 0 := by
    intro M
    refine ⟨_, empty_free _ 3 (by decide), ?_⟩
    unfold edgeCount
    change 6 * triples (fun _ _ _ => 0) (List.finRange (2*L*M)) + _ + _ = _
    rw [triples_zero]
    grind
  refine ⟨L,D+(2*L)^3,B+0+6*(a*L)*(2*L),hl,?_,?_⟩
  · rw [Nat.add_mul]
    exact hf.join empty
  · rw [show 4*(a+2)*L^3 = 4*a*L^3 + (2*L)^3 by grind]
    exact Nat.add_lt_add_right gap _

end TuranK5
