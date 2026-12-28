import Std

namespace TuranK5

private theorem cube_succ_le (M : Nat) (hM : 1 ≤ M) :
    (M + 1)^3 ≤ M^3 + 7 * M^2 := by
  have hsq : M ≤ M^2 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul_left M hM
  have hexp : (M + 1)^3 = M^3 + 3 * M^2 + 3 * M + 1 := by grind
  omega

theorem estimate (A B L p q M n e : Nat)
    (ha : p * L^3 < q * A)
    (hm : q * B + 7 * p * L^3 < M) (hn : n < L * (M+1))
    (he : A * M^3 ≤ 6 * e + B * M^2) : p * n^3 < q * (6 * e) := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  have hcube := Nat.mul_le_mul_left p (Nat.pow_le_pow_left (Nat.le_of_lt hn) 3)
  have hgap : p * L^3 + 1 ≤ q * A := ha
  suffices p * n^3 + q * B * M^2 < q * (6 * e) + q * B * M^2 from
    Nat.lt_of_add_lt_add_right this
  calc
    p * n^3 + q * B * M^2
        ≤ p * (L * (M+1))^3 + q * B * M^2 := Nat.add_le_add_right hcube _
    _ = p * L^3 * (M+1)^3 + q * B * M^2 := by grind
    _ ≤ p * L^3 * (M^3 + 7 * M^2) + q * B * M^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (cube_succ_le M hM)) _
    _ = p * L^3 * M^3 + (q * B + 7 * p * L^3) * M^2 := by grind
    _ < p * L^3 * M^3 + M * M^2 :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos hM)) _
    _ = (p * L^3 + 1) * M^3 := by grind
    _ ≤ q * A * M^3 := Nat.mul_le_mul_right _ hgap
    _ = q * (A * M^3) := by grind
    _ ≤ q * (6 * e + B * M^2) := Nat.mul_le_mul_left q he
    _ = q * (6 * e) + q * B * M^2 := by grind

end TuranK5
