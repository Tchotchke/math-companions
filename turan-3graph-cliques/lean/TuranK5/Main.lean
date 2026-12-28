import TuranK5.Blowup
import TuranK5.Deletion

namespace TuranK5

theorem family26 : Family 4 N P 102126306867 := by
  intro M
  refine ⟨blowup26 M, (isK5Free_iff _).mp (blowup26_k5_free M), ?_⟩
  rw [blowup26_edgeCount, ← Nat.add_mul, show 13323806380311147 + P = N^3 by
    rw [missing_mass]; decide]
  grind

theorem improved_four : Improved 4 := by
  refine ⟨N,P*4^3,102126306867*4^2,by decide,?_,?_⟩
  · rw [Nat.mul_comm 4 N]
    exact family26.scale 4
  · rw [missing_mass]; decide

/-- The quadratic correction for the edges is smaller than the correction
for the full set of triples. The density stays strictly above its limit. -/
theorem blowup26_strict (M : Nat) (hM : 1 ≤ M) :
    4*N^3 * edgeCount (blowup26 M) > (3*N^3+9321) * choose3 (N*M) := by
  have hc := choose3_identity (N*M)
  have he := blowup26_edgeCount M
  have hs : M ≤ M^2 := by simpa [Nat.pow_succ] using Nat.mul_le_mul_left M hM
  unfold N at *
  grind

theorem turan_k5_disproof_exact (M : Nat) (hM : 1 ≤ M) :
    IsK5Free (blowup26 M) ∧
    4*N^3 * edgeCount (blowup26 M) > (3*N^3+9320) * choose3 (N*M) :=
  ⟨blowup26_k5_free M, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (by omega)) (blowup26_strict M hM)⟩

theorem turan_k5_all_n (n : Nat) (hn : 3 ≤ n) :
    ∃ H : Graph n, IsK5Free H ∧ 4*N^3 * edgeCount H > (3*N^3+9321) * choose3 n := by
  have big : Beats 5 (N*n) (3*N^3+9321) (4*N^3) :=
    ⟨_, (isK5Free_iff _).mp (blowup26_k5_free n), blowup26_strict n (by omega)⟩
  obtain ⟨H,hH,he⟩ := big.descend hn (by unfold N; omega)
  exact ⟨H, (isK5Free_iff H).mpr hH, he⟩

theorem turan_k5_ex_all_n (n : Nat) (hn : 3 ≤ n) :
    4*N^3 * ex n 5 > (3*N^3+9321) * choose3 n := by
  obtain ⟨H,hH,he⟩ := turan_k5_all_n n hn
  exact Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left _ (le_ex ((isK5Free_iff _).mp hH)))

theorem turan_k5_rational (p q : Nat) (h : p * (4*N^3) < q * (3*N^3+9321)) :
    ∀ n ≥ threshold N 102126306867 p q, ∃ H : Graph n,
      IsK5Free H ∧ q * edgeCount H > p * choose3 n := by
  intro n hn
  have gap : p*N^3 + q*P < q*N^3 := by
    rw [missing_mass]
    unfold N at *
    grind
  obtain ⟨H,hH,he⟩ := family26.large (by decide) (by decide) p q gap n hn
  exact ⟨H,(isK5Free_iff H).mpr hH,he⟩

theorem turan_k5_disproof_all_large_n (n : Nat)
    (hn : 3 ≤ n) :
    ∃ H : Graph n, IsK5Free H ∧ 4*N^3 * edgeCount H > (3*N^3+9320) * choose3 n := by
  obtain ⟨H,hH,he⟩ := turan_k5_all_n n hn
  exact ⟨H,hH,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) he⟩

theorem turan_k5_ex (p q : Nat) (h : p * (4*N^3) < q * (3*N^3+9321)) :
    ∃ n₀, ∀ n ≥ n₀, q * ex n 5 > p * choose3 n := by
  refine ⟨threshold N 102126306867 p q, fun n hn => ?_⟩
  obtain ⟨H,hH,he⟩ := turan_k5_rational p q h n hn
  exact Nat.lt_of_lt_of_le he (Nat.mul_le_mul_left _ (le_ex ((isK5Free_iff _).mp hH)))

/-- Positive rational tolerance u/v, with subtraction cleared from both sides. -/
theorem turan_k5_epsilon (u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    ∃ n₀, ∀ n ≥ n₀, ∃ H : Graph n, IsK5Free H ∧
      (3*N^3+9321)*v * choose3 n <
        4*N^3*v * edgeCount H + 4*N^3*u * choose3 n := by
  let p := (3*N^3+9321)*v - 4*N^3*u
  let q := 4*N^3*v
  have h : p * (4*N^3) < q * (3*N^3+9321) := by
    unfold p q N
    omega
  refine ⟨threshold N 102126306867 p q, fun n hn => ?_⟩
  obtain ⟨H,hH,he⟩ := turan_k5_rational p q h n hn
  refine ⟨H,hH,?_⟩
  unfold p q at he
  rw [Nat.sub_mul] at he
  omega

theorem repeated_family (r : Nat) (hr : 0 < r) :
    ∃ B, Family (4*r) (r*N) (r*P) B := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simpa using (show ∃ B, Family 4 N P B from ⟨_,family26⟩)
    | succ t =>
      obtain ⟨B,hB⟩ := ih (Nat.zero_lt_succ t)
      rw [Nat.mul_succ, Nat.succ_mul (t+1) N, Nat.succ_mul (t+1) P]
      exact ⟨_,hB.join family26⟩

/-- For k = 4r+1 the limiting missing proportion is P/(r² N³). -/
theorem turan_kk_asymptotic_disproof (r : Nat) (hr : 1 ≤ r) (p q : Nat)
    (h : p*(r^2*N^3) + q*P < q*(r^2*N^3)) :
    ∃ n₀, ∀ n ≥ n₀, ∃ H : Graph n, IsKkFree (4*r+1) H ∧
      q * edgeCount H > p * choose3 n := by
  obtain ⟨B,hB⟩ := repeated_family r hr
  have gap : p*(r*N)^3 + q*(r*P) < q*(r*N)^3 := by
    have hx := Nat.mul_lt_mul_of_pos_left h hr
    rw [show p*(r*N)^3 + q*(r*P) = r*(p*(r^2*N^3) + q*P) by grind,
      show q*(r*N)^3 = r*(q*(r^2*N^3)) by grind]
    exact hx
  exact ⟨_, hB.large (by omega) (Nat.mul_pos hr (by decide)) p q gap⟩

theorem normalized_constant :
    16*P + 37284 = 4*N^3 ∧ 37284 * 10^15 > 2098 * N^3 := by
  rw [missing_mass]
  decide

end TuranK5
