import TuranK5.Main
import TuranK5.Six

namespace TuranK5

theorem improved_all (a : Nat) (ha : 4 ≤ a) : Improved a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h4 : a = 4
    · exact h4 ▸ improved_four
    by_cases h5 : a = 5
    · exact h5 ▸ Six.improved_five
    have step := (ih (a-2) (by omega) (by omega)).step
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ a)] at step

private theorem normalized {a L D B : Nat} (h : Family a (a*L) D B)
    (ha : 4 ≤ a) (hl : 0 < L) (p q : Nat) (hp : p ≤ q*a^2)
    (gap : q*D < p*a*L^3) :
    ∃ n₀, ∀ n ≥ n₀, ∃ H : Graph n, IsKkFree (a+1) H ∧
      q*a^2 * (choose3 n - edgeCount H) < p * choose3 n := by
  have gap' : (q*a^2-p)*(a*L)^3 + q*a^2*D < q*a^2*(a*L)^3 := by
    have hmul := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos (by omega : 0 < a) (n := 2))
    have e := congrArg (fun x => x*(a*L)^3) (Nat.sub_add_cancel hp)
    grind
  have hn := h.large (by omega) (Nat.mul_pos (by omega) hl) _ _ gap'
  refine ⟨threshold (a*L) B (q*a^2-p) (q*a^2), fun n h' => ?_⟩
  obtain ⟨H,fr,he⟩ := hn n h'
  refine ⟨H,fr,?_⟩
  rw [Nat.mul_sub]
  rw [Nat.sub_mul] at he
  have le := Nat.mul_le_mul_right (choose3 n) hp
  have le' := Nat.mul_le_mul_left (q*a^2) (edgeCount_le H)
  omega

/-- A strict, fixed rational improvement for each k, independent of n. -/
theorem turan_all_k_disproof (k : Nat) (hk : 5 ≤ k) :
    ∃ p q : Nat, 0 < q ∧ p < 4*q ∧ ∃ n₀, ∀ n ≥ n₀, ∃ H : Graph n,
      IsKkFree k H ∧ q*(k-1)^2 * (choose3 n - edgeCount H) < p * choose3 n := by
  cases k with
  | zero => omega
  | succ a =>
    obtain ⟨L,D,B,hl,f,gap⟩ := improved_all a (by omega)
    let q := a*L^3 + 1
    have hq : 0 < q := Nat.zero_lt_succ _
    have le : 4*q-1 ≤ q*a^2 := by
      have h := Nat.mul_le_mul_left q (Nat.pow_le_pow_left (by omega : 4 ≤ a) 2)
      omega
    refine ⟨4*q-1,q,hq,by omega,normalized f (by omega) hl _ _ le ?_⟩
    have hmul := Nat.mul_le_mul_left q (show D+1 ≤ 4*a*L^3 from gap)
    have e := congrArg (fun x => x*a*L^3)
      (Nat.sub_add_cancel (by omega : 1 ≤ 4*q))
    unfold q at *
    grind

private theorem with_remainder (t r p q : Nat) (ht : 4 ≤ t) (ht' : t ≤ 7)
    (hr : 28*q*N^3 < r) (hp : p ≤ 4*q) (h : q*(16*P) < p*N^3) :
    ∃ n₀, ∀ n ≥ n₀, ∃ H : Graph n, IsKkFree (t+4*r+1) H ∧
      q*(t+4*r)^2 * (choose3 n - edgeCount H) < p * choose3 n := by
  obtain ⟨L,D,B,hl,f,gap⟩ := improved_all t ht
  obtain ⟨F,g⟩ := repeated_family r (by omega)
  have family := (f.scale N).join (g.scale (4*L))
  rw [show t*L*N + r*N*(4*L) = (t+4*r)*(L*N) by grind] at family
  have le : p ≤ q*(t+4*r)^2 := by
    have hle := Nat.mul_le_mul_left q (Nat.pow_le_pow_left (by omega : 4 ≤ t+4*r) 2)
    omega
  apply normalized family (by omega) (Nat.mul_pos hl (by decide)) _ _ le
  have hD : D ≤ 28*L^3 :=
    Nat.le_trans (Nat.le_of_lt gap) (Nat.mul_le_mul_right _ (by omega))
  have h1 := Nat.mul_le_mul_right (q*N^3) hD
  have h2 := Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (n := 3) hl)
  have h3 := Nat.mul_le_mul_right (4*r*L^3) (show q*(16*P)+1 ≤ p*N^3 from h)
  have h4 : r*L^3 ≤ 4*r*L^3 := Nat.mul_le_mul_right _ (by omega)
  have h5 : 0 ≤ p*t*(L*N)^3 := Nat.zero_le _
  grind

/-- Rational upper bound for the iterated upper limit, first n and then k.
This formulation also controls every residue class of k. -/
theorem cstar_upper (p q : Nat) (hq : 0 < q) (h : q*(16*P) < p*N^3) :
    ∃ K, ∀ k ≥ K, ∃ n₀, ∀ n ≥ n₀,
      q*(k-1)^2 * (choose3 n - ex n k) < p * choose3 n := by
  refine ⟨4*(28*q*N^3+1)+5,fun k hk => ?_⟩
  let r := (k-5)/4
  let t := 4+(k-5)%4
  have hr : 28*q*N^3 < r := by unfold r; omega
  have hmin : q*(16*P) < min p (4*q)*N^3 := by
    rcases Nat.le_total p (4*q) with le|le
    · rw [Nat.min_eq_left le]; exact h
    · rw [Nat.min_eq_right le, Nat.mul_comm 4 q, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by rw [missing_mass]; decide) hq
  obtain ⟨n₀,hn⟩ := with_remainder t r _ q (by unfold t; omega) (by unfold t; omega)
    hr (Nat.min_le_right _ _) hmin
  rw [show k = t+4*r+1 by unfold t r; omega]
  refine ⟨n₀, fun n h' => ?_⟩
  obtain ⟨H,hH,he⟩ := hn n h'
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (le_ex hH) _))
    (Nat.lt_of_lt_of_le he (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)))

theorem cstar_strict :
    ∃ K, ∀ k ≥ K, ∃ n₀, ∀ n ≥ n₀,
      10^15*(k-1)^2 * (choose3 n - ex n k) < (4*10^15-2098) * choose3 n :=
  cstar_upper _ _ (by decide) (by rw [missing_mass]; decide)

end TuranK5
