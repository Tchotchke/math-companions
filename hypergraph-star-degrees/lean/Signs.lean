import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Spine
abbrev Letter := Fin 3
abbrev Seen := Finset Letter

-- In transformed letters the next letter a misses iff a + sign was seen.
def blocked (S : Seen) (b : Bool) (a : Letter) : Prop :=
  a + (if b then 1 else 2) ∈ S

instance (S : Seen) (b : Bool) (a : Letter) : Decidable (blocked S b a) :=
  inferInstanceAs (Decidable (_ ∈ S))

def indicator : {j : ℕ} → Seen → (Fin j → Bool) → (Fin j → Letter) → ℕ
  | 0, _, _, _ => 1
  | _+1, S, s, x => if blocked S (s 0) (x 0) then 0 else
      indicator (insert (x 0) S) (Fin.tail s) (Fin.tail x)

def words {j : ℕ} (S : Seen) (s : Fin j → Bool) :=
  ∑ x : Fin j → Letter, indicator S s x

def step (b : Bool) (f : Seen → ℕ) (S : Seen) :=
  ∑ a : Letter, if blocked S b a then 0 else f (insert a S)

lemma recursion {j : ℕ} (S : Seen) (s : Fin (j+1) → Bool) :
    words S s = step (s 0) (fun T => words T (Fin.tail s)) S := by
  unfold words step
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => Letter)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  by_cases h : blocked S (s 0) a <;> simp [Fin.consEquiv_apply, indicator, h]

private def A (S : Seen) := 3 - S.card
private def B (S : Seen) := if S.card ≤ 1 then 3 - 2*S.card else 0

set_option maxHeartbeats 800000 in
private lemma transitions : ∀ (b : Bool) (S : Seen),
    step b (fun _ => 1) S = A S ∧ step b A S = A S + B S ∧ step b B S = B S := by
  decide +kernel

lemma word_formula (j : ℕ) (S : Seen) (s : Fin (j+1) → Bool) :
    words S s = A S + j*B S := by
  induction j generalizing S with
  | zero =>
    rw [recursion]
    have h : (fun T => words T (Fin.tail s)) = fun _ => 1 := by
      funext T
      simp [words, indicator]
    rw [h, (transitions _ _).1]
    simp
  | succ j ih =>
    rw [recursion]
    have lin (b : Bool) : step b (fun T => A T + j*B T) S = step b A S + j*step b B S := by
      unfold step
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      split <;> simp
    simp_rw [ih]
    rw [lin, (transitions _ _).2.1, (transitions _ _).2.2, Nat.succ_mul]
    omega

theorem triple_signs {j : ℕ} (s : Fin (j+1) → Bool) :
    words ∅ s = 3*(j+1) := by
  rw [word_formula]
  simp [A, B]
  omega

def success {j : ℕ} (S : Seen) (s : Fin j → Bool) (x : Fin j → Letter) :=
  ∀ i, (x i + (if s i then 1 else 2) ∉ S) ∧
    ∀ l : Fin j, l < i → x i + (if s i then 1 else 2) ≠ x l

lemma indicator_spec {j : ℕ} (S : Seen) (s : Fin j → Bool) (x : Fin j → Letter) :
    indicator S s x = @ite ℕ (success S s x) (Classical.propDecidable _) 1 0 := by
  classical
  induction j generalizing S with
  | zero => simp [indicator, success]
  | succ j ih =>
    have splitOK : success S s x ↔
        ¬ blocked S (s 0) (x 0) ∧ success (insert (x 0) S) (Fin.tail s) (Fin.tail x) := by
      simp [success, Fin.forall_fin_succ, blocked, Fin.tail, not_or, and_assoc, and_left_comm,
        and_comm]
      intro _
      rfl
    rw [indicator, ih]
    by_cases hb : blocked S (s 0) (x 0) <;> simp [splitOK, hb]

open scoped Classical in
theorem successful_card {j : ℕ} (s : Fin (j+1) → Bool) :
    (univ.filter fun x : Fin (j+1) → Letter => success ∅ s x).card = 3*(j+1) := by
  rw [← triple_signs s, words]
  simp_rw [indicator_spec]
  simp

theorem sign_choices (k : ℕ) : Fintype.card (Fin (k-3) → Bool) = 2^(k-3) := by
  simp
end Spine
