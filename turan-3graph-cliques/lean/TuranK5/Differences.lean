import TuranK5.Blocks
import TuranK5.Map

namespace TuranK5

def skipPair (m i : Nat) := if i < 12 + 2*m then i else i + 2

private def tailBlocks (m n : Nat) := List.range' (12 + 2*m) (2*n)

private theorem tail_step (m n : Nat) :
    tailBlocks m (n+1) = (12 + 2*m) :: (13 + 2*m) :: tailBlocks (m+1) n := by
  unfold tailBlocks
  rw [Nat.mul_succ, List.range'_succ, List.range'_succ]
  congr 2 <;> omega

private theorem tail_map (m n : Nat) :
    (tailBlocks m n).map (skipPair m) = tailBlocks (m+1) n := by
  unfold tailBlocks
  rw [show 12 + 2*(m+1) = 2 + (12 + 2*m) by omega, ← List.map_add_range' (a := 2)]
  apply List.map_congr_left
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hi
  unfold skipPair
  split <;> omega

-- Record each forward difference as a natural-valued sequence.
private def Poly : Nat → (Nat → Nat) → Prop
  | 0, a => ∀ n, a (n+1) = a n
  | d+1, a => ∃ b, Poly d b ∧ ∀ n, a (n+1) = a n + b n

private theorem Poly.add {d : Nat} {a b : Nat → Nat} (ha : Poly d a) (hb : Poly d b) :
    Poly d (fun n => a n + b n) := by
  induction d generalizing a b with
  | zero =>
    intro n
    dsimp only
    rw [ha n, hb n]
  | succ d ih =>
    obtain ⟨x, hx, ax⟩ := ha
    obtain ⟨y, hy, by'⟩ := hb
    refine ⟨_, ih hx hy, fun n => ?_⟩
    dsimp only
    rw [ax, by']
    omega

private theorem Poly.raise {d : Nat} {a : Nat → Nat} (ha : Poly d a) :
    Poly (d+1) a := by
  induction d generalizing a with
  | zero => exact ⟨fun _ => 0, fun _ => rfl, fun n => ha n⟩
  | succ d ih =>
    obtain ⟨b, hb, ab⟩ := ha
    exact ⟨b, ih hb, ab⟩

private theorem Poly.fourth {a : Nat → Nat} (ha : Poly 3 a) (m : Nat) :
    a (m+4) + 6*a (m+2) + a m = 4*a (m+3) + 4*a (m+1) := by
  obtain ⟨b, ⟨c, ⟨d, hd, hc⟩, hb⟩, h⟩ := ha
  rw [h (m+3), h (m+2), h (m+1), h m, hb (m+2), hb (m+1), hb m,
      hc (m+1), hc m, hd m]
  omega

-- The prefix stays fixed while the number of consecutive blocks varies.
private def Bounded (d : Nat) (F : List Nat → Nat) : Prop :=
  ∀ (m : Nat) (xs : List Nat), (∀ i ∈ xs, i < 12 + 2*m) →
    (∀ r, m ≤ r → ∀ ys, F (ys.map (skipPair r)) = F ys) →
    Poly d (fun n => F (xs ++ tailBlocks m n))

private theorem bounded_step {d : Nat} {F : List Nat → Nat} (G : Nat → List Nat → Nat)
    (step : ∀ i xs, F (i :: xs) = G i xs + F xs)
    (lower : ∀ i, Bounded d (G i)) : Bounded (d+1) F := by
  intro m xs hx hF
  -- Fixing a first vertex preserves invariance for all skips above it.
  have fixed (p : Nat) (hp : m ≤ p) (i : Nat) (hi : i < 12 + 2*p)
      (ys : List Nat) (hy : ∀ j ∈ ys, j < 12 + 2*p) :
      Poly d (fun n => G i (ys ++ tailBlocks p n)) := by
    apply lower i p ys hy
    intro r hr zs
    have h := hF r (Nat.le_trans hp hr) (i :: zs)
    rw [List.map_cons, show skipPair r i = i from ite_eq_left (by omega),
        step, step, hF r (Nat.le_trans hp hr) zs] at h
    exact Nat.add_right_cancel h
  induction xs with
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at hx
    simp only [List.cons_append, step]
    exact (fixed m (Nat.le_refl m) i hx.1 xs hx.2).raise.add (ih hx.2)
  | nil =>
    -- Removing the first pair leaves a shifted copy of the shorter tail.
    have first := fixed (m+1) (by omega) (12 + 2*m) (by omega) [13 + 2*m]
      (by simp only [List.mem_singleton]; intros; omega)
    have second := fixed (m+1) (by omega) (13 + 2*m) (by omega) [] (by simp)
    refine ⟨_, first.add second, fun n => ?_⟩
    dsimp only [List.nil_append, List.cons_append]
    rw [tail_step, step, step, ← tail_map, hF m (Nat.le_refl m)]
    omega

private theorem singles_bounded (g : Nat → Nat) : Bounded 1 (singles g) :=
  bounded_step (fun i _ => g i) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)

private theorem pairs_bounded (g : Nat → Nat → Nat) : Bounded 2 (pairs g) :=
  bounded_step (fun i => singles (g i)) (fun _ _ => rfl) (fun i => singles_bounded (g i))

private theorem triples_bounded (g : Rule) : Bounded 3 (triples g) :=
  bounded_step (fun i => pairs (g i)) (fun _ _ => rfl) (fun i => pairs_bounded (g i))

private theorem Bounded.ranges {d : Nat} {F : List Nat → Nat} (h : Bounded d F)
    (hF : ∀ r xs, F (xs.map (skipPair r)) = F xs) :
    Poly d (fun n => F (List.range (12 + 2*n))) := by
  simpa only [List.range_add, tailBlocks, Nat.mul_zero, Nat.add_zero,
    List.range'_eq_map_range] using
    h 0 (List.range 12) (by simp) (fun r _ => hF r)

theorem cubic_recurrence (w : Nat → Nat) (f : Rule)
    (hw : ∀ m i, w (skipPair m i) = w i)
    (hf : ∀ m i j k, f (skipPair m i) (skipPair m j) (skipPair m k) = f i j k)
    (m : Nat) :
    let C := fun t => cubic w f (List.range (12 + 2*t))
    C (m+4) + 6*C (m+2) + C m = 4*C (m+3) + 4*C (m+1) := by
  let T := fun i j k => w i * w j * w k * f i j k
  let P := fun i j => w i * w i * w j * f i i j + w i * w j * w j * f i j j
  have ht := (triples_bounded T).ranges (by
    intro r xs
    simp only [T, triples_map, hw, hf])
  have hp := (pairs_bounded P).ranges (by
    intro r xs
    simp only [P, pairs_map, hw, hf])
  have t := ht.fourth m
  have p := hp.raise.fourth m
  dsimp only [cubic, T, P] at t p ⊢
  omega

end TuranK5
