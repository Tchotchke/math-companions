import TuranK5.Blocks

namespace TuranK5

private theorem singles_prepend (g : Nat → Nat) (i n : Nat) (l : List Nat) :
    singles g (List.replicate n i ++ l) = n * g i + singles g l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, singles, ih]
    grind

private theorem pairs_prepend (g : Nat → Nat → Nat) (i n : Nat) (l : List Nat) :
    2 * pairs g (List.replicate n i ++ l) + n * g i i =
      n^2 * g i i + 2 * n * singles (g i) l + 2 * pairs g l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, pairs, singles_prepend]
    grind

private theorem triples_prepend (f : Rule) (i n : Nat) (l : List Nat) (hi : f i i i = 0) :
    6 * triples f (List.replicate n i ++ l) + 3 * n * singles (f i i) l =
      3 * n^2 * singles (f i i) l + 6 * n * pairs (f i) l + 6 * triples f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, triples]
    have hp := pairs_prepend (f i) i n l
    rw [hi] at hp
    grind

private theorem blocks_cons (w : Nat → Nat) (M i : Nat) (l : List Nat) :
    blocks w M (i :: l) = List.replicate (w i * M) i ++ blocks w M l := by
  simp [blocks]

private theorem singles_blocks (w g : Nat → Nat) (M : Nat) (l : List Nat) :
    singles g (blocks w M l) = M * singles (fun i => w i * g i) l := by
  induction l with
  | nil => simp [blocks, singles]
  | cons i l ih =>
    rw [blocks_cons, singles_prepend, ih, singles]
    grind

private theorem singles_mul (a : Nat) (g : Nat → Nat) (l : List Nat) :
    singles (fun i => a * g i) l = a * singles g l := by
  induction l with
  | nil => simp [singles]
  | cons i l ih => simp only [singles, ih, Nat.mul_add]

private theorem singles_add (g h : Nat → Nat) (l : List Nat) :
    singles (fun i => g i + h i) l = singles g l + singles h l := by
  induction l with
  | nil => simp [singles]
  | cons i l ih =>
    simp only [singles, ih]
    grind

private theorem pairs_mul (a : Nat) (g : Nat → Nat → Nat) (l : List Nat) :
    pairs (fun i j => a * g i j) l = a * pairs g l := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih => simp only [pairs, singles_mul, ih, Nat.mul_add]

private theorem pairs_blocks (w : Nat → Nat) (g : Nat → Nat → Nat) (M : Nat) (l : List Nat) :
    2 * pairs g (blocks w M l) + M * singles (fun i => w i * g i i) l =
      M^2 * (2 * pairs (fun i j => w i * w j * g i j) l +
        singles (fun i => w i * w i * g i i) l) := by
  induction l with
  | nil => simp [blocks, singles, pairs]
  | cons i l ih =>
    simp only [blocks_cons, singles, pairs]
    have hp := pairs_prepend g i (w i * M) (blocks w M l)
    rw [singles_blocks] at hp
    simp only [Nat.mul_assoc, singles_mul] at ih ⊢
    grind

theorem blocks_count (w : Nat → Nat) (f : Rule) (M : Nat) (l : List Nat)
    (hd : ∀ i ∈ l, f i i i = 0) :
    6 * triples f (blocks w M l) + quadratic w f l * M^2 = cubic w f l * M^3 := by
  induction l with
  | nil => simp [blocks, triples, quadratic, cubic, pairs]
  | cons i l ih =>
    have hi := hd i List.mem_cons_self
    specialize ih (fun j hj => hd j (List.mem_cons_of_mem i hj))
    have ht := triples_prepend f i (w i * M) (blocks w M l) hi
    rw [singles_blocks] at ht
    have hp := pairs_blocks w (f i) M l
    simp only [blocks_cons, quadratic, cubic, pairs, triples, Nat.mul_assoc, Nat.mul_add,
      singles_add, singles_mul, pairs_mul] at ih hp ⊢
    -- Match the coefficient of tail pairs with one position in the first block.
    replace hp := congrArg (fun t => 3 * (w i * M) * t) hp
    grind

end TuranK5
