import TuranK5.Data

namespace TuranK5

abbrev labels := List.range 26

/-- Completions of i ≤ j. Only positions k ≥ j are queried. -/
def mask (i j : Nat) : Nat :=
  let d := if i == j then (arrows >>> (26*i)) ||| (1 <<< i)
    else (omissions[i]?.getD 0 >>> (26*j)) ||| (((arrows >>> (26*j+i)) &&& 1) <<< j)
  67108863 ^^^ (d &&& 67108863)

def present (i j k : Nat) : Bool := (mask i j).testBit k

def rule26 (i j k : Nat) : Nat := (present i j k).toNat

def scan (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && scan p n

def check4 (a b c d : Nat) : Bool :=
  !(present a b c && present a b d && present a c d && present b c d) ||
    ((mask a b &&& mask a c &&& mask b c &&& mask a d &&& mask b d &&& mask c d
      &&& (67108863 <<< d)) == 0)

def checkPattern := scan (fun d => scan (fun c =>
  scan (fun b => scan (fun a => check4 a b c d) (b+1)) (c+1)) (d+1)) 26

set_option maxHeartbeats 0 in
theorem verified : checkPattern = true := by decide +kernel

theorem cubic26 : cubic weight rule26 labels = 13323806380311147 := by decide +kernel

theorem quadratic26 : quadratic weight rule26 labels = 102126306867 := by decide +kernel


theorem scan_sound {p : Nat → Bool} {n : Nat} (h : scan p n = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    obtain rfl | lt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · exact h.1
    · exact ih h.2 lt

theorem pattern26_k5_free {a b c d e : Nat}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) (he : e < 26) :
    ¬ AllTen present a b c d e := by
  intro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  have check : check4 a b c d = true :=
    scan_sound (scan_sound (scan_sound (scan_sound verified (i := d) (by omega))
      (i := c) (by omega)) (i := b) (by omega)) (by omega)
  simp [check4, h1,h2,h4,h7] at check
  have z := congrArg (fun t : Nat => t.testBit e) check
  have bit : (67108863 <<< d : Nat).testBit e = true := by
    rw [Nat.testBit_shiftLeft, show 67108863 = 2^26 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [de, show e-d < 26 by omega]
  unfold present at h3 h5 h6 h8 h9 h10
  simp [Nat.testBit_and, bit, h3,h5,h6,h8,h9,h10] at z

def N : Nat := 260929

theorem weight_sum : singles weight labels = N := by decide +kernel

theorem weight_pos (i : Fin 26) : 0 < weight i.val := by
  have h : scan (fun j => decide (0 < weight j)) 26 = true := by decide +kernel
  exact of_decide_eq_true (scan_sound h i.isLt)

def omittedArrow (i j : Nat) := arrows.testBit (26*i+j)

def omittedTriple (i j k : Nat) := (omissions[i]?.getD 0).testBit (26*j+k)

/-- Read the two omission tables directly on sorted inputs. -/
def absent (i j k : Nat) :=
  if i == k then true else if i == j then omittedArrow i k
  else if j == k then omittedArrow j i else omittedTriple i j k

theorem pattern26_spec {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < 26) :
    present i j k = !absent i j k := by
  have ok : scan (fun z => scan (fun y => scan (fun x =>
      present x y z == !absent x y z) (y+1)) (z+1)) 26 = true := by decide +kernel
  exact beq_iff_eq.mp (scan_sound (scan_sound (scan_sound ok hk)
    (i := j) (by omega)) (i := i) (by omega))

theorem omission_counts :
    pairs (fun i j => (omittedArrow i j).toNat + (omittedArrow j i).toNat) labels = 269 ∧
    triples (fun i j k => (omittedTriple i j k).toNat) labels = 840 := by decide +kernel

theorem no_diagonal (i : Nat) (hi : i ∈ labels) : present i i i = false := by
  rw [pattern26_spec (Nat.le_refl i) (Nat.le_refl i) (List.mem_range.mp hi)]
  simp [absent]

def orderedMass (f : Rule) : Nat :=
  cubic weight f labels + singles (fun i => weight i ^ 3 * f i i i) labels

def P := orderedMass (fun i j k => (!present i j k).toNat)

theorem missing_mass : P = 4441268793433942 := by decide +kernel

theorem total_mass : P + orderedMass rule26 = N^3 := by decide +kernel

theorem surplus : N^3 - 4 * P = 9321 := by rw [missing_mass]; decide

theorem delta_bound : 9321 * 10^17 > 13117 * (4 * N^3) := by decide

end TuranK5
