import TuranK5.Seed
import TuranK5.Differences
import TuranK5.Pattern26

namespace TuranK5.Six

def tag (i : Nat) := if i < 12 then i else 12 + i%2

def wt (i : Nat) := weights[tag i]?.getD 0

def entry (a b c u v : Nat) : Bool :=
  (rows[a]?.getD 0).testBit (14*(4*b + 2*u + v) + c)

def edge (i j k : Nat) :=
  entry (tag i) (tag j) (tag k) (i/2 == j/2).toNat (j/2 == k/2).toNat

def rule (i j k : Nat) := (edge i j k).toNat

theorem skip_tag (m i : Nat) : tag (skipPair m i) = tag i := by
  unfold tag skipPair
  repeat' first | omega | split

theorem skip_eq (m i j : Nat) :
    (skipPair m i / 2 == skipPair m j / 2) = (i/2 == j/2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, skipPair]
  split <;> split <;> omega

theorem skip_edge (m i j k : Nat) :
    edge (skipPair m i) (skipPair m j) (skipPair m k) = edge i j k := by
  simp only [edge,skip_tag,skip_eq]

theorem diagonal (i : Nat) : edge i i i = false := by
  have h : scan (fun j => !entry j j j 1 1) 14 = true := by decide +kernel
  have hl : tag i < 14 := by unfold tag; split <;> omega
  simpa [edge] using scan_sound h hl

def mass (m : Nat) := cubic wt rule (List.range (12+2*m))

def formula (m : Nat) :=
  4431966431439307803767412348 + 13036749766275729389201532 * m +
  8691117775447895688600 * m * (m-1)

private theorem step (m : Nat) :
    formula (m+4) + 6*formula (m+2) + formula m =
    4*formula (m+3) + 4*formula (m+1) := by
  cases m <;> simp [formula] <;> grind

theorem mass_formula (m : Nat) : mass m = formula m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | m+4 =>
      have recu : mass (m+4) + 6*mass (m+2) + mass m =
          4*mass (m+3) + 4*mass (m+1) :=
        cubic_recurrence wt rule (by intros; simp only [wt,skip_tag])
          (by intros; simp only [rule,skip_edge]) m
      rw [ih (m+2) (by omega), ih m (by omega), ih (m+3) (by omega),
        ih (m+1) (by omega), ← step] at recu
      exact Nat.add_right_cancel (Nat.add_right_cancel recu)

theorem seed_mass : mass 300 = 9122584625779702863795291948 :=
  (mass_formula 300).trans (by decide)

end TuranK5.Six
