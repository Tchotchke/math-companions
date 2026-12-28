import TuranK5.Defs

namespace TuranK5

def blocks (w : Nat → Nat) (M : Nat) (l : List Nat) :=
  l.flatMap fun i => List.replicate (w i * M) i

abbrev Rule := Nat → Nat → Nat → Nat

def cubic (w : Nat → Nat) (f : Rule) (l : List Nat) : Nat :=
  6 * triples (fun i j k => w i * w j * w k * f i j k) l +
  3 * pairs (fun i j => w i * w i * w j * f i i j + w i * w j * w j * f i j j) l

def quadratic (w : Nat → Nat) (f : Rule) (l : List Nat) : Nat :=
  3 * pairs (fun i j => w i * w j * (f i i j + f i j j)) l

end TuranK5
