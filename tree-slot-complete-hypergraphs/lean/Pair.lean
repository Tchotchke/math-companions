import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- A local theorem about one two-colored component. The six arguments of
   a quartet are in lexicographic edge order. A triangle hits its target
   exactly when its three edge bits agree. -/
namespace PairRule
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def tri (x a b c : Bool) : Bool := a == x && b == x && c == x

def hasTri4 (x a b c d e f : Bool) : Bool :=
  tri x a b d || tri x a c e || tri x b c f || tri x d e f

def live4 (a b c d e f : Bool) : Bool :=
  (hasTri4 true a b c d e f || hasTri4 false a b c d e f) &&
  !(a == b && a == c && a == d && a == e && a == f)

-- Order ab ac ad ae bc bd be cd ce de
def live5 (a b c d e f g h i j : Bool) : Bool :=
  live4 a b c e f h && live4 a b d e g i && live4 a c d f g j &&
  live4 b c d h i j && live4 e f g h i j

def hasTri5 (x a b c d e f g h i j : Bool) : Bool :=
  hasTri4 x a b c e f h || tri x a d g || tri x b d i ||
  tri x c d j || tri x e g i || tri x f g j || tri x h i j

theorem both : ∀ a b c d e f g h i j : Bool,
    live5 a b c d e f g h i j = true →
    hasTri5 true a b c d e f g h i j = true ∧
    hasTri5 false a b c d e f g h i j = true := by decide +kernel

-- First ten bits as above, last five af bf cf df ef.
def live6 (a b c d e f g h i j k l m n o : Bool) : Bool :=
  live5 a b c d e f g h i j &&
  live4 a b k e l m && live4 a c k f l n && live4 a d k g l o &&
  live4 b c k h m n && live4 b d k i m o && live4 c d k j n o &&
  live4 e f l h m n && live4 e g l i m o && live4 f g l j n o && live4 h i m j n o

theorem six : ∀ a b c d e f g h i j k l m n o : Bool,
    live6 a b c d e f g h i j k l m n o = false := by decide +kernel

/-- Join two disjoint children with a new color for pairs crossing the split.
    Pair colors and empty targets used in the two children must be disjoint. -/
def occ (n : ℕ) := min 1 n

theorem join (a b ca cb da db : ℕ)
    (ha : a ≤ occ a + ca + da) (hb : b ≤ occ b + cb + db) :
    a + b ≤ occ (a+b) + (ca+cb+min (occ a) (occ b)) + (da+db) := by
  unfold occ at *
  omega

/-- In the eight-vertex construction, an empty target can be charged
    only by a component using its assigned pair color. The three color
    budgets are combined in colors, the four group budgets in empty. -/
theorem eight (a b c d ca cb cc cd da db dc dd : ℕ)
    (ha : a ≤ occ a + ca + da) (hb : b ≤ occ b + cb + db)
    (hc : c ≤ occ c + cc + dc) (hd : d ≤ occ d + cd + dd)
    (colors : ca + cb + cc + cd ≤ 3)
    (empty : da + db + dc + dd + occ a + occ b + occ c + occ d ≤ 4) :
    a+b+c+d ≤ 7 := by omega

theorem score7 :
    let u : ℚ := 3/32 + 3/16 + 7/64 + 1/20 + 67/6720
    u = 757/1680 ∧ (24+36+4*u+16*(6/5)+24*4)/2048 = 74341/860160 ∧
    (74341:ℚ)/860160 < 74359/860160 := by norm_num

#print axioms both
#print axioms six
#print axioms join
#print axioms eight
#print axioms score7
end PairRule
