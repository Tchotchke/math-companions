import TuranK5.SixRule

namespace TuranK5.Six

def mask6 (i j : Nat) : Nat := (cache[i]?.getD 0 >>> (24*j)) &&& 16777215

def hit (i j k : Nat) := (mask6 i j).testBit k

def cacheOK := scan (fun k => scan (fun j =>
  scan (fun i => hit i j k == edge i j k) (j+1)) (k+1)) 24

theorem cache_verified : cacheOK = true := by decide +kernel

theorem hit_edge {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < 24) :
    hit i j k = edge i j k := by
  exact beq_iff_eq.mp (scan_sound (scan_sound (scan_sound cache_verified hk)
    (i := j) (by omega)) (i := i) (by omega))

def check5 (a b c d e : Nat) : Bool :=
  !(hit a b c && hit a b d && hit a b e && hit a c d && hit a c e && hit a d e &&
    hit b c d && hit b c e && hit b d e && hit c d e) ||
    (mask6 a b &&& mask6 a c &&& mask6 a d &&& mask6 a e &&&
     mask6 b c &&& mask6 b d &&& mask6 b e &&& mask6 c d &&& mask6 c e &&& mask6 d e
      &&& (16777215 <<< e) == 0)

def checkSix := scan (fun e => scan (fun d => scan (fun c =>
  !hit c d e || scan (fun b => !(hit b c d && hit b c e && hit b d e) ||
    scan (fun a => check5 a b c d e) (b+1)) (c+1)) (d+1)) (e+1)) 24

set_option maxHeartbeats 0 in
theorem six_verified : checkSix = true := by decide +kernel

def twenty (a b c d e f : Nat) : Prop :=
  AllTen edge a b c d e ∧
  edge a b f ∧ edge a c f ∧ edge a d f ∧ edge a e f ∧ edge b c f ∧
  edge b d f ∧ edge b e f ∧ edge c d f ∧ edge c e f ∧ edge d e f

theorem basis {a b c d e f : Nat} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (de : d ≤ e) (ef : e ≤ f) (hf : f < 24) : ¬ twenty a b c d e f := by
  intro ⟨⟨abc,abd,abe,acd,ace,ade,bcd,bce,bde,cde⟩,abf,acf,adf,aef,bcf,bdf,bef,cdf,cef,def'⟩
  have tabc : hit a b c = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans abc
  have tabd : hit a b d = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans abd
  have tabe : hit a b e = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans abe
  have tacd : hit a c d = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans acd
  have tace : hit a c e = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans ace
  have tade : hit a d e = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans ade
  have tbcd : hit b c d = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans bcd
  have tbce : hit b c e = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans bce
  have tbde : hit b d e = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans bde
  have tcde : hit c d e = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans cde
  have tabf : hit a b f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans abf
  have tacf : hit a c f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans acf
  have tadf : hit a d f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans adf
  have taef : hit a e f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans aef
  have tbcf : hit b c f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans bcf
  have tbdf : hit b d f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans bdf
  have tbef : hit b e f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans bef
  have tcdf : hit c d f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans cdf
  have tcef : hit c e f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans cef
  have tdef : hit d e f = true :=
    (hit_edge (by omega) (by omega) (by omega)).trans def'
  have pref := scan_sound (scan_sound (scan_sound six_verified (i := e) (by omega))
    (i := d) (by omega)) (i := c) (by omega)
  simp only [tcde, Bool.not_true, Bool.false_or] at pref
  have nextCheck := scan_sound pref (i := b) (by omega)
  simp only [tbcd, tbce, tbde, Bool.true_and, Bool.not_true, Bool.false_or] at nextCheck
  have test := scan_sound nextCheck (i := a) (by omega)
  simp [check5,tabc,tabd,tabe,tacd,tace,tade,tbcd,tbce,tbde,tcde] at test
  have z := congrArg (fun t : Nat => t.testBit f) test
  have bit : (16777215 <<< e : Nat).testBit f = true := by
    rw [Nat.testBit_shiftLeft, show 16777215 = 2^24 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [ef, show f-e < 24 by omega]
  unfold hit at tabf tacf tadf taef tbcf tbdf tbef tcdf tcef tdef
  simp [Nat.testBit_and,bit,tabf,tacf,tadf,taef,tbcf,tbdf,tbef,tcdf,tcef,tdef] at z

end TuranK5.Six
