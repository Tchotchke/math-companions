import TheoremD

/-! The two smaller examples in the second paragraph of Theorem D.
The finite selections are from the companion's Trees proof. We use the
general maximum and valuation results for both degrees here. -/
namespace Jewel
open Finset Polynomial
variable {p d : ℕ} [Fact p.Prime]

private theorem keep {B : Finset (Vec p d)} {c l : ℕ} {x : Vec p d}
    (h : viable B c x) (bc : l ≤ B.card) : l / (2*p) ≤ (nb B x c).card :=
  Nat.div_le_of_le_mul (bc.trans h)

private theorem pick {l m : ℕ} (hd : 0 < d)
    (large : 4*(4*p^2*p^d) < l*m)
    {A B C D E : Finset (Vec p d)}
    (a : l ≤ A.card) (b : m ≤ B.card) (c : m ≤ C.card) (d' : m ≤ D.card)
    (e : m ≤ E.card) (i j k u : ℕ) :
    ∃ x ∈ A, viable B i x ∧ viable C j x ∧ viable D k x ∧ viable E u x := by
  classical
  let bad (F : Finset (Vec p d)) (v : ℕ) := univ.filter fun x => 2*p*(nb F x v).card < F.card
  have low (F : Finset (Vec p d)) (v : ℕ) (f : m ≤ F.card) : (bad F v).card*m ≤ 4*p^2*p^d :=
    (Nat.mul_le_mul_left _ f).trans (mixing hd F v)
  by_contra! neg
  have sub : A ⊆ bad B i ∪ bad C j ∪ bad D k ∪ bad E u := by
    intro x hx
    have hn := neg x hx
    simp only [mem_union,bad,mem_filter,mem_univ,true_and]
    unfold viable at hn
    omega
  have h1 := card_union_le (bad B i) (bad C j)
  have h2 := card_union_le (bad B i ∪ bad C j) (bad D k)
  have h3 := card_union_le (bad B i ∪ bad C j ∪ bad D k) (bad E u)
  have h4 := a.trans (card_le_card sub)
  have le : l ≤ (bad B i).card + (bad C j).card + (bad D k).card + (bad E u).card := by omega
  have eq := Nat.mul_le_mul_right m le
  simp only [add_mul] at eq
  have l1 := low _ i b
  have l2 := low _ j c
  have l3 := low _ k d'
  have l4 := low _ u e
  omega

private def Test (h : ℕ) (r : Vec p d → ℤ) (q : Vec p d → Vec p d → ℕ) :=
  ∀ x y z, rising index h x y z → r x < r y → r y < r z → S h (q x y) (q x z) (q y z)

private theorem orient {h k t : ℕ} (ht : 0 < t) (sz : k*k*(5*t) < p^d)
    (g : Good (F h p d) (S h)) :
    ∃ r q B, Test h r q ∧ Blocks (index (p:=p) (d:=d)) r k t B := by
  obtain ⟨r,q,ri,sym,ok⟩ := g
  rcases chunks index r injIndex ri ht (k:=k) (by rw [cardVec]; exact sz) with ⟨B,H⟩|⟨B,H⟩
  · exact ⟨r,q,B,fun x y z a => ok x y z (Or.inl a),H⟩
  refine ⟨fun x => -r x,q,B,?_,H⟩
  intro x y z a b c
  dsimp only at b c
  have f := ok z y x (.inr (.inr (.inr (.inr (.inr a))))) (by omega) (by omega)
  rw [sym z y, sym z x, sym y x] at f
  exact ⟨f.2.2.1,f.2.1,f.1,by rw [min_comm]; exact f.2.2.2⟩

private theorem pickOne {l m : ℕ} (hd : 0 < d)
    (large : 4*p^2*p^d < l*m)
    {A B : Finset (Vec p d)}
    (a : l ≤ A.card) (b : m ≤ B.card) (i : ℕ) :
    ∃ x ∈ A, viable B i x := by
  classical
  by_contra! neg
  have sub : A ⊆ univ.filter (fun x => 2*p*(nb B x i).card < B.card) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (neg x hx)⟩
  exact not_lt.mpr ((Nat.mul_le_mul (a.trans (card_le_card sub)) b).trans
    (mixing hd B i)) large
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F1 := F 1 7 12

theorem no1 : ¬ Good F1 (S 1) := by
  intro g
  obtain ⟨r,q,B,test,bc,ord⟩ := orient (k:=5) (t:=110730297) (by decide) (by decide) g
  have n0 := bc 0 (by decide)
  have n1 := bc 1 (by decide)
  have n2 := bc 2 (by decide)
  have n3 := bc 3 (by decide)
  have n4 := bc 4 (by decide)
  obtain ⟨x2,a2,v20,v24,v21,v23⟩ := pick (p:=7) (d:=12) (l:=110730297) (m:=110730297)
    (by decide) (by decide) n2 n0 n4 n1 n3 1 2 4 5
  have n0 := keep v20 n0
  have n4 := keep v24 n4
  have n1 := keep v21 n1
  have n3 := keep v23 n3
  obtain ⟨x0,a0,v04,v01,_,_⟩ := pick (p:=7) (d:=12) (l:=7909306) (m:=7909306)
    (by decide) (by decide) n0 n4 n1 n1 n1 0 3 3 3
  have n4 := keep v04 n4
  have n1 := keep v01 n1
  obtain ⟨a0,p02⟩ := unpack a0
  rw [dot_symm] at p02
  have d02 := dyed p02 (by decide)
  obtain ⟨x4,a4,v43⟩ := pickOne (p:=7) (d:=12) (l:=564950) (m:=7909306)
    (by decide) (by decide) n4 n3 6
  have n3 := keep v43 n3
  obtain ⟨a4,p04⟩ := unpack a4
  have d04 := dyed p04 (by decide)
  obtain ⟨a4,p24⟩ := unpack a4
  have d24 := dyed p24 (by decide)
  obtain ⟨x1,a1⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 564950) n1)
  obtain ⟨a1,p01⟩ := unpack a1
  have d01 := dyed p01 (by decide)
  obtain ⟨a1,p12⟩ := unpack a1
  rw [dot_symm] at p12
  have d12 := dyed p12 (by decide)
  obtain ⟨x3,a3⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 564950) n3)
  obtain ⟨a3,p34⟩ := unpack a3
  rw [dot_symm] at p34
  have d34 := dyed p34 (by decide)
  obtain ⟨a3,p23⟩ := unpack a3
  have d23 := dyed p23 (by decide)
  have o02 := ord 0 2 (by decide) (by decide) x0 a0 x2 a2
  have o01 := ord 0 1 (by decide) (by decide) x0 a0 x1 a1
  have o12 := ord 1 2 (by decide) (by decide) x1 a1 x2 a2
  have o24 := ord 2 4 (by decide) (by decide) x2 a2 x4 a4
  have o23 := ord 2 3 (by decide) (by decide) x2 a2 x3 a3
  have o34 := ord 3 4 (by decide) (by decide) x3 a3 x4 a4
  have e2 := test x0 x1 x2 ⟨o01.1,o12.1, by rw [d01,d02,d12]; unfold Tree; decide⟩ o01.2 o12.2
  have e3 := test x2 x3 x4 ⟨o23.1,o34.1, by rw [d23,d24,d34]; unfold Tree; decide⟩ o23.2 o34.2
  have e1 := test x0 x2 x4 ⟨o02.1,o24.1, by rw [d02,d04,d24]; unfold Tree; decide⟩ o02.2 o24.2
  clear * - e2 e3 e1
  unfold S at *
  omega

abbrev F2 := F 2 17 11

theorem no2 : ¬ Good F2 (S 2) := by
  intro g
  obtain ⟨r,q,B,test,bc,ord⟩ := orient (k:=9) (t:=84621966191) (by decide) (by decide) g
  have n0 := bc 0 (by decide)
  have n1 := bc 1 (by decide)
  have n2 := bc 2 (by decide)
  have n3 := bc 3 (by decide)
  have n4 := bc 4 (by decide)
  have n5 := bc 5 (by decide)
  have n6 := bc 6 (by decide)
  have n7 := bc 7 (by decide)
  have n8 := bc 8 (by decide)
  obtain ⟨x0,a0,v08,v04,v02,v01⟩ := pick (p:=17) (d:=11) (l:=84621966191) (m:=84621966191)
    (by decide) (by decide) n0 n8 n4 n2 n1 0 1 3 7
  have n8 := keep v08 n8
  have n4 := keep v04 n4
  have n2 := keep v02 n2
  have n1 := keep v01 n1
  obtain ⟨x8,a8,v84,v86,v87,_⟩ := pick (p:=17) (d:=11) (l:=2488881358) (m:=2488881358)
    (by decide) (by decide) n8 n4 (le_trans (by decide : 2488881358 ≤ 84621966191) n6) (le_trans (by decide : 2488881358 ≤ 84621966191) n7) (le_trans (by decide : 2488881358 ≤ 84621966191) n7) 2 6 14 14
  have n4 := keep v84 n4
  have n6 := keep v86 n6
  have n7 := keep v87 n7
  obtain ⟨a8,p08⟩ := unpack a8
  have d08 := dyed p08 (by decide)
  obtain ⟨x4,a4,v42,v46,v43,v45⟩ := pick (p:=17) (d:=11) (l:=73202392) (m:=2488881358)
    (by decide) (by decide) n4 n2 n6 (le_trans (by decide : 2488881358 ≤ 84621966191) n3) (le_trans (by decide : 2488881358 ≤ 84621966191) n5) 4 5 10 11
  have n2 := keep v42 n2
  have n6 := keep v46 n6
  have n3 := keep v43 n3
  have n5 := keep v45 n5
  obtain ⟨a4,p48⟩ := unpack a4
  rw [dot_symm] at p48
  have d48 := dyed p48 (by decide)
  obtain ⟨a4,p04⟩ := unpack a4
  have d04 := dyed p04 (by decide)
  obtain ⟨x2,a2,v21,v23,_,_⟩ := pick (p:=17) (d:=11) (l:=73202392) (m:=2488881358)
    (by decide) (by decide) n2 n1 n3 n3 n3 8 9 9 9
  have n1 := keep v21 n1
  have n3 := keep v23 n3
  obtain ⟨a2,p24⟩ := unpack a2
  rw [dot_symm] at p24
  have d24 := dyed p24 (by decide)
  obtain ⟨a2,p02⟩ := unpack a2
  have d02 := dyed p02 (by decide)
  obtain ⟨x6,a6,v65,v67,_,_⟩ := pick (p:=17) (d:=11) (l:=73202392) (m:=2488881358)
    (by decide) (by decide) n6 n5 n7 n7 n7 12 13 13 13
  have n5 := keep v65 n5
  have n7 := keep v67 n7
  obtain ⟨a6,p46⟩ := unpack a6
  have d46 := dyed p46 (by decide)
  obtain ⟨a6,p68⟩ := unpack a6
  rw [dot_symm] at p68
  have d68 := dyed p68 (by decide)
  obtain ⟨x1,a1⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 73202392) n1)
  obtain ⟨a1,p12⟩ := unpack a1
  rw [dot_symm] at p12
  have d12 := dyed p12 (by decide)
  obtain ⟨a1,p01⟩ := unpack a1
  have d01 := dyed p01 (by decide)
  obtain ⟨x3,a3⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 73202392) n3)
  obtain ⟨a3,p23⟩ := unpack a3
  have d23 := dyed p23 (by decide)
  obtain ⟨a3,p34⟩ := unpack a3
  rw [dot_symm] at p34
  have d34 := dyed p34 (by decide)
  obtain ⟨x5,a5⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 73202392) n5)
  obtain ⟨a5,p56⟩ := unpack a5
  rw [dot_symm] at p56
  have d56 := dyed p56 (by decide)
  obtain ⟨a5,p45⟩ := unpack a5
  have d45 := dyed p45 (by decide)
  obtain ⟨x7,a7⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 73202392) n7)
  obtain ⟨a7,p67⟩ := unpack a7
  have d67 := dyed p67 (by decide)
  obtain ⟨a7,p78⟩ := unpack a7
  rw [dot_symm] at p78
  have d78 := dyed p78 (by decide)
  have o04 := ord 0 4 (by decide) (by decide) x0 a0 x4 a4
  have o02 := ord 0 2 (by decide) (by decide) x0 a0 x2 a2
  have o01 := ord 0 1 (by decide) (by decide) x0 a0 x1 a1
  have o12 := ord 1 2 (by decide) (by decide) x1 a1 x2 a2
  have o24 := ord 2 4 (by decide) (by decide) x2 a2 x4 a4
  have o23 := ord 2 3 (by decide) (by decide) x2 a2 x3 a3
  have o34 := ord 3 4 (by decide) (by decide) x3 a3 x4 a4
  have o48 := ord 4 8 (by decide) (by decide) x4 a4 x8 a8
  have o46 := ord 4 6 (by decide) (by decide) x4 a4 x6 a6
  have o45 := ord 4 5 (by decide) (by decide) x4 a4 x5 a5
  have o56 := ord 5 6 (by decide) (by decide) x5 a5 x6 a6
  have o68 := ord 6 8 (by decide) (by decide) x6 a6 x8 a8
  have o67 := ord 6 7 (by decide) (by decide) x6 a6 x7 a7
  have o78 := ord 7 8 (by decide) (by decide) x7 a7 x8 a8
  have e4 := test x0 x1 x2 ⟨o01.1,o12.1, by rw [d01,d02,d12]; unfold Tree; decide⟩ o01.2 o12.2
  have e5 := test x2 x3 x4 ⟨o23.1,o34.1, by rw [d23,d24,d34]; unfold Tree; decide⟩ o23.2 o34.2
  have e2 := test x0 x2 x4 ⟨o02.1,o24.1, by rw [d02,d04,d24]; unfold Tree; decide⟩ o02.2 o24.2
  have e6 := test x4 x5 x6 ⟨o45.1,o56.1, by rw [d45,d46,d56]; unfold Tree; decide⟩ o45.2 o56.2
  have e7 := test x6 x7 x8 ⟨o67.1,o78.1, by rw [d67,d68,d78]; unfold Tree; decide⟩ o67.2 o78.2
  have e3 := test x4 x6 x8 ⟨o46.1,o68.1, by rw [d46,d48,d68]; unfold Tree; decide⟩ o46.2 o68.2
  have e1 := test x0 x4 x8 ⟨o04.1,o48.1, by rw [d04,d08,d48]; unfold Tree; decide⟩ o04.2 o48.2
  clear * - e4 e5 e2 e6 e7 e3 e1
  unfold S at *
  omega

theorem quartic : Polynomial.aeval (2 / Real.sqrt (27*(1-2*Real.sqrt 3/9)))
    (621*Polynomial.X^4-216*Polynomial.X^2+16 : Polynomial ℚ) = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hd : 0 < 27*(1-2*Real.sqrt 3/9) := by nlinarith
  have hr := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.mpr hd
  simp only [map_ofNat, map_add, map_sub, map_mul, map_pow, aeval_X]
  set r := Real.sqrt (27*(1-2*Real.sqrt 3/9))
  field_simp
  rw [show r^4 = (r^2)^2 by ring, hr]
  nlinarith


theorem first_radical : a 1 = 2 * √3 / 9 := by
  have sq : (a 1)^2 = (2 * √3 / 9)^2 := by
    rw [a_sq 0, a, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [(a_bounds 1).1,Real.sqrt_nonneg 3]

theorem small_one (bridge : PaletteTheorem F1) :
    piUniform F1 = 2 * √3 / 9 ∧ (minpoly ℚ (piUniform F1)).natDegree = 2 := by
  have eq := Eq.trans bridge (tree_palette (upper injIndex 1) no1)
  rw [eq,a_degree,first_radical]
  exact ⟨rfl,rfl⟩

theorem small_two (bridge : PaletteTheorem F2) :
    piUniform F2 = 2 / √(27*(1-2*√3/9)) ∧
    (minpoly ℚ (piUniform F2)).natDegree = 4 ∧
    aeval (piUniform F2) (621*X^4-216*X^2+16 : Polynomial ℚ) = 0 := by
  have eq := Eq.trans bridge (tree_palette (upper injIndex 2) no2)
  rw [eq,a_degree,show a 2 = 2 / √(27*(1-2*√3/9)) by rw [a,first_radical]]
  exact ⟨rfl,rfl,quartic⟩

end Jewel
