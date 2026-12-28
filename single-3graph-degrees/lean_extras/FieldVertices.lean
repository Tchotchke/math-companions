import Embed
import Mathlib.NumberTheory.Bertrand

/-! Base-p numbering with coordinate zero least significant, as in equation (10). -/
namespace Jewel

def decode {p : ℕ} (i : Fin (p^8)) : Vec p 8 :=
  fun j => ((i.val / p^j.val : ℕ) : ZMod p)

/-- All six orientations of each increasing triple specified by (10). -/
def F_gen (h p : ℕ) : Rel (Fin (p^8)) :=
  fun i j k => graph index h (decode i) (decode j) (decode k)

variable {p : ℕ} [Fact p.Prime]

private theorem digitsBound (v : Vec p 8) :
    ∀ l ∈ List.ofFn (fun i => (v i).val), l < p := by
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact ZMod.val_lt _

def encode (v : Vec p 8) : Fin (p^8) :=
  ⟨Nat.ofDigits p (List.ofFn fun i => (v i).val),by
    simpa only [List.length_ofFn] using Nat.ofDigits_lt_base_pow_length
      (Fact.out (p:=p.Prime)).one_lt (digitsBound v)⟩

theorem decode_encode (v : Vec p 8) : decode (encode v) = v := by
  funext i
  have hi : i.val < (List.ofFn fun j => (v j).val).length := by simp
  unfold decode encode
  dsimp only
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (Fact.out (p:=p.Prime)).pos _ (digitsBound v),
    List.drop_eq_getElem_cons hi, List.getElem_ofFn, Nat.ofDigits_cons]
  simp

theorem encode_bijective : Function.Bijective (encode (p:=p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨Function.LeftInverse.injective decode_encode, by simp⟩

def coordinates : Fin (p^8) ≃ Vec p 8 :=
  ⟨decode,encode, Function.LeftInverse.rightInverse_of_surjective
    decode_encode encode_bijective.2, decode_encode⟩

theorem index_decode (i : Fin (p^8)) : index (decode i) = (i.val : ℤ) := by
  obtain ⟨v,rfl⟩ := encode_bijective.2 i
  rw [decode_encode]
  rfl

theorem F_gen_good_iff {C : Type} (h : ℕ) (T : Rel C) :
    Good (F_gen h p) T ↔ Good (F h p 8) T := by
  constructor
  · rintro ⟨r,q,hi,hs,ok⟩
    refine ⟨r ∘ encode, fun x y => q (encode x) (encode y), hi.comp encode_bijective.1,
      fun x y => hs _ _, fun x y z e => ok _ _ _ ?_⟩
    simpa only [F_gen, F, decode_encode] using e
  · rintro ⟨r,q,hi,hs,ok⟩
    exact ⟨r ∘ decode, fun x y => q (decode x) (decode y), hi.comp coordinates.injective,
      fun x y => hs _ _, fun _ _ _ e => ok _ _ _ e⟩

theorem F_gen_tree (h : ℕ) : Good (F_gen h p) (Tree h) :=
  (F_gen_good_iff h _).mpr (upper injIndex h)

def Simple {V : Type} (G : Rel V) : Prop :=
  ∀ x y z, G x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G y x z ∧ G x z y

omit [Fact p.Prime] in
theorem F_gen_simple (h p : ℕ) : Simple (F_gen h p) := by
  intro x y z e
  unfold F_gen graph at *
  have d : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rcases e with f|f|f|f|f|f <;> obtain ⟨a,b,_⟩ := f <;>
      refine ⟨?_,?_,?_⟩ <;> intro eq <;> subst_vars <;> omega
  refine ⟨d.1,d.2.1,d.2.2,?_,?_⟩
  · rcases e with f|f|f|f|f|f
    · exact .inr (.inr (.inl f))
    · exact .inr (.inr (.inr (.inl f)))
    · exact .inl f
    · exact .inr (.inl f)
    · exact .inr (.inr (.inr (.inr (.inr f))))
    · exact .inr (.inr (.inr (.inr (.inl f))))
  · rcases e with f|f|f|f|f|f
    · exact .inr (.inl f)
    · exact .inl f
    · exact .inr (.inr (.inr (.inr (.inl f))))
    · exact .inr (.inr (.inr (.inr (.inr f))))
    · exact .inr (.inr (.inl f))
    · exact .inr (.inr (.inr (.inl f)))

/-- The bound applies in particular to the least admissible prime. -/
theorem field_prime (h : ℕ) :
    let k := 2^(h+1)+1
    ∃ p : ℕ, p.Prime ∧ 8*k < p ∧ p < 16*k ∧
      (∀ q : ℕ, q.Prime → 8*k < q → p ≤ q) ∧
      p^8 < (16*k)^8 ∧ p^8 ≤ 48^8 * (2^h)^8 := by
  intro k
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨q,hq,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul (8*k) (by omega)
  have hq' : q ≠ 2*(8*k) := by
    rintro rfl
    exact Nat.not_prime_mul (by decide) (by omega) hq
  have ex : ∃ p : ℕ, p.Prime ∧ 8*k < p := ⟨q,hq,l⟩
  obtain ⟨pr,lo⟩ := Nat.find_spec ex
  have sm := Nat.find_min' ex (m:=q) ⟨hq,l⟩
  have up : Nat.find ex < 16*k := by omega
  refine ⟨_,pr,lo,up,fun r hr lr => Nat.find_min' ex ⟨hr,lr⟩,
    Nat.pow_lt_pow_left up (by decide),?_⟩
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  have := Nat.two_pow_pos h
  apply up.le.trans
  unfold k
  rw [pow_succ]
  omega

end Jewel
