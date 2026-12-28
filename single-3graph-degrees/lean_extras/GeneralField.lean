import MidpointCopy
import MidpointFill

namespace Jewel
namespace Midpoint

variable {h p s t : ℕ}

theorem block_copy [Fact p.Prime] (hp : 8*(2^(h+1)+1) < p)
    (large : 16*p^3*p^8*(4*p+2*(h+1)) < t*t)
    {r : Vec p 8 → ℤ} {B : ℕ → Finset (Vec p 8)}
    (blocks : Blocks index r (2^(h+1)+1) t B) :
    ∃ f, IncreasingJ (F h p 8) r (h+1) f := by
  obtain ⟨x,mem,hd⟩ := select (Nat.succ_pos h) hp large blocks.1
  obtain ⟨u,hu,inv⟩ := reindex (h+1)
  let f (k : ℕ) := x (u k)
  have chunk (k : ℕ) (hk : k ≤ 2^(h+1)) : f k ∈ B k := by
    have m := mem (u k) (hu k hk).1
    rw [(hu k hk).2] at m
    exact m
  have order (i j : ℕ) (ij : i < j) (hj : j ≤ 2^(h+1)) :
      index (f i) < index (f j) ∧ r (f i) < r (f j) :=
    blocks.2 i j ij (Nat.lt_succ_of_le hj) _ (chunk i (ij.le.trans hj)) _ (chunk j hj)
  refine ⟨f,fun i j ij hj => (order i j ij hj).2,copy_of_heap ?_⟩
  intro b hb hi
  obtain ⟨_,_,hl,hr⟩ := endpoints hb
  obtain ⟨il,ir⟩ := between hb hi
  refine Or.inl ⟨(order _ _ il (pos_le hi)).1,
    (order _ _ ir (pos_le (hr.trans hi.le))).1,?_⟩
  have whole := labels hp hd hb (by rw [pow_succ _ (h+1)]; omega)
  have first := labels hp hd (b:=2*b) (by omega) (by rw [pow_succ _ (h+1)]; omega)
  have last := labels hp hd (b:=2*b+1) (by omega) (by rw [pow_succ _ (h+1)]; omega)
  rw [(left hb).1, (left hb).2] at first
  rw [(right hb).1, (right hb).2] at last
  unfold f
  rw [inv _ (hl.trans hi.le), inv _ hi, inv _ (hr.trans hi.le), whole, first, last]
  exact ⟨hb,hi,rfl,rfl⟩

theorem reverse_F [Fact p.Prime] (x y z : Vec p 8) (e : F h p 8 x y z) : F h p 8 z y x := by
  rcases e with e|e|e|e|e|e
  · exact .inr (.inr (.inr (.inr (.inr e))))
  · exact .inr (.inr (.inr (.inr (.inl e))))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inl e))
  · exact .inr (.inl e)
  · exact .inl e

/-- Each level of bisection forces a further unit of rank on the outer
pair. For positive height the root edge also supplies its upper bound. -/
theorem rank {V : Type} {G : Rel V} {r : V → ℤ} {q : V → V → ℕ}
    (ok : ∀ x y z, G x y z → r x < r y → r y < r z → S h (q x y) (q x z) (q y z))
    {f : ℕ → V} {a : ℕ} (e : Edges G f s a)
    (ord : ∀ i j, a ≤ i → i < j → j ≤ a+2^s → r (f i) < r (f j)) :
    s ≤ q (f a) (f (a+2^s)) ∧ (0 < s → q (f a) (f (a+2^s)) ≤ h) := by
  induction s generalizing a with
  | zero => exact ⟨Nat.zero_le _,fun h => by omega⟩
  | succ s ih =>
    rw [Edges] at e
    rw [pow_succ] at ord ⊢
    have := Nat.two_pow_pos s
    have c := ok _ _ _ e.1 (ord _ _ le_rfl (by omega) (by omega))
      (ord _ _ (by omega) (by omega) le_rfl)
    have l := (ih e.2.1 (fun i j ai ij hj => ord i j ai ij (by omega))).1
    have u := (ih e.2.2 (fun i j ai ij hj => ord i j (by omega) ij (by omega))).1
    rw [pow_succ] at c
    rw [show a+2^s+2^s = a+2^s*2 by omega] at u
    exact ⟨Nat.succ_le_of_lt ((le_min l u).trans_lt c.2.2.2),fun _ => c.2.1⟩

end Midpoint

/-- Proposition 20, for every prime above the stated threshold. The
witness uses indices 0 through 2^(h+1) in the given order r. -/
theorem field_increasing {h p : ℕ} [Fact p.Prime] (hh : 1 ≤ h)
    (hp : 8 * (2^(h+1)+1) < p) (r : Vec p 8 → ℤ) (ri : Function.Injective r) :
    ∃ f, Midpoint.IncreasingJ (F h p 8) r (h+1) f := by
  obtain ⟨t,ht,sz,large⟩ := parameters (s:=h+1) (by omega) hp
  rcases chunks index r injIndex ri ht (k:=2^(h+1)+1) (by rw [cardVec]; exact sz) with
    ⟨B,H⟩ | ⟨B,H⟩
  · exact Midpoint.block_copy hp large H
  · obtain ⟨f,hf⟩ := Midpoint.block_copy hp large H
    exact ⟨_,Midpoint.reflect Midpoint.reverse_F hf⟩

theorem field_no {h p : ℕ} [Fact p.Prime] (hh : 1 ≤ h) (hp : 8 * (2^(h+1)+1) < p) :
    ¬ Good (F h p 8) (S h) := by
  rintro ⟨r,q,ri,_,ok⟩
  obtain ⟨f,ord,e⟩ := field_increasing hh hp r ri
  obtain ⟨lo,hi⟩ := Midpoint.rank ok e (fun i j _ ij hj =>
    ord i j ij (by simpa using hj))
  exact (Nat.lt_irrefl h) (lo.trans (hi (Nat.succ_pos _)))

end Jewel
