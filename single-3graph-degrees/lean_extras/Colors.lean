import Witness
namespace Gate
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def QA (a b c : Nat) : Prop :=
  (a,b,c) ∈ [(2,3,1),(0,4,3),(6,8,7),(8,9,5)]
def QB (a b c : Nat) : Prop :=
  (a,b,c) ∈ [(3,4,2),(4,5,1),(5,6,0)]

def rankB (n : Nat) : Int :=
  if n = 6 then 16 else if 6 < n ∧ n ≤ 16 then (n : Int) - 1 else n

def applies (T : Rel Nat) (r : Nat → Int) (p : Nat → Nat → Nat) (e : Triple) :=
  let i := e.1
  let j := e.2.1
  let k := e.2.2
  r i < r j → r j < r k → T (pair p i j) (pair p i k) (pair p j k)

instance (e : Triple) : Decidable (applies QA Int.ofNat pA e) := by
  unfold applies QA
  infer_instance

theorem firstColoring : Good graph QA := by
  refine ⟨Int.ofNat,pA,fun i j h => Int.ofNat_inj.mp h,?_⟩
  have test : ∀ e ∈ graph.flatMap perms, applies QA Int.ofNat pA e := by
    let t := fun e => decide (applies QA Int.ofNat pA e)
    have ht : (graph.flatMap perms).all t = true := by unfold t; decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp ht e he)
  intro i j k he
  exact test (i,j,k) he

instance (e : Triple) : Decidable (applies QB rankB pB e) := by
  unfold applies QB
  infer_instance

theorem secondColoring : Good graph QB := by
  refine ⟨rankB,pB,?_,?_⟩
  · intro i j h
    unfold rankB at h
    repeat' first | split at h | omega
  have test : ∀ e ∈ graph.flatMap perms, applies QB rankB pB e := by
    let t := fun e => decide (applies QB rankB pB e)
    have ht : (graph.flatMap perms).all t = true := by unfold t; decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp ht e he)
  intro i j k he
  exact test (i,j,k) he

variable {C : Type}
def rev (T : Rel C) : Rel C := fun a b c => T c b a
def overlap (T : Rel C) := ∃ a u b c d, T a u b ∧ T c d u
def walk (T : Rel C) := ∃ a u b v c w d, T a u b ∧ T u v c ∧ T v w d

theorem transfer {F : List Triple} {D : Type} {S : Rel D} {T : Rel C} (g : Good F S)
    (f : D → C) (hom : ∀ a b c, S a b c → T (f a) (f b) (f c)) : Good F T := by
  obtain ⟨r,p,i,h⟩ := g
  exact ⟨r,fun a b => f (p a b),i,fun a b c he x y => hom _ _ _ (h a b c he x y)⟩

theorem revGood {F : List Triple} {T : Rel C} (h : Good F (rev T)) : Good F T := by
  obtain ⟨r,p,inj,h⟩ := h
  refine ⟨fun x => -r x,p,fun i j he => inj i j (by change -r i = -r j at he; omega),?_⟩
  intro a b c e l m
  have f : Edge F c b a := by
    obtain ⟨⟨i,j,k⟩,hi,he⟩ := List.mem_flatMap.mp e
    apply List.mem_flatMap.mpr
    refine ⟨(i,j,k),hi,?_⟩
    simp [perms] at he ⊢
    rcases he with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> simp
  change -r a < -r b at l
  change -r b < -r c at m
  have t := h c b a f (by omega) (by omega)
  unfold rev pair at t
  unfold pair
  rw [Nat.min_comm a b, Nat.max_comm a b, Nat.min_comm a c, Nat.max_comm a c,
      Nat.min_comm b c, Nat.max_comm b c]
  exact t

theorem walkGood {T : Rel C} (w : walk T) : Good graph T := by
  obtain ⟨a,u,b,v,c,x,d,h1,h2,h3⟩ := w
  apply transfer secondColoring (fun i => [d,c,b,a,u,v,x][i]?.getD a)
  intro i j k he
  simp [QB] at he
  rcases he with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact h1
  · exact h2
  · exact h3

theorem overlapsGood {T : Rel C} (w : overlap T) (z : overlap (rev T)) : Good graph T := by
  obtain ⟨a,u,b,c,d,h1,h2⟩ := w
  obtain ⟨e,v,f,g,l,h3,h4⟩ := z
  apply transfer firstColoring (fun i => [c,b,a,u,d,g,f,e,v,l][i]?.getD a)
  intro i j k he
  simp [QA] at he
  rcases he with h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact h1
  · exact h2
  · exact h3
  · exact h4
end Gate
