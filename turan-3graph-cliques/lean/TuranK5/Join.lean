import TuranK5.Map

namespace TuranK5

private def block {n m : Nat} (x : Fin (n + m)) : Fin n ⊕ Fin m :=
  Fin.addCases (motive := fun _ => Fin n ⊕ Fin m) .inl .inr x

/-- Retain both induced graphs and give every mixed triple the value `cross`. -/
def combine {n m : Nat} (cross : Bool) (H : Graph n) (G : Graph m) : Graph (n+m) where
  table x y z :=
    match block x, block y, block z with
    | .inl i, .inl j, .inl k => H.table i j k
    | .inr i, .inr j, .inr k => G.table i j k
    | _, _, _ => cross

private theorem increasing_le {k n : Nat} {v : Fin k → Fin n}
    (hv : ∀ i j, i < j → v i < v j) {i j : Fin k} (le : i ≤ j) :
    (v i).val ≤ (v j).val := by
  rcases Fin.lt_or_eq_of_le le with lt | rfl
  · exact Nat.le_of_lt (hv _ _ lt)
  · exact Nat.le_refl _

private theorem free_left {n m k : Nat} {H : Graph n} {G : Graph m} {cross : Bool}
    (h : IsKkFree k H) (v : Fin k → Fin (n+m)) (left : ∀ i, (v i).val < n)
    (hv : ∀ i j, i < j → v i < v j) :
    ¬ ∀ i j l, i < j → j < l → (combine cross H G).table (v i) (v j) (v l) = true := by
  let w : Fin k → Fin n := fun i => ⟨(v i).val, left i⟩
  have eq (i) : v i = Fin.castAdd m (w i) := rfl
  intro clique
  apply h w (fun i j hij => hv i j hij)
  intro i j l hij hjl
  have e := clique i j l hij hjl
  rw [eq i, eq j, eq l] at e
  simpa [combine, block, Fin.addCases_left] using e

theorem combine_free {n m a b : Nat} {H : Graph n} {G : Graph m}
    (h : IsKkFree (a+1) H) (g : IsKkFree (b+1) G) :
    IsKkFree (a+b+1) (combine true H G) := by
  intro v hv clique
  let pivot : Fin (a+b+1) := ⟨a, by omega⟩
  by_cases hp : (v pivot).val < n
  · let p : Fin (a+1) → Fin (a+b+1) := fun i => ⟨i.val, by omega⟩
    have left (i : Fin (a+1)) : (v (p i)).val < n := by
      have le : p i ≤ pivot := Nat.le_of_lt_succ i.isLt
      exact Nat.lt_of_le_of_lt (increasing_le hv le) hp
    exact free_left (G := G) (cross := true) h (fun i => v (p i)) left
      (fun i j hij => hv _ _ hij) (fun i j l hij hjl => clique _ _ _ hij hjl)
  · let q : Fin (b+1) → Fin (a+b+1) := fun i => ⟨a + i.val, by omega⟩
    have hq (i j : Fin (b+1)) (hij : i < j) : q i < q j :=
      Nat.add_lt_add_left hij a
    have right (i : Fin (b+1)) : n ≤ (v (q i)).val := by
      have le : pivot ≤ q i := Nat.le_add_right a i.val
      exact Nat.le_trans (Nat.le_of_not_lt hp) (increasing_le hv le)
    let w : Fin (b+1) → Fin m := fun i => ⟨(v (q i)).val - n, by omega⟩
    have eq (i) : v (q i) = Fin.natAdd n (w i) :=
      Fin.ext (Nat.add_sub_of_le (right i)).symm
    have hw (i j : Fin (b+1)) (hij : i < j) : w i < w j := by
      have lt := hv _ _ (hq i j hij)
      rw [eq i, eq j] at lt
      exact Nat.lt_of_add_lt_add_left lt
    apply g w hw
    intro i j l hij hjl
    have e := clique _ _ _ (hq i j hij) (hq j l hjl)
    rw [eq i, eq j, eq l] at e
    simpa [combine, block, Fin.addCases_right] using e

private theorem finRange_split (n m : Nat) :
    List.finRange (n+m) =
      (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  apply Fin.ext
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simpa using hi)]
    simp
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hi)]
    simp [Nat.add_sub_of_le (Nat.le_of_not_lt hi)]

section Counting

variable {α : Type}

private theorem singles_append (f : α → Nat) (xs ys : List α) :
    singles f (xs ++ ys) = singles f xs + singles f ys := by
  induction xs <;> simp_all [singles, Nat.add_assoc]

private theorem pairs_append (f : α → α → Nat) (xs ys : List α) :
    pairs f (xs ++ ys) = pairs f xs + pairs f ys + singles (fun x => singles (f x) ys) xs := by
  induction xs <;> simp_all [pairs, singles, singles_append] <;> omega

private theorem triples_append (f : α → α → α → Nat) (xs ys : List α) :
    triples f (xs ++ ys) = triples f xs + triples f ys +
      pairs (fun x y => singles (f x y) ys) xs + singles (fun x => pairs (f x) ys) xs := by
  induction xs <;> simp_all [triples, pairs, singles, pairs_append] <;> omega

private theorem singles_const (c : Nat) (xs : List α) :
    singles (fun _ => c) xs = xs.length * c := by
  induction xs <;> simp_all [singles, Nat.succ_mul, Nat.add_comm]

theorem pairs_const (c : Nat) (xs : List α) :
    2 * pairs (fun _ _ => c) xs + xs.length * c = xs.length^2 * c := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs, singles_const, List.length_cons]
    grind

theorem triples_zero (xs : List α) : triples (fun _ _ _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hp := pairs_const 0 xs
    simp at hp
    rw [triples, ih]
    omega

end Counting

theorem combine_count {n m : Nat} (cross : Bool) (H : Graph n) (G : Graph m) :
    6 * edgeCount (combine cross H G) + cross.toNat * (n^3 + m^3 + 6*n*m) =
      6 * edgeCount H + 6 * edgeCount G + cross.toNat * (n+m)^3 := by
  unfold edgeCount
  rw [finRange_split n m, triples_append]
  simp only [triples_map, pairs_map, singles_map, combine, block, Fin.addCases_left,
    Fin.addCases_right, singles_const, List.length_finRange]
  have hl := pairs_const (m * cross.toNat) (List.finRange n)
  have hr := pairs_const cross.toNat (List.finRange m)
  rw [List.length_finRange] at hl hr
  grind

private theorem pad_last {n m : Nat} (H : Graph n) (x y z : Fin (n+m))
    (e : (combine false H ⟨fun _ _ _ => false⟩).table x y z = true) : z.val < n := by
  cases z using Fin.addCases with
  | left i => exact i.isLt
  | right i =>
    simp [combine, block, Fin.addCases_right] at e
    split at e <;> contradiction

theorem pad_graph {n k : Nat} (H : Graph n) (h : IsKkFree k H) (hk : 3 ≤ k) (m : Nat) :
    ∃ G : Graph (n+m), IsKkFree k G ∧ edgeCount G = edgeCount H := by
  let E : Graph m := ⟨fun _ _ _ => false⟩
  refine ⟨combine false H E, ?_, ?_⟩
  · intro v hv clique
    let last : Fin k := ⟨k-1, by omega⟩
    have e := clique ⟨0, by omega⟩ ⟨1, by omega⟩ last (Nat.zero_lt_succ 0)
      (by change 1 < k-1; omega)
    have bound := pad_last H _ _ _ e
    have left (i : Fin k) : (v i).val < n := by
      have le : i ≤ last := by change i.val ≤ k-1; omega
      exact Nat.lt_of_le_of_lt (increasing_le hv le) bound
    exact free_left (G := E) (cross := false) h v left hv clique
  · have empty : edgeCount E = 0 := triples_zero (List.finRange m)
    have count := combine_count false H E
    exact Nat.mul_left_cancel (by decide : 0 < 6) (by simpa [empty] using count)

end TuranK5
