module

public import StatMech.Potts.Cubic.Tree.Metric

/-!
# Counting binary families of non-backtracking paths

The first child of a fork keeps the starting site of its parent. The second child starts
anywhere in a ball around it. So each fork costs one ball and each leaf one path.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Tree

variable {d N n k : ℕ} [NeZero N]

/-- A nearest-neighbour path of `n` sites from `x` without immediate reversals. -/
def IsLeaf (x : Torus d N) (f : Fin n → Torus d N) : Prop :=
  (∀ i : Fin n, i.val = 0 → f i = x) ∧
  (∀ i j : Fin n, j.val = i.val + 1 → OpenAdj univ (f i) (f j)) ∧
  ∀ i j : Fin n, j.val = i.val + 2 → f j ≠ f i

theorem card_leaf (x : Torus d N) (m : ℕ) :
    #{f : Fin (m + 2) → Torus d N | IsLeaf x f} ≤ 2 * d * (2 * d - 1) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    refine (card_le_card_of_injOn (fun f ↦ f 1) (fun f hf ↦ ?_) ?_).trans (card_near x)
    · have hf := (mem_filter.mp hf).2
      have := mem_near (hf.2.1 0 1 rfl)
      rwa [hf.1 0 rfl] at this
    · intro f hf g hg h
      have hf := (mem_filter.mp hf).2.1 0 rfl
      have hg := (mem_filter.mp hg).2.1 0 rfl
      funext i
      fin_cases i
      · exact hf.trans hg.symm
      · exact h
  | succ m ih =>
    have hmaps : ∀ f ∈ ({f | IsLeaf x f} : Finset (Fin (m + 3) → Torus d N)),
        (Fin.init f : Fin (m + 2) → Torus d N) ∈
          ({f | IsLeaf x f} : Finset (Fin (m + 2) → Torus d N)) := by
      intro f hf
      have hf := (mem_filter.mp hf).2
      exact mem_filter.mpr ⟨mem_univ _, fun i hi ↦ hf.1 i.castSucc hi,
        fun i j hij ↦ hf.2.1 i.castSucc j.castSucc hij,
        fun i j hij ↦ hf.2.2 i.castSucc j.castSucc hij⟩
    refine (card_le_mul_card_image_of_maps_to hmaps (2 * d - 1) fun g _ ↦ ?_).trans ?_
    · let a : Fin (m + 2) := ⟨m, by omega⟩
      let b : Fin (m + 2) := ⟨m + 1, by omega⟩
      by_cases he : g a ∈ near (g b)
      · have hcard : #((near (g b)).erase (g a)) ≤ 2 * d - 1 := by
          rw [card_erase_of_mem he]
          exact Nat.sub_le_sub_right (card_near (g b)) 1
        refine (card_le_card_of_injOn (fun f ↦ f (Fin.last _)) (fun f hf ↦ ?_) ?_).trans hcard
        · obtain ⟨hl, rfl⟩ := mem_filter.mp hf
          have hl := (mem_filter.mp hl).2
          exact mem_erase.mpr ⟨hl.2.2 a.castSucc (Fin.last _) rfl,
            mem_near (hl.2.1 b.castSucc (Fin.last _) rfl)⟩
        · intro f hf g' hg h
          have hf := (mem_filter.mp hf).2
          have hg := (mem_filter.mp hg).2
          rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g', hf, hg]
          exact congrArg _ h
      · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)).trans_le (Nat.zero_le _)
        rintro f hf rfl
        have hf := (mem_filter.mp hf).2
        exact he (mem_near (adj_symm (hf.2.1 a.castSucc b.castSucc rfl)))
    · calc (2 * d - 1) * _ ≤ (2 * d - 1) * (2 * d * (2 * d - 1) ^ m) :=
            Nat.mul_le_mul_left _ ih
        _ = 2 * d * (2 * d - 1) ^ (m + 1) := by ring

/-- Index of a leaf of the first child. -/
def lo (a : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨a, by have := a.2; have := pow_succ 2 k; omega⟩

/-- Index of a leaf of the second child. -/
def hi (a : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + a, by have := a.2; have := pow_succ 2 k; omega⟩

theorem lo_or_hi (a : Fin (2 ^ (k + 1))) : (∃ b, a = lo b) ∨ ∃ b, a = hi b := by
  have ha := a.2
  have hp := pow_succ 2 k
  by_cases h : a.val < 2 ^ k
  · exact .inl ⟨⟨a, h⟩, rfl⟩
  · exact .inr ⟨⟨a - 2 ^ k, by omega⟩, Fin.ext (by simp only [hi]; omega)⟩

/-- Put two families side by side. -/
def join {X : Type*} (s t : Fin (2 ^ k) → X) (a : Fin (2 ^ (k + 1))) : X :=
  if h : a.val < 2 ^ k then s ⟨a, h⟩
  else t ⟨a - 2 ^ k, by have := a.2; have := pow_succ 2 k; omega⟩

theorem join_lo {X : Type*} (s t : Fin (2 ^ k) → X) (a : Fin (2 ^ k)) :
    join s t (lo a) = s a := dite_eq_left a.2

theorem join_hi {X : Type*} (s t : Fin (2 ^ k) → X) (a : Fin (2 ^ k)) :
    join s t (hi a) = t a := by
  have h : ¬(hi a).val < 2 ^ k := by simp [hi]
  rw [join, dite_eq_right h]
  congr
  simp [hi]

/-- Families of `2 ^ k` leaves in which a fork at height `j` moves by at most `R j`. -/
def shapes (n : ℕ) (R : ℕ → ℕ) : (k : ℕ) → Torus d N → Finset (Fin (2 ^ k) → Fin n → Torus d N)
  | 0, x => {s | ∀ a, IsLeaf x (s a)}
  | k + 1, x => {s | ∃ y ∈ ball x (R (k + 1)),
      (fun a ↦ s (lo a)) ∈ shapes n R k x ∧ (fun a ↦ s (hi a)) ∈ shapes n R k y}

theorem mem_shapes_zero {R : ℕ → ℕ} {x : Torus d N} {s : Fin (2 ^ 0) → Fin n → Torus d N} :
    s ∈ shapes n R 0 x ↔ ∀ a, IsLeaf x (s a) := by simp [shapes]

theorem mem_shapes_succ {R : ℕ → ℕ} {x : Torus d N} {s : Fin (2 ^ (k + 1)) → Fin n → Torus d N} :
    s ∈ shapes n R (k + 1) x ↔ ∃ y ∈ ball x (R (k + 1)),
      (fun a ↦ s (lo a)) ∈ shapes n R k x ∧ (fun a ↦ s (hi a)) ∈ shapes n R k y := by
  simp [shapes]

/-- The number of families with `S` paths per leaf and one ball per fork. -/
def shapeCount (d S : ℕ) (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 => (2 * R (k + 1) + 1) ^ d * shapeCount d S R k ^ 2

theorem card_shapes (R : ℕ → ℕ) (m k : ℕ) (x : Torus d N) :
    #(shapes (m + 2) R k x) ≤ shapeCount d (2 * d * (2 * d - 1) ^ m) R k := by
  induction k generalizing x with
  | zero =>
    refine (card_le_card_of_injOn (fun s ↦ s 0) (fun s hs ↦ ?_) ?_).trans (card_leaf x m)
    · exact mem_filter.mpr ⟨mem_univ _, mem_shapes_zero.mp hs 0⟩
    · intro s _ t _ h
      funext a
      obtain rfl : a = 0 := Fin.ext (by have := a.2; simp only [pow_zero] at this; omega)
      exact h
  | succ k ih =>
    let T := (ball x (R (k + 1))).biUnion fun y ↦ shapes (m + 2) R k x ×ˢ shapes (m + 2) R k y
    have hT : #T ≤ shapeCount d (2 * d * (2 * d - 1) ^ m) R (k + 1) := by
      refine (card_biUnion_le_card_mul _ _ _ fun y _ ↦ ?_).trans
        (Nat.mul_le_mul_right _ (card_ball x _))
      rw [card_product, sq]
      exact Nat.mul_le_mul (ih x) (ih y)
    refine (card_le_card_of_injOn (t := T)
      (fun s ↦ (fun a ↦ s (lo a), fun a ↦ s (hi a))) (fun s hs ↦ ?_) ?_).trans hT
    · obtain ⟨y, hy, h⟩ := mem_shapes_succ.mp hs
      exact mem_biUnion.mpr ⟨y, hy, mem_product.mpr h⟩
    · intro s _ t _ h
      funext a
      rcases lo_or_hi a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact congrFun (congrArg Prod.fst h) b
      · exact congrFun (congrArg Prod.snd h) b

end StatMech.Cubic.Tree
