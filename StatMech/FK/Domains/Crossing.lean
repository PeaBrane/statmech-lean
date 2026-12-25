module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Crossing paths in the plane

Let one path in `ℤ²` go from the left to the right of another path, and let the other one go from
below the first path to above it. If the steps of both paths have length at most `L`, then the paths
come within distance `2 L` of each other (`exists_near_of_cross`).

The proof is a discrete winding number. Let `p i` and `r j` be the points of the paths. If they stay
apart, then the four differences `p i - r j` at the corners of every cell of the grid of the pairs
`(i, j)` lie in one half plane. So the number of times that the difference crosses the positive half
axis is zero along the boundary of every cell, and hence along the boundary of the whole grid. But
there it is one.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.FKDomain

/-- The points `x` and `y` are joined in `S` by steps of length at most `L` in both coordinates. -/
def Steps (L : ℤ) (S : Set (Fin 2 → ℤ)) : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop :=
  Relation.ReflTransGen fun x y ↦ x ∈ S ∧ y ∈ S ∧ ∀ i, |x i - y i| ≤ L

theorem Steps.exists_seq {L : ℤ} {S : Set (Fin 2 → ℤ)} {x y : Fin 2 → ℤ} (h : Steps L S x y)
    (hx : x ∈ S) : ∃ (n : ℕ) (f : ℕ → Fin 2 → ℤ), f 0 = x ∧ f n = y ∧ (∀ i ≤ n, f i ∈ S) ∧
      ∀ i < n, ∀ k, |f i k - f (i + 1) k| ≤ L := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, fun _ _ ↦ hx, by simp⟩
  | @tail y z _ h ih =>
    obtain ⟨n, f, h₀, hn, hS, hf⟩ := ih
    refine ⟨n + 1, fun i ↦ if i ≤ n then f i else z, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (ite_eq_left (Nat.zero_le n)).trans h₀
    · exact ite_eq_right (by omega)
    · dsimp only
      split_ifs with hin
      exacts [hS i hin, h.2.1]
    · dsimp only
      rw [ite_eq_left (show i ≤ n by omega)]
      by_cases hin : i + 1 ≤ n
      · rw [ite_eq_left hin]
        exact hf i (by omega)
      · rw [ite_eq_right hin, show i = n by omega, hn]
        exact h.2.2

/-- The side of a point: one above the first axis, zero below it. -/
def side (d : Fin 2 → ℤ) : ℤ := if 0 ≤ d 1 then 1 else 0

/-- The signed number of crossings of the positive half axis in one step. -/
def crossings (d d' : Fin 2 → ℤ) : ℤ := if 0 < d 0 ∧ 0 < d' 0 then side d' - side d else 0

theorem crossings_of_side {d d' : Fin 2 → ℤ} (h : side d = side d') : crossings d d' = 0 := by
  rw [crossings, h, sub_self, ite_self]

/-- The number of crossings along the boundary of a cell is zero. -/
theorem crossings_cell {L : ℤ} {d₁ d₂ d₃ d₄ : Fin 2 → ℤ} (h₂ : ∀ k, |d₁ k - d₂ k| ≤ L)
    (h₃ : ∀ k, |d₁ k - d₃ k| ≤ L) (h₄ : ∀ k, |d₂ k - d₄ k| ≤ L) (hd : ∃ k, 2 * L < |d₁ k|) :
    crossings d₁ d₂ + crossings d₂ d₄ = crossings d₁ d₃ + crossings d₃ d₄ := by
  have h₂₀ := abs_le.mp (h₂ 0)
  have h₂₁ := abs_le.mp (h₂ 1)
  have h₃₀ := abs_le.mp (h₃ 0)
  have h₃₁ := abs_le.mp (h₃ 1)
  have h₄₀ := abs_le.mp (h₄ 0)
  have h₄₁ := abs_le.mp (h₄ 1)
  obtain hk | hk := Fin.exists_fin_two.mp hd
  · obtain hk | hk := lt_abs.mp hk
    · have a₁ : 0 < d₁ 0 := by omega
      have a₂ : 0 < d₂ 0 := by omega
      have a₃ : 0 < d₃ 0 := by omega
      have a₄ : 0 < d₄ 0 := by omega
      simp only [crossings, a₁, a₂, a₃, a₄, and_self, ite_true]
      ring
    · have a₁ : ¬ 0 < d₁ 0 := by omega
      have a₄ : ¬ 0 < d₄ 0 := by omega
      simp only [crossings, a₁, a₄, false_and, and_false, ite_false]
  · obtain hk | hk := lt_abs.mp hk
    · have a₁ : 0 ≤ d₁ 1 := by omega
      have a₂ : 0 ≤ d₂ 1 := by omega
      have a₃ : 0 ≤ d₃ 1 := by omega
      have a₄ : 0 ≤ d₄ 1 := by omega
      simp only [crossings, side, a₁, a₂, a₃, a₄, ite_true, sub_self, ite_self]
    · have a₁ : ¬ 0 ≤ d₁ 1 := by omega
      have a₂ : ¬ 0 ≤ d₂ 1 := by omega
      have a₃ : ¬ 0 ≤ d₃ 1 := by omega
      have a₄ : ¬ 0 ≤ d₄ 1 := by omega
      simp only [crossings, side, a₁, a₂, a₃, a₄, ite_false, sub_self, ite_self]

/-- **Crossing paths come close.** The path in `P` goes from below `Q` to above `Q`, and the path in
`Q` goes from the left of `P` to the right of `P`. -/
theorem exists_near_of_cross {L : ℤ} {P Q : Set (Fin 2 → ℤ)} {p p' r r' : Fin 2 → ℤ}
    (hP : Steps L P p p') (hQ : Steps L Q r r') (hp : p ∈ P) (hr : r ∈ Q)
    (left : ∀ x ∈ P, r 0 < x 0) (right : ∀ x ∈ P, x 0 ≤ r' 0) (below : ∀ y ∈ Q, p 1 < y 1)
    (above : ∀ y ∈ Q, y 1 ≤ p' 1) : ∃ x ∈ P, ∃ y ∈ Q, ∀ k, |x k - y k| ≤ 2 * L := by
  by_contra! hno
  obtain ⟨m, f, hf₀, hfm, hfP, hf⟩ := hP.exists_seq hp
  obtain ⟨n, g, hg₀, hgn, hgQ, hg⟩ := hQ.exists_seq hr
  let d (i j : ℕ) : Fin 2 → ℤ := f i - g j
  have hcell (i j : ℕ) (hi : i < m) (hj : j < n) :
      crossings (d i j) (d (i + 1) j) + crossings (d (i + 1) j) (d (i + 1) (j + 1)) =
        crossings (d i j) (d i (j + 1)) + crossings (d i (j + 1)) (d (i + 1) (j + 1)) := by
    refine crossings_cell (L := L) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) ?_
    · have h := hf i hi k
      rwa [show d i j k - d (i + 1) j k = f i k - f (i + 1) k by simp only [d, Pi.sub_apply]; ring]
    · have h := hg j hj k
      rw [abs_sub_comm] at h
      rwa [show d i j k - d i (j + 1) k = g (j + 1) k - g j k by simp only [d, Pi.sub_apply]; ring]
    · have h := hg j hj k
      rw [abs_sub_comm] at h
      rwa [show d (i + 1) j k - d (i + 1) (j + 1) k = g (j + 1) k - g j k by
        simp only [d, Pi.sub_apply]; ring]
    · exact hno _ (hfP i hi.le) _ (hgQ j hj.le)
  -- The sum along a row does not depend on the row.
  have hrow : ∀ j ≤ n, ∑ i ∈ range m, crossings (d i j) (d (i + 1) j) =
      ∑ i ∈ range m, crossings (d i 0) (d (i + 1) 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      have h₁ : crossings (d m j) (d m (j + 1)) = 0 := by
        refine crossings_of_side ?_
        have a (j' : ℕ) (hj' : j' ≤ n) : side (d m j') = 1 := by
          refine ite_eq_left ?_
          have := above _ (hgQ j' hj')
          simp only [d, Pi.sub_apply, hfm]
          omega
        rw [a j (by omega), a (j + 1) hj]
      have h₂ : crossings (d 0 j) (d 0 (j + 1)) = 0 := by
        refine crossings_of_side ?_
        have a (j' : ℕ) (hj' : j' ≤ n) : side (d 0 j') = 0 := by
          refine ite_eq_right ?_
          have := below _ (hgQ j' hj')
          simp only [d, Pi.sub_apply, hf₀]
          omega
        rw [a j (by omega), a (j + 1) hj]
      have h₃ := sum_congr rfl fun i hi ↦ hcell i j (mem_range.mp hi) (by omega)
      have h₄ := sum_range_sub (fun i ↦ crossings (d i j) (d i (j + 1))) m
      rw [sum_sub_distrib] at h₄
      rw [sum_add_distrib, sum_add_distrib] at h₃
      linarith
  have h₁ : ∑ i ∈ range m, crossings (d i n) (d (i + 1) n) = 0 := by
    refine sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦ ?_
    have := right _ (hfP i (mem_range.mp hi).le)
    have h := h.1
    simp only [d, Pi.sub_apply, hgn] at h
    omega
  have h₂ : ∑ i ∈ range m, crossings (d i 0) (d (i + 1) 0) = 1 := by
    have h₃ : ∀ i ≤ m, 0 < d i 0 0 := fun i hi ↦ by
      have := left _ (hfP i hi)
      simp only [d, Pi.sub_apply, hg₀]
      omega
    have h₆ : ∀ i ∈ range m, crossings (d i 0) (d (i + 1) 0) = side (d (i + 1) 0) - side (d i 0) :=
      fun i hi ↦ ite_eq_left ⟨h₃ i (mem_range.mp hi).le, h₃ (i + 1) (mem_range.mp hi)⟩
    rw [sum_congr rfl h₆, sum_range_sub (fun i ↦ side (d i 0)) m]
    have h₄ := above _ hr
    have h₅ := below _ hr
    rw [side, side, ite_eq_left (by simp only [d, Pi.sub_apply, hfm, hg₀]; omega),
      ite_eq_right (by simp only [d, Pi.sub_apply, hf₀, hg₀]; omega), sub_zero]
  have h₃ := hrow n le_rfl
  omega

end StatMech.FKDomain
