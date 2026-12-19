module

public import StatMech.RandomCurrent.Box
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite family of integer translates fits into one cube. All sites are shifted by
the same integer vector, so pair displacements are preserved across the translated cubes. -/
@[expose] public section
open Finset
namespace StatMech.RandomCurrent.Box

theorem exists_lattice_placement_all (B : Finset (Fin 3 → ℤ)) (D : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∃ U : (Fin 3 → ℤ) → Vertex D → Vertex k,
      (∀ x ∈ B, ∃ v : Fin 3 → ℕ, ∀ y i, (U x y i).val = v i + (y i).val) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ a b i, ((U x a i).val : ℤ) - ((U y b i).val : ℤ) =
        (x i + (a i).val) - (y i + (b i).val)) := by
  let M := ∑ x ∈ B, ∑ i, (x i).natAbs
  have hM (x) (hx : x ∈ B) (i : Fin 3) : (x i).natAbs ≤ M := by
    calc
      _ ≤ ∑ j, (x j).natAbs := single_le_sum (f := fun j ↦ (x j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      _ ≤ M := single_le_sum (f := fun x : Fin 3 → ℤ ↦ ∑ j, (x j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hx
  let v (x : Fin 3 → ℤ) (i : Fin 3) := min (x i + M).toNat (2 * M)
  have hv (x) (hx : x ∈ B) (i : Fin 3) : (v x i : ℤ) = x i + M := by
    have := hM x hx i
    unfold v
    omega
  let U (x : Fin 3 → ℤ) (y : Vertex D) (i : Fin 3) : Fin (2 * M + D + 1) :=
    ⟨v x i + (y i).val, by have h : v x i ≤ 2 * M := min_le_right _ _; omega⟩
  refine ⟨2 * M + D + 1, by omega, U, fun x _ ↦ ⟨v x, fun _ _ ↦ rfl⟩, ?_⟩
  intro x hx y hy a b i
  simp only [U, Nat.cast_add, hv x hx i, hv y hy i]
  omega

theorem exists_lattice_placement (B : Finset (Fin 3 → ℤ)) {D : ℕ} (a : Vertex D) :
    ∃ k : ℕ, 0 < k ∧ ∃ U : (Fin 3 → ℤ) → Vertex D → Vertex k,
      (∀ x ∈ B, ∃ v : Fin 3 → ℕ, ∀ y i, (U x y i).val = v i + (y i).val) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ i, ((U x a i).val : ℤ) - ((U y a i).val : ℤ) = x i - y i) := by
  obtain ⟨k, hk, U, hv, hu⟩ := exists_lattice_placement_all B D
  refine ⟨k, hk, U, hv, ?_⟩
  intro x hx y hy i
  rw [hu x hx y hy, add_sub_add_right_eq_sub]

theorem exists_lattice_pair (x y : Fin 3 → ℤ) :
    ∃ D : ℕ, ∃ a b : Vertex D, ∀ i, ((a i).val : ℤ) - ((b i).val : ℤ) = x i - y i := by
  obtain ⟨k, _, U, _, h⟩ := exists_lattice_placement {x, y} (D := 1) (fun _ ↦ 0)
  exact ⟨k, U x _, U y _, h x (by simp) y (by simp)⟩

end StatMech.RandomCurrent.Box
