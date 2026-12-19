module

public import StatMech.RandomCurrent.Box
public import StatMech.RandomCurrent.GGRCurrent

/-! The two-arm estimate on a three-dimensional Ising box. The geometry is measured
by the number of interior edge slots, the number of physical vertices and the number
of boundary sites, without any contribution to these counts from the ghost. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Box

variable {n : ℕ}

def sites (n : ℕ) : Finset (Option (Vertex n)) := univ.map .some

def surface (n : ℕ) : Finset (Option (Vertex n)) := (boundary n).map .some

@[simp] theorem card_sites (n : ℕ) : #(sites n) = n ^ 3 := by
  rw [sites, card_map, card_univ, card_vertex]

theorem card_surface_le (n : ℕ) : #(surface n) ≤ 6 * n ^ 2 := by
  rw [surface, card_map]
  exact card_boundary_le n

@[simp] theorem none_notMem_sites (n : ℕ) : none ∉ sites n := by
  simp [sites, mem_map]

@[simp] theorem some_mem_sites (x : Vertex n) : some x ∈ sites n := by
  simp [sites, mem_map]

theorem interior_endpoints (e : Edge n ⊕ Vertex n) (he : e ∈ interior n) :
    (fullGraph n).src e ∈ sites n ∧ (fullGraph n).dst e ∈ sites n := by
  cases e with
  | inl e => exact ⟨some_mem_sites _, some_mem_sites _⟩
  | inr x => exact False.elim (inr_notMem_interior x he)

theorem exterior_endpoints (β : ℝ) (e : Edge n ⊕ Vertex n) (he : e ∉ interior n)
    (hβ : fullCoupling n β e ≠ 0) :
    ((fullGraph n).src e ∈ sites n → (fullGraph n).src e ∈ surface n) ∧
    ((fullGraph n).dst e ∈ sites n → (fullGraph n).dst e ∈ surface n) := by
  cases e with
  | inl e => exact False.elim (he (inl_mem_interior e))
  | inr x =>
    have hb : x ∈ boundary n := by_contra fun hx ↦ hβ (field_eq_zero_of_notMem hx β)
    exact ⟨fun _ ↦ mem_map.mpr ⟨x, hb, rfl⟩, fun h ↦ False.elim (none_notMem_sites n h)⟩

/-- The double-current two-arm sum in a three-dimensional cube of side `n`. -/
theorem sum_splitProb_le (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    (∑ e ∈ interior n, splitProb (fullGraph n) (fullCoupling n β) (interior n) none
      ((fullGraph n).src e) ((fullGraph n).dst e)) ≤
      1 / Real.tanh β ^ 2 * GGR.edgeBound 3 n := by
  refine GGR.sum_splitProb_le_box (fullGraph n) (fullCoupling_nonneg hβ.le)
    (Subset.refl _) interior_endpoints (none_notMem_sites n) (exterior_endpoints β)
    hβ (fun _ he ↦ fullCoupling_interior β he) (by decide) ?_ ?_ ?_ ?_
  · exact_mod_cast (show 1 ≤ n by omega)
  · simp [card_interior]
  · simp [card_sites]
  · norm_num
    exact_mod_cast card_surface_le n

end StatMech.RandomCurrent.Box
