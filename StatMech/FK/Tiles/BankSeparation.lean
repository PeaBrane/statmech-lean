module

public import StatMech.FK.Tiles.CollarBox

/-!
# Separation of the half-boxes at marks

On the same bank, mark spacing separates the boxes. On opposite banks, their tiles lie on
opposite sides of the wall, even when the two marks are at the same corner.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ}

private theorem place_along (f : Flag M) (k x y : ℤ) :
    place (along f k) (x, y) = place f (k + x, y) := by
  apply Prod.ext <;> simp only [place, along, move] <;> push_cast <;> ring

private theorem place_opp_along (f : Flag M) (k x y : ℤ) :
    place (opp (along f k)) (x, y) = place f (k - x, -1 - y) := by
  have e : f.2 + 2 + 1 = f.2 + 1 + 2 := add_right_comm _ _ _
  apply Prod.ext <;>
    simp only [place, opp, along, move, e, dir_add_two, Prod.fst_neg, Prod.snd_neg] <;>
    push_cast <;> ring

variable [NeZero M] {r : ℕ} {D : Diagram M}

/-- Distinct marked flags in a regular diagram have disjoint half-boxes. -/
theorem bank_disjoint (hD : D.Regular r) {f g : Flag M} (hf : D.Mark f) (hg : D.Mark g)
    (hne : f ≠ g) : Disjoint (bankBox r f) (bankBox r g) := by
  refine disjoint_left.mpr fun t htf htg ↦ ?_
  have hn : Near (4 * r) f.1 g.1 := by
    rw [show 4 * r = 2 * r + 2 * r by omega]
    exact near_add (near_of_bankBox htf) (near_symm (near_of_bankBox htg))
  obtain ⟨k, hk, hg'⟩ := hD.straight f g hf.1 hg.1 hn
  obtain ⟨x, y, hx, hy, hyr, h₁⟩ := (mem_filter.mp htf).2
  obtain ⟨u, v, hu, hv, hvr, h₂⟩ := (mem_filter.mp htg).2
  have he := h₁.symm.trans h₂
  have hs := hD.size
  have hr := hD.pos
  rw [abs_le] at hx hu hk
  rcases hg' with rfl | rfl
  · rw [place_along] at he
    have h := congrArg Prod.fst (place_inj he (by rw [abs_lt]; omega) (by rw [abs_lt]; omega))
    have hk₀ : k ≠ 0 := fun h₀ ↦ hne (by rw [h₀, along_zero])
    exact hD.mark_mark f hf k hk₀ (by rw [abs_le]; omega) hg
  · rw [place_opp_along] at he
    have h := congrArg Prod.snd (place_inj he (by rw [abs_lt]; omega) (by rw [abs_lt]; omega))
    omega

end StatMech.Tiles.Diagram
