module

public import StatMech.FK.Tiles.DiamondNet

/-!
# Occupied crossings in the checker annulus

A cropped path connects the rims using the induced bonds alone. No connection
through the exterior or through a wired boundary is needed.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.DiamondCover
open ThreeState.SquareBox

/-- Opening more bonds preserves a connection between the two rims. -/
theorem connectedRims_mono (n : ℕ) : Monotone (connectedRims n) := by
  rintro A B h ⟨z, w, hz, hw, hzw⟩
  exact ⟨z, w, hz, hw, (netOn (annulus n)).linked_mono A h hzw⟩

variable {M n : ℕ} {v : Tile M} {A : Finset (Tile M)} {c : ℤ × ℤ}

private theorem localStep_linked (z w : ↥(annulus n))
    (h : LocalStep (occupied v A) c z.val w.val) :
    (netOn (annulus n)).Linked (univ.filter fun e ↦ chartBond v c n e ∈ A) z w := by
  obtain ⟨hadj, ha⟩ := h
  have hor : Forward z.val w.val ∨ Forward w.val z.val := by
    simp only [Adj, Forward, abs_eq_max_neg] at hadj ⊢
    omega
  rcases hor with hzw | hwz
  · exact (netOn (annulus n)).edge_linked _ (e := ⟨(z, w), hzw⟩)
      (mem_filter.mpr ⟨mem_univ _, ha⟩)
  · have heq : label (embed c w.val) (embed c z.val) = label (embed c z.val) (embed c w.val) := by
      simp only [label, min_comm]
    apply Eq.symm
    exact (netOn (annulus n)).edge_linked _ (e := ⟨(w, z), hwz⟩)
      (mem_filter.mpr ⟨mem_univ _, show occupied v A (label (embed c w.val) (embed c z.val)) by
        rw [heq]
        exact ha⟩)

/-- An occupied crossing gives an actual bond connection in the induced annulus. -/
theorem Crosses.connected (h : Crosses (occupied v A) c n) :
    connectedRims n (univ.filter fun e ↦ chartBond v c n e ∈ A) := by
  obtain ⟨z, w, hz, hw, p⟩ := h
  have hz' : z ∈ annulus n := mem_annulus.mpr (by omega)
  have hw' : w ∈ annulus n := mem_annulus.mpr (by omega)
  refine ⟨⟨z, hz'⟩, ⟨w, hw'⟩, hz, hw, ?_⟩
  clear hw
  revert hw'
  induction p with
  | refl => intro; rfl
  | @tail u w _ step ih =>
    intro hw'
    have hu : u ∈ annulus n := mem_annulus.mpr ⟨step.2.1, step.2.2.1.le⟩
    exact Eq.trans (ih hu) (localStep_linked ⟨u, hu⟩ ⟨w, hw'⟩ step.1)

end StatMech.Tiles.DiamondCover
