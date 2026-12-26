module

public import StatMech.FK.Tiles.PatchSum

/-!
# Bounding an arrow sum by the number of altered flags

On a union of empty loops meeting the support, valid orientations are determined
by their values on the support. Outside the support each flag has unit weight in norm.
The bound is uniform in the lengths of the loops.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {σ : Tile M → Bool}
  {A F : Finset (Flag M)} {lam : ℝ}

/-- Agreement on the support propagates back along each empty strand. The step into
the support uses only the arrow constraint at the flag outside it. -/
theorem ValidOn.eqOn_of_supportedOn {c d : Flag M → Bool}
    (hc : D.ValidOn σ A c) (hd : D.ValidOn σ A d) (hs : D.SupportedOn F)
    (ha : LoopClosed σ A) (hit : ∀ f ∈ A, ∃ g ∈ F, g ∈ (empty M).strand σ f)
    (he : ∀ g ∈ F, c g = d g) : ∀ f ∈ A, c f = d f := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := hit f hf
  refine (mem_strand.mp hfg).head_induction_on
    (motive := fun x _ ↦ x ∈ A → c x = d x) (fun _ ↦ he g hg) ?_ hf
  intro x y hxy _ ih hx
  by_cases hF : x ∈ F
  · exact he x hF
  have hy : y ∈ A := by
    rcases hxy with rfl | ⟨_, rfl⟩
    · exact (ha x hx).1
    · exact (ha x hx).2
  have step (u : Flag M → Bool) (hu : D.ValidOn σ A u) : u y = !u x := by
    rcases hxy with rfl | ⟨_, rfl⟩
    · exact (hu x hx).1
    · obtain ⟨hw, hsrc, _⟩ := hs x hF
      simpa only [hsrc] using (hu x hx).2 hw
  simpa using (step c hc).symm.trans ((ih hy).trans (step d hd))

/-- Restriction to the support injects the valid orientations into its Boolean colorings. -/
theorem card_validOn_le (hs : D.SupportedOn F) (ha : LoopClosed σ A)
    (hit : ∀ f ∈ A, ∃ g ∈ F, g ∈ (empty M).strand σ f) :
    #{c : ↥A → Bool | D.ValidOn σ A (padded A c)} ≤ 2 ^ #F := by
  calc
    _ ≤ #(univ : Finset (↥F → Bool)) := by
      refine card_le_card_of_injOn (fun c g ↦ padded A c g.val) (fun _ _ ↦ mem_univ _) ?_
      intro c hc d hd h
      have he := (mem_filter.mp hc).2.eqOn_of_supportedOn (mem_filter.mp hd).2 hs ha hit
        (fun g hg ↦ congrFun h ⟨g, hg⟩)
      funext f
      simpa only [padded_mem f.property] using he f.val f.property
    _ = 2 ^ #F := by simp

omit [NeZero M] in
/-- Only flags in the support can contribute a factor larger than one. -/
theorem norm_prod_flagWeight_le (hlam : 0 ≤ sin lam) (hs : D.SupportedOn F) (hFA : F ⊆ A)
    (c : Flag M → Bool) :
    ‖∏ f ∈ A, D.flagWeight lam σ f (c f)‖ ≤ max 1 ((2 * sin lam) ^ (-(1 / 2) : ℝ)) ^ #F := by
  rw [norm_prod]
  simp only [norm_flagWeight hlam]
  rw [← prod_subset hFA (f := D.amp lam) (fun f _ hf ↦ by simp [amp, (hs f hf).1])]
  rw [← prod_const]
  refine prod_le_prod₀ (fun f _ ↦ amp_nonneg hlam f) fun f _ ↦ ?_
  unfold amp
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- The local orientation sum on the empty loops through the support is bounded
independently of their lengths, the switches and the size of the torus. -/
theorem norm_arrowPatch_le (hlam : 0 ≤ sin lam) (hs : D.SupportedOn F)
    (ha : LoopClosed σ A) (hFA : F ⊆ A)
    (hit : ∀ f ∈ A, ∃ g ∈ F, g ∈ (empty M).strand σ f) :
    ‖D.arrowPatch lam σ A‖ ≤ (2 * max 1 ((2 * sin lam) ^ (-(1 / 2) : ℝ))) ^ #F := by
  rw [arrowPatch, ← sum_filter, mul_pow]
  refine (norm_sum_le_of_le _ (fun c _ ↦
    norm_prod_flagWeight_le (σ := σ) hlam hs hFA (padded A c))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast card_validOn_le hs ha hit

end StatMech.Tiles.Diagram
