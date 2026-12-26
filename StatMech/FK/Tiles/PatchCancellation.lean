module

public import StatMech.FK.Tiles.PatchSum

/-!
# Cancellation outside a union of loops

At fixed switches the arrow sum factors over any union of empty loops and its complement.
If the union contains all insertions, the complementary factor cancels against the vacuum.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {lam : ℝ} {D : Diagram M} {σ : Tile M → Bool}
  {F A : Finset (Flag M)}

private theorem closed_compl (hA : LoopClosed σ A) : LoopClosed σ Aᶜ := by
  intro f hf
  have h := mem_compl.mp hf
  constructor
  · exact mem_compl.mpr fun hp ↦ h (pass_pass σ f ▸ (hA _ hp).1)
  · exact mem_compl.mpr fun ho ↦ h (opp_opp f ▸ (hA _ ho).2)

private theorem valid_split (D : Diagram M) (σ : Tile M → Bool) (A : Finset (Flag M))
    (c : Flag M → Bool) :
    D.Valid σ c ↔ D.ValidOn σ A c ∧ D.ValidOn σ Aᶜ c := by
  constructor
  · intro h
    exact ⟨fun f _ ↦ ⟨h.2 f, h.1 f⟩, fun f _ ↦ ⟨h.2 f, h.1 f⟩⟩
  · rintro ⟨ha, hb⟩
    have hall : D.ValidOn σ univ c :=
      fun f _ ↦ if hf : f ∈ A then ha f hf else hb f (mem_compl.mpr hf)
    exact ⟨fun f ↦ (hall f (mem_univ f)).2, fun f ↦ (hall f (mem_univ f)).1⟩

omit [NeZero M] in
private theorem restrict_term (D : Diagram M) (lam : ℝ) (hA : LoopClosed σ A)
    (c : Flag M → Bool) :
    (if D.ValidOn σ A (padded A fun f ↦ c f) then
      ∏ f ∈ A, D.flagWeight lam σ f (padded A (fun g ↦ c g) f) else 0) =
    if D.ValidOn σ A c then ∏ f ∈ A, D.flagWeight lam σ f (c f) else 0 := by
  refine ite_congr ?_ (fun _ ↦ ?_) fun _ ↦ rfl
  · refine propext (forall_congr' fun f ↦ forall_congr' fun hf ↦ ?_)
    simp only [padded_mem hf, padded_mem (hA f hf).1, padded_mem (hA f hf).2]
  · exact prod_congr rfl fun f hf ↦ congrArg _ (padded_mem hf fun g ↦ c g)

omit [NeZero M] in
private def splitColors (A : Finset (Flag M)) :
    (Flag M → Bool) ≃ (↥A → Bool) × (↥(Aᶜ) → Bool) :=
  let e : {f : Flag M // f ∉ A} ≃ ↥(Aᶜ) := Equiv.subtypeEquivRight fun _ ↦ mem_compl.symm
  (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ Bool).trans
    ((Equiv.refl _).prodCongr (e.arrowCongr (Equiv.refl _)))

/-- A union of empty loops separates both the arrow constraints and the weight product. -/
theorem orientation_sum_eq_patches (D : Diagram M) (lam : ℝ) (hA : LoopClosed σ A) :
    (∑ c : Flag M → Bool, if D.Valid σ c then ∏ f, D.flagWeight lam σ f (c f) else 0) =
      D.arrowPatch lam σ A * D.arrowPatch lam σ Aᶜ := by
  rw [arrowPatch, arrowPatch, sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitColors A) _ _ fun c ↦ ?_
  refine Eq.trans ?_ (congrArg₂ (· * ·) (restrict_term D lam hA c)
    (restrict_term D lam (closed_compl hA) c)).symm
  rw [valid_split D σ A, ← prod_mul_prod_compl A (fun f ↦ D.flagWeight lam σ f (c f))]
  by_cases ha : D.ValidOn σ A c <;> simp [ha]

private theorem patch_compl_eq_empty (hs : D.SupportedOn F) (hf : F ⊆ A)
    (lam : ℝ) (σ : Tile M → Bool) :
    D.arrowPatch lam σ Aᶜ = (empty M).arrowPatch lam σ Aᶜ := by
  have h (f : Flag M) (hfc : f ∈ Aᶜ) := hs f fun hF ↦ mem_compl.mp hfc (hf hF)
  refine sum_congr rfl fun c _ ↦ ite_congr ?_ (fun _ ↦ ?_) fun _ ↦ rfl
  · refine propext (forall_congr' fun f ↦ forall_congr' fun hfc ↦ ?_)
    obtain ⟨hw, ho, _⟩ := h f hfc
    simp [hw, ho, empty]
  · refine prod_congr rfl fun f hfc ↦ ?_
    obtain ⟨hw, ho, ht⟩ := h f hfc
    simp [flagWeight, sideWeight, hw, ho, ht, empty]

/-- The relative insertion can be evaluated on any union of empty loops containing its
support. The full vacuum sum is nonzero, so its complementary factor cancels. -/
theorem arrowInsertion_eq_patch (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hs : D.SupportedOn F) (hf : F ⊆ A) (hA : LoopClosed σ A) :
    D.arrowInsertion lam σ = D.arrowPatch lam σ A / (empty M).arrowPatch lam σ A := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hv : (empty M).arrowPatch lam σ A * (empty M).arrowPatch lam σ Aᶜ =
      (arrowVacuum lam σ : ℂ) :=
    (orientation_sum_eq_patches (empty M) lam hA).symm.trans (orientation_sum_empty he hc σ)
  have hn := hv.trans_ne (Complex.ofReal_ne_zero.mpr (arrowVacuum_pos h₀ h₁ σ).ne')
  rw [arrowInsertion, orientation_sum_eq_patches D lam hA, patch_compl_eq_empty hs hf, ← hv,
    mul_div_mul_right _ _ (right_ne_zero_of_mul hn)]

end StatMech.Tiles.Diagram
