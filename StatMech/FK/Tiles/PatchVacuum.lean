module

public import StatMech.FK.Tiles.PatchSum
import Mathlib.Algebra.BigOperators.Pi

/-!
# Empty arrow sums on closed patches

On a union of complete loops each orientation can be flipped independently. This gives
the exact vacuum weight even if the patch contains loops winding around the torus.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {σ : Tile M → Bool} {A : Finset (Flag M)} {lam : ℝ}

private theorem strand_in_patch (hA : LoopClosed σ A) {f : Flag M} (hf : f ∈ A) :
    (empty M).strand σ f ⊆ A := by
  intro g hg
  rw [mem_strand] at hg
  induction hg with
  | refl => exact hf
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | ⟨-, rfl⟩
    · exact (hA x ih).1
    · exact (hA x ih).2

private theorem patch_xor (hA : LoopClosed σ A) {c u : Flag M → Bool}
    (hc : (empty M).Valid σ c) (hu : (empty M).ValidOn σ A u) {f g : Flag M}
    (hf : f ∈ A) (hg : g ∈ (empty M).strand σ f) :
    xor (u g) (c g) = xor (u f) (c f) := by
  rw [mem_strand] at hg
  induction hg with
  | refl => rfl
  | @tail x y hx hxy ih =>
    have hxA := strand_in_patch hA hf (mem_strand.mpr hx)
    rw [← ih]
    rcases hxy with h | ⟨-, rfl⟩
    · change y = pass σ x at h
      rw [h, hc.2, (hu x hxA).1]; simp
    · rw [show c (opp x) = !c x from hc.1 x rfl,
        show u (opp x) = !u x from (hu x hxA).2 rfl]
      simp

private theorem patch_sum_eq_parts (hA : LoopClosed σ A) {c : Flag M → Bool}
    (hc : (empty M).Valid σ c) :
    (empty M).arrowPatch lam σ A =
      ∏ S ∈ A.image ((empty M).strand σ), (empty M).part lam σ c S := by
  let T := A.image ((empty M).strand σ)
  have hm (f : Flag M) (hf : f ∈ A) : (empty M).strand σ f ∈ T := mem_image_of_mem _ hf
  have hs (S : ↥T) : S.val ∈ (empty M).strands σ ∧ S.val ⊆ A ∧ ∃ f : ↥A, f.val ∈ S.val := by
    obtain ⟨f, hf, e⟩ := mem_image.mp S.property
    rw [← e]
    exact ⟨strand_mem _ _ _, strand_in_patch hA hf, ⟨f, hf⟩, mem_strand_self⟩
  choose rep hr using fun S ↦ (hs S).2.2
  let str (f : ↥A) : ↥T := ⟨(empty M).strand σ f.val, hm _ f.property⟩
  have hstr (f : ↥A) (S : ↥T) : str f = S ↔ f.val ∈ S.val := by
    rw [← strand_eq_iff (fun _ ↦ rfl) (hs S).1, Subtype.ext_iff]
  have hch (S : Finset (Flag M)) : (empty M).choices S = univ :=
    ite_eq_left (fun _ _ ↦ rfl)
  rw [arrowPatch, ← prod_coe_sort T]
  simp only [part, hch]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← sum_filter]
  symm
  refine sum_nbij' (fun p f ↦ xor (c f.val) (p (str f)))
    (fun u S ↦ xor (u (rep S)) (c (rep S).val)) ?_ (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _, fun f hf ↦ ?_⟩
    obtain ⟨hp, ho⟩ := hA f hf
    have ep : str ⟨pass σ f, hp⟩ = str ⟨f, hf⟩ :=
      (hstr _ _).mpr (pass_mem (strand_mem _ _ _) mem_strand_self)
    have eo : str ⟨opp f, ho⟩ = str ⟨f, hf⟩ :=
      (hstr _ _).mpr (opp_mem (strand_mem _ _ _) mem_strand_self rfl)
    constructor
    · simp only [padded_mem hp, padded_mem hf, ep, hc.2]; simp
    · intro _
      change padded A _ (opp f) = !padded A _ f
      simp only [padded_mem ho, padded_mem hf, eo, show c (opp f) = !c f from hc.1 f rfl]
      simp
  · intro p _
    funext S
    simp only [(hstr _ S).mpr (hr S)]
    cases c (rep S).val <;> cases p S <;> rfl
  · intro u hu
    funext f
    have e := patch_xor hA hc (mem_filter.mp hu).2 f.property (hr (str f))
    rw [padded_mem (rep (str f)).property, padded_mem f.property] at e
    simp only [e]
    cases c f.val <;> cases u f <;> rfl
  · intro p _
    rw [← prod_fiberwise_of_maps_to hm, ← prod_coe_sort T]
    refine prod_congr rfl fun S _ ↦ ?_
    have e : A.filter (fun f ↦ (empty M).strand σ f = S.val) = S.val := by
      ext f
      rw [mem_filter, strand_eq_iff (fun _ ↦ rfl) (hs S).1]
      exact ⟨And.right, fun hf ↦ ⟨(hs S).2.1 hf, hf⟩⟩
    rw [e]
    refine prod_congr rfl fun f hf ↦ ?_
    have hfA := (hs S).2.1 hf
    simp only [padded_mem hfA, (hstr ⟨f, hfA⟩ S).mpr hf]

/-- Each empty loop in a closed patch contributes two if winding, and the loop
fugacity otherwise. The image counts each loop only once. -/
theorem arrowPatch_empty_eq_prod (hA : LoopClosed σ A) (he : Even M) :
    (empty M).arrowPatch lam σ A = ∏ S ∈ A.image ((empty M).strand σ),
      ((if (empty M).Winds σ S then 2 else 2 * cos lam : ℝ) : ℂ) := by
  have flip : ∀ x : ZMod 2, decide (x + 1 = 0) = !decide (x = 0) := by decide
  have hc : (empty M).Valid σ (fun f ↦ decide (colour he f = 0)) := by
    refine ⟨fun f _ ↦ ?_, fun f ↦ ?_⟩
    · change decide (colour he (opp f) = 0) = !decide (colour he f = 0)
      rw [colour_opp, flip]
    · simp only [colour_pass, flip]
  rw [patch_sum_eq_parts hA hc]
  refine prod_congr rfl fun S hS ↦ ?_
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  exact part_empty he hc (strand_mem _ _ _)

/-- The empty arrow sum on any closed patch has norm at least one, uniformly in
the switches, patch size and even torus size. -/
theorem one_le_norm_arrowPatch_empty (hA : LoopClosed σ A) (he : Even M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 1 ≤ ‖(empty M).arrowPatch lam σ A‖ := by
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  rw [arrowPatch_empty_eq_prod hA he, norm_prod]
  refine one_le_prod₀ fun S _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  split <;> linarith

end StatMech.Tiles.Diagram
