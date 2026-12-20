module

public import StatMech.CFT.Reflection.Plane

/-!
# Cross-product bounds for reflected words

The threshold on the box radius may depend on the mesh. Taking the volume limit
first preserves this quantifier order and avoids division by vanishing entries.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState.OS
open SquareBox SpinExhaustion

/-- Each reflected moment has nonnegative real part, including off-diagonal entries. -/
theorem gram_re_nonneg (A : SquareBox.ArmInput) (X Y : UpperWord) : 0 ≤ (gram A.F X Y).re := by
  obtain ⟨_, h⟩ := A.finite
  exact h.nonneg (signs X Y) (points_injective X Y)

/-- An eventual cross-product bound in finite boxes passes to the plane with the same constant. -/
theorem gram_cross_of_box (A : SquareBox.ArmInput) (X Y U V : UpperWord) (c : ℝ)
    (h : ∀ᶠ k in atTop, ∀ᶠ R in atTop,
      (boxGram k R X Y).re * (boxGram k R U V).re ≤
        c * ((boxGram k R X V).re * (boxGram k R U Y).re)) :
    (gram A.F X Y).re * (gram A.F U V).re ≤ c * ((gram A.F X V).re * (gram A.F U Y).re) := by
  let K (k : ℕ) (P Q : UpperWord) :=
    (volumeLimit (SquareBox.normalized k) (P.n + Q.n) (signs P Q)
      (squarePoint k ∘ latticeSites k P Q)).re
  have mesh (P Q : UpperWord) : Tendsto (fun k ↦ K k P Q) atTop (𝓝 (gram A.F P Q).re) :=
    (Complex.continuous_re.tendsto _).comp
      (A.normalized_point (signs P Q) (points P Q) (points_injective P Q) id tendsto_id
        (fun k ↦ latticeSites k P Q) (latticeSites_tendsto P Q))
  refine le_of_tendsto_of_tendsto ((mesh X Y).mul (mesh U V))
    (((mesh X V).mul (mesh U Y)).const_mul c) ?_
  filter_upwards [h] with k hk
  have vol (P Q : UpperWord) : Tendsto (fun R ↦ (boxGram k R P Q).re) atTop (𝓝 (K k P Q)) :=
    (nested unitScale unitScale_pos k).tendsto_re (signs P Q) (squarePoint k ∘ latticeSites k P Q)
  exact le_of_tendsto_of_tendsto ((vol X Y).mul (vol U V))
    (((vol X V).mul (vol U Y)).const_mul c) hk

end StatMech.ThreeState.OS
