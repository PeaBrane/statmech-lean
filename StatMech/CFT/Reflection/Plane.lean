module

public import StatMech.CFT.Reflection.Words

/-!
# Reflection positivity through the two lattice limits

Each fixed mesh uses an exact reflection across the central row. Volume convergence
allows repeated sites. The mesh limit needs separation only in the plane, where the
two halves have strictly opposite signs of the imaginary part.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace StatMech.ThreeState.OS
open SquareBox SpinExhaustion

theorem points_injective (X Y : UpperWord) : Function.Injective (points X Y) := by
  refine Fin.append_injective_iff.mpr ⟨?_, Y.inj, ?_⟩
  · exact (conj : ℂ →+* ℂ).injective.comp (X.inj.comp Fin.rev_injective)
  intro i j h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  exact (lt_trans (neg_neg_of_pos (X.upper i.rev)) (Y.upper j)).ne hi

private theorem mirror_point (k : ℕ) (p : ℤ × ℤ) :
    squarePoint k (mirror p) = conj (squarePoint k p) := by
  simp [squarePoint, mirror, neg_div]

theorem latticeSites_tendsto (X Y : UpperWord) :
    Tendsto (fun k ↦ squarePoint k ∘ latticeSites k X Y) atTop (𝓝 (points X Y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, points, latticeSites, Fin.append_left, mirror_point]
    exact (Complex.continuous_conj.tendsto _).comp (squareSnap_tendsto (X.x j.rev))
  | right j =>
    simp only [Function.comp_apply, points, latticeSites, Fin.append_right]
    exact squareSnap_tendsto (Y.x j)

private theorem positive_of_tendsto {X : Type} {K : ℕ → X → X → ℂ} {G : X → X → ℂ}
    (h : ∀ n, PositiveKernel (K n))
    (ht : ∀ x y, Tendsto (fun n ↦ K n x y) atTop (𝓝 (G x y))) : PositiveKernel G := by
  intro ι _ w c
  exact ge_of_tendsto
    (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      (ht (w i) (w j)).const_mul (conj (c i) * c j))
    (Eventually.of_forall fun n ↦ h n ι w c)

/-- Positivity for all finite families of upper words, including the empty word. -/
theorem gram_positive_of_box (A : SquareBox.ArmInput)
    (h : ∀ k r, PositiveKernel (boxGram k r)) : PositiveKernel (gram A.F) := by
  let K (k : ℕ) (X Y : UpperWord) :=
    volumeLimit (SquareBox.normalized k) (X.n + Y.n) (signs X Y)
      (squarePoint k ∘ latticeSites k X Y)
  apply positive_of_tendsto (K := K)
  · intro k
    exact positive_of_tendsto (h k) fun X Y ↦
      (nested unitScale unitScale_pos k).tendsto (signs X Y) (squarePoint k ∘ latticeSites k X Y)
  intro X Y
  exact A.normalized_point (signs X Y) (points X Y) (points_injective X Y) id tendsto_id
    (fun k ↦ latticeSites k X Y) (latticeSites_tendsto X Y)

end StatMech.ThreeState.OS
