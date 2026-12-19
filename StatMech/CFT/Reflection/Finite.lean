module

public import StatMech.CFT.Reflection.Words
public import StatMech.Potts.RowReflection

/-!
# Reflection positivity for the finite spin Gram matrix

The quadratic form is one row-reflected expectation for a weighted sum of upper words.
The identity holds even when snapping identifies several marks or a mark is outside the box.
-/
@[expose] public section
noncomputable section
open scoped ComplexOrder ComplexConjugate
namespace StatMech.ThreeState.OS
open Classical SquareBox SpinExhaustion

private theorem mark_mirror (r : ℕ) (p : ℤ × ℤ) :
    mark r (mirror p) = flip r (mark r p) := by
  have h : mirror p ∈ box r ↔ p ∈ box r := by
    simp only [box, Finset.mem_product, Finset.mem_Icc, mirror]
    omega
  apply Subtype.ext
  by_cases hp : p ∈ box r
  · simp only [mark, dite_eq_left hp, dite_eq_left (h.mpr hp), flip_val]
    rfl
  · simp [mark, hp, mt h.mp hp]

private theorem site_upper (k r : ℕ) (z : ℂ) (hz : 0 < z.im) :
    0 ≤ (site k r z).val.2 := by
  unfold site mark
  split
  · exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) hz.le)
  · exact le_rfl

private def observable (k r : ℕ) (X : UpperWord) (σ : Vertex r → ZMod 3) : ℂ :=
  ↑(unitScale k ^ X.n) * spinWord ZMod.stdAddChar (site k r ∘ X.x) (clock ∘ X.s) σ

private theorem observable_upper (k r : ℕ) (X : UpperWord) (σ τ : Vertex r → ZMod 3)
    (h : ∀ x : Vertex r, 0 ≤ x.val.2 → σ x = τ x) :
    observable k r X σ = observable k r X τ := by
  unfold observable spinWord
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, h _ (site_upper k r _ (X.upper i))]

private theorem split_word (k r : ℕ) (X Y : UpperWord) (σ : Vertex r → ZMod 3) :
    spinWord ZMod.stdAddChar (site k r ∘ (squarePoint k ∘ latticeSites k X Y))
      (clock ∘ signs X Y) σ =
      conj (spinWord ZMod.stdAddChar (site k r ∘ X.x) (clock ∘ X.s) (σ ∘ flip r)) *
      spinWord ZMod.stdAddChar (site k r ∘ Y.x) (clock ∘ Y.s) σ := by
  have h (b : Bool) : clock (!b) = -clock b := by cases b <;> simp [clock]
  unfold spinWord
  rw [Fin.prod_univ_add, map_prod]
  simp only [signs, latticeSites, Function.comp_apply, site, cell_point, Fin.append_left,
    Fin.append_right, h, mul_neg, AddChar.map_neg_eq_conj, mark_mirror]
  congr 1
  exact Equiv.prod_comp Fin.revPerm fun i ↦
    conj (ZMod.stdAddChar (σ (flip r (mark r (cell k (X.x i)))) * clock (X.s i)))

local instance {r : ℕ} : DecidableEq (Vertex r) := fun _ _ ↦ Classical.propDecidable _

private abbrev law (r : ℕ) :=
  (net r).potts (fun _ ↦ Real.sqrt 3) (fun _ ↦ Real.sqrt_nonneg _) (ZMod 3)

private theorem boxGram_eq (k r : ℕ) (X Y : UpperWord) :
    boxGram k r X Y = (law r).expect (fun σ ↦
      conj (observable k r X (σ ∘ flip r)) * observable k r Y σ) := by
  change (unitScale k ^ (X.n + Y.n) : ℝ) • (law r).expect
    (spinWord ZMod.stdAddChar (site k r ∘ (squarePoint k ∘ latticeSites k X Y))
      (clock ∘ signs X Y)) = _
  rw [← Weight.expect_smul]
  apply congrArg (law r).expect
  funext σ
  rw [split_word, Complex.real_smul, pow_add, Complex.ofReal_mul, observable, observable,
    map_mul, Complex.conj_ofReal]
  ring

private theorem expect_sum {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (μ : Weight Ω) (f : ι → Ω → ℂ) :
    μ.expect (fun σ ↦ ∑ i, f i σ) = ∑ i, μ.expect (f i) := by
  simp only [Weight.expect, Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem expect_mul {Ω : Type} [Fintype Ω]
    (μ : Weight Ω) (c : ℂ) (f : Ω → ℂ) :
    μ.expect (fun σ ↦ c * f σ) = c * μ.expect f := by
  simp only [Weight.expect, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Each free square has a positive reflected kernel at every mesh. -/
theorem boxGram_positive (k r : ℕ) : PositiveKernel (boxGram k r) := by
  intro ι _ w c
  let f (σ : Vertex r → ZMod 3) := ∑ i, c i * observable k r (w i) σ
  have h : 0 ≤ (law r).expect (fun σ ↦ conj (f (σ ∘ flip r)) * f σ) := by
    apply row_positive
    intro σ τ he
    exact Finset.sum_congr rfl fun i _ ↦ by rw [observable_upper k r (w i) σ τ he]
  simp_rw [boxGram_eq, ← expect_mul, ← expect_sum]
  refine h.trans_eq ?_
  apply congrArg (law r).expect
  funext σ
  unfold f
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

end StatMech.ThreeState.OS
