module

public import StatMech.CFT.Reflection.WordMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical translations at fixed mesh

A reflected word shifted up by m rows has squared norm equal to the mixed Gram
entry at heights 0 and 2m. Positivity on their difference controls this entry by
the average of the two diagonal values. The fixed-mesh bound on moments makes
the supremum over all shifts finite, so it is attained at the unshifted word.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexOrder ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open SquareBox SpinExhaustion

/-- The reflected Gram kernel after the free-volume limit at one mesh. -/
def meshKernel (k : ℕ) (X Y : UpperWord) : ℂ :=
  volumeLimit (SquareBox.normalized k) (X.n + Y.n) (signs X Y)
    (squarePoint k ∘ latticeSites k X Y)

theorem meshKernel_positive (k : ℕ) : PositiveKernel (meshKernel k) := by
  intro ι _ w c
  have ht (X Y : UpperWord) :
      Tendsto (fun r ↦ boxGram k r X Y) atTop (𝓝 (meshKernel k X Y)) :=
    (nested unitScale unitScale_pos k).tendsto (signs X Y) (squarePoint k ∘ latticeSites k X Y)
  exact ge_of_tendsto
    (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      (ht (w i) (w j)).const_mul (conj (c i) * c j))
    (Eventually.of_forall fun r ↦ boxGram_positive k r ι w c)

private theorem squarePoint_add (k : ℕ) (p q : ℤ × ℤ) :
    squarePoint k (p + q) = squarePoint k p + squarePoint k q := by
  simp only [squarePoint, Prod.fst_add, Prod.snd_add, Int.cast_add, add_div, Complex.ofReal_add]
  ring

variable {n : ℕ}

private def raiseSites (k : ℕ) (x : UpperSites n) (m : ℕ) : UpperSites n :=
  ⟨fun i ↦ x.val i + squarePoint k (0, m),
    fun _ _ he ↦ x.property.1 (add_right_cancel he), fun i ↦ by
      rw [Complex.add_im]
      apply add_pos_of_pos_of_nonneg (x.property.2 i)
      simp only [squarePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add]
      positivity⟩

private theorem raise_cell (k : ℕ) (x : UpperSites n) (m : ℕ) (i : Fin n) :
    cell k ((raiseSites k x m).val i) = cell k (x.val i) + (0, (m : ℤ)) :=
  cell_translate k _ _

private theorem height_midpoint (k : ℕ) (s : Fin n → Bool) (x y : UpperSites n) (m : ℕ)
    (he : ∀ i, cell k (y.val i) = cell k (x.val i) + (0, (m : ℤ))) :
    meshKernel k (upperWord s x) (upperWord s (raiseSites k y m)) =
      meshKernel k (upperWord s y) (upperWord s y) := by
  let X := upperWord s x
  let Y := upperWord s y
  let Z := upperWord s (raiseSites k y m)
  have hl (i : Fin (n + n)) : latticeSites k X Z i = latticeSites k Y Y i + (0, (m : ℤ)) := by
    cases i using Fin.addCases with
    | left j =>
      simp [latticeSites, X, Y, Z, upperWord, he, mirror]
    | right j =>
      simp only [latticeSites, X, Y, Z, upperWord, Fin.append_right, Function.comp_apply]
      exact raise_cell k y m j
  have h : squarePoint k ∘ latticeSites k X Z =
      fun i ↦ squarePoint k (latticeSites k Y Y i) + squarePoint k (0, (m : ℤ)) := by
    funext i
    exact (congrArg (squarePoint k) (hl i)).trans (squarePoint_add k _ _)
  change meshKernel k X Z = meshKernel k Y Y
  rw [meshKernel, h]
  exact volume_translate unitScale unitScale_pos k (signs Y Y) (squarePoint k ∘ latticeSites k Y Y)
    (0, (m : ℤ))

private theorem midpoint_le (k : ℕ) (X Z : UpperWord) :
    2 * (meshKernel k X Z).re ≤ (meshKernel k X X).re + (meshKernel k Z Z).re := by
  let G := (meshKernel_positive k).realize
  have h := sq_nonneg ‖G.vec X - G.vec Z‖
  rw [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    G.inner, G.inner, G.inner, RCLike.re_to_complex, RCLike.re_to_complex,
    RCLike.re_to_complex] at h
  linarith

/-- Raising a word by any whole number of rows cannot increase its reflected norm.
Only the lattice cells must agree after translation. -/
theorem mesh_shift_le (k : ℕ) {n : ℕ} (s : Fin n → Bool) (x y : UpperSites n) (m : ℕ)
    (he : ∀ i, cell k (y.val i) = cell k (x.val i) + (0, (m : ℤ))) :
    (meshKernel k (upperWord s y) (upperWord s y)).re ≤
      (meshKernel k (upperWord s x) (upperWord s x)).re := by
  let D (z : UpperSites n) := (meshKernel k (upperWord s z) (upperWord s z)).re
  let S : Set ℝ := {d | ∃ (z : UpperSites n) (t : ℕ),
    (∀ i, cell k (z.val i) = cell k (x.val i) + (0, (t : ℤ))) ∧ D z = d}
  have hy : D y ∈ S := ⟨y, m, he, rfl⟩
  have hb : BddAbove S := by
    refine ⟨unitScale k ^ (n+n), ?_⟩
    rintro _ ⟨z, _, _, rfl⟩
    let Z := upperWord s z
    exact le_of_tendsto' ((nested unitScale unitScale_pos k).tendsto_re
      (signs Z Z) (squarePoint k ∘ latticeSites k Z Z)) fun r ↦
        (SquareBox.normalized k r).moment_re_le _ _
  have hsup : sSup S ≤ (D x + sSup S) / 2 := by
    refine csSup_le ⟨_, hy⟩ ?_
    rintro _ ⟨z, t, hz, rfl⟩
    have hz' : D (raiseSites k z t) ∈ S := by
      refine ⟨_, t+t, ?_, rfl⟩
      intro i
      rw [raise_cell, hz i, add_assoc]
      simp
    have h := midpoint_le k (upperWord s x) (upperWord s (raiseSites k z t))
    rw [height_midpoint k s x z t hz] at h
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr
      (h.trans (add_le_add_right (le_csSup hb hz') _))
  exact (le_csSup hb hy).trans (by linarith)

private theorem shifted_limit (A : ArmInput) (s : Fin n → Bool) (x y : UpperSites n)
    (m : ℕ → ℕ) (t : ℝ) (he : ∀ i, y.val i = liftUp t (x.val i))
    (hm : Tendsto (fun k ↦ squarePoint k (0, (m k : ℤ))) atTop (𝓝 (t * Complex.I))) :
    Tendsto (fun k ↦ let Y := upperWord s (raiseSites k x (m k)); meshKernel k Y Y)
      atTop (𝓝 (gram A.F (upperWord s y) (upperWord s y))) := by
  let Y k := upperWord s (raiseSites k x (m k))
  let Z := upperWord s y
  have ht (i : Fin n) : Tendsto (fun k ↦ squarePoint k (cell k ((Y k).x i)))
      atTop (𝓝 (y.val i)) := by
    rw [he i, liftUp]
    refine ((squareSnap_tendsto (x.val i)).add hm).congr ?_
    intro k
    exact (squarePoint_add k (cell k (x.val i)) (0, (m k : ℤ))).symm.trans
      (congrArg (squarePoint k) (raise_cell k x (m k) i).symm)
  apply A.normalized_point (signs Z Z) (points Z Z) (points_injective Z Z)
    id tendsto_id (fun k ↦ latticeSites k (Y k) (Y k))
  change Tendsto (fun k ↦ squarePoint k ∘
    Fin.append (fun i : Fin n ↦ mirror (cell k ((Y k).x i.rev)))
      (cell k ∘ (Y k).x)) atTop
      (𝓝 (Fin.append (fun i : Fin n ↦ conj (y.val i.rev)) y.val))
  apply tendsto_pi_nhds.mpr
  intro i
  have hmirror (k : ℕ) (p : ℤ × ℤ) : squarePoint k (mirror p) = conj (squarePoint k p) := by
    simp [mirror, squarePoint, neg_div]
  cases i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, Fin.append_left, hmirror]
    exact (Complex.continuous_conj.tendsto _).comp (ht j.rev)
  | right j =>
    simp only [Function.comp_apply, Fin.append_right]
    exact ht j

/-- Move all sites by the same integer number of lattice rows before passing to
the plane. The bound on absolute moments is only used at fixed mesh. -/
theorem liftUp_bound (A : ArmInput) (G : GramSpace (gram A.F)) (t : ℝ) (ht : 0 < t) :
    WordBound A G (liftUp t) (fun _ ↦ 1) := by
  intro n s x y he
  let m (k : ℕ) := (⌊(k + 1 : ℝ) * t⌋ : ℤ).toNat
  have hm : Tendsto (fun k ↦ squarePoint k (0, (m k : ℤ))) atTop (𝓝 (t * Complex.I)) := by
    refine (squareSnap_tendsto (t * Complex.I)).congr ?_
    intro k
    simp [squareSnap, m, Int.toNat_of_nonneg (Int.floor_nonneg.mpr
      (show 0 ≤ (k + 1 : ℝ) * t by positivity))]
  let X := upperWord s x
  have hX : Tendsto (fun k ↦ meshKernel k X X) atTop (𝓝 (gram A.F X X)) :=
    A.normalized_point (signs X X) (points X X) (points_injective X X) id tendsto_id
      (fun k ↦ latticeSites k X X) (latticeSites_tendsto X X)
  have hY := shifted_limit A s x y m t he hm
  simp only [Real.one_rpow, Finset.prod_const_one, one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    G.inner, G.inner, RCLike.re_to_complex, RCLike.re_to_complex]
  exact le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp hY)
    ((Complex.continuous_re.tendsto _).comp hX) (.of_forall fun k ↦
      mesh_shift_le k s x (raiseSites k x (m k)) (m k) (raise_cell k x (m k)))

end StatMech.ThreeState.OS
