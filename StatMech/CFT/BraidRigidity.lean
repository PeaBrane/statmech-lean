module

public import StatMech.CFT.ConcreteBraid
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Rigidity of the charge doublets

In the sector coordinates of `Concrete.coords`, crossing has the form
`(s,u,v) ↦ (W v, J u, W⁻¹ s)`. The cube identity on the charged sector
alone determines this action up to basis changes commuting with exchange.
No positivity or unitarity assumption is needed.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.Concrete

private abbrev End := Doublet →ₗ[ℂ] Doublet

private def tr (M : End) := (M (1, 0)).1 + (M (0, 1)).2

private def det (M : End) :=
  (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2

private theorem on_vector (M : End) (x : Doublet) :
    M x = (x.1 * (M (1, 0)).1 + x.2 * (M (0, 1)).1,
      x.1 * (M (1, 0)).2 + x.2 * (M (0, 1)).2) := by
  calc
    _ = M (x.1 • (1, 0) + x.2 • (0, 1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private theorem tr_cycle (M N : End) : tr (M.comp N) = tr (N.comp M) := by
  simp only [tr, LinearMap.comp_apply]
  rw [on_vector M (N _), on_vector M (N _), on_vector N (M _), on_vector N (M _)]
  ring

private theorem det_comp (M N : End) : det (M.comp N) = det M * det N := by
  simp only [det, LinearMap.comp_apply]
  rw [on_vector M (N _), on_vector M (N _)]
  ring

private theorem invariants (W : Doublet ≃ₗ[ℂ] Doublet) (M : End) :
    let A := W.toLinearMap.comp (M.comp W.symm.toLinearMap)
    tr A = tr M ∧ det A = det M := by
  dsimp only
  constructor
  · rw [tr_cycle]
    simp [tr]
  · have h : det (W.toLinearMap.comp W.symm.toLinearMap) = 1 := by simp [det]
    rw [det_comp] at h
    rw [det_comp, det_comp, mul_left_comm, h, mul_one]

private theorem R_bijective : Function.Bijective R := by
  have h : Function.Injective R := by
    intro x y hxy
    apply Prod.ext
    · exact mul_left_cancel₀ (show spinRotation 8 ≠ 0 from Complex.exp_ne_zero _)
        (congrArg Prod.fst hxy)
    · exact mul_left_cancel₀ (show spinRotation (-1) ≠ 0 from Complex.exp_ne_zero _)
        (congrArg Prod.snd hxy)
  exact ⟨h, LinearMap.surjective_of_injective h⟩

private def reflection : Doublet ≃ₗ[ℂ] Doublet where
  toLinearMap := F
  invFun := F
  left_inv := F_involutive
  right_inv := F_involutive

theorem FR_cube (x : Doublet) : F (R (F (R (F (R x))))) = spinRotation 18 • x := by
  simpa only [F_involutive, map_smul] using congrArg F (RF_cube (F x))

private theorem same_invariants (W : Doublet ≃ₗ[ℂ] Doublet) (J : End)
    (hcube : ∀ x, W (R (J (R (W.symm (R x))))) = spinRotation 18 • x) :
    tr (R.comp (J.comp R)) = tr (R.comp (F.comp R)) ∧ det J = det F := by
  have he : W.toLinearMap.comp ((R.comp (J.comp R)).comp W.symm.toLinearMap) =
      reflection.toLinearMap.comp ((R.comp (F.comp R)).comp reflection.symm.toLinearMap) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := R_bijective.surjective y
    exact (hcube x).trans (FR_cube x).symm
  have hj := invariants W (R.comp (J.comp R))
  have hf := invariants reflection (R.comp (F.comp R))
  dsimp only at hj hf
  rw [he] at hj
  have hdet := hj.2.symm.trans hf.2
  have hn : det R ≠ 0 := by simp [det, R, spinRotation]
  simp only [det_comp, mul_right_inj' hn, mul_left_inj' hn] at hdet
  exact ⟨hj.1.symm.trans hf.1, hdet⟩

private theorem det_F : det F = -1 := by
  have h := congrArg Prod.fst (F_involutive (1, 0))
  simp [det, F] at h ⊢
  linear_combination -h

private theorem trace_involution (J : End) (hinv : Function.Involutive J)
    (hd : det J = -1) : tr J = 0 := by
  have h₁ := congrArg Prod.fst (hinv (1, 0))
  have h₂ := congrArg Prod.snd (hinv (0, 1))
  rw [on_vector J (J _)] at h₁ h₂
  unfold det at hd
  unfold tr
  apply sq_eq_zero_iff.mp
  linear_combination h₁ + h₂ + 2 * hd

private theorem trace_R (M : End) :
    tr (R.comp (M.comp R)) =
      spinRotation 8 ^ 2 * (M (1, 0)).1 + spinRotation (-1) ^ 2 * (M (0, 1)).2 := by
  simp only [tr, LinearMap.comp_apply]
  rw [on_vector M (R _), on_vector M (R _)]
  simp [R]
  ring

private theorem entries (W : Doublet ≃ₗ[ℂ] Doublet) (J : End) (hinv : Function.Involutive J)
    (hcube : ∀ x, W (R (J (R (W.symm (R x))))) = spinRotation 18 • x) :
    (J (1, 0)).1 = c ∧ (J (0, 1)).2 = -(c : ℂ) ∧
    (J (0, 1)).1 * (J (1, 0)).2 = (Real.sqrt c : ℂ) ^ 2 := by
  obtain ⟨ht, hd⟩ := same_invariants W J hcube
  have hJ := trace_involution J hinv (hd.trans det_F)
  unfold tr at hJ
  rw [trace_R, trace_R] at ht
  simp [F] at ht
  have h₀ : spinRotation 8 ^ 2 - spinRotation (-1) ^ 2 ≠ 0 := by
    rw [sub_ne_zero, spinRotation_pow, spinRotation_pow, ne_eq, spinRotation_eq_iff]
    decide
  have h₁ : (J (1, 0)).1 = c := by
    apply mul_left_cancel₀ h₀
    linear_combination ht - spinRotation (-1) ^ 2 * hJ
  have h₂ : (J (0, 1)).2 = -(c : ℂ) := by linear_combination hJ - h₁
  refine ⟨h₁, h₂, ?_⟩
  unfold det at hd
  rw [h₁, h₂] at hd
  simp [F] at hd
  simpa only [sq] using hd

private theorem sqrt_c_ne : (Real.sqrt c : ℂ) ≠ 0 := by
  have h : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hc : 0 < c := by rw [c, Real.cos_pi_div_five]; linarith
  exact_mod_cast (Real.sqrt_pos.mpr hc).ne'

private def scale (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : Doublet ≃ₗ[ℂ] Doublet where
  toFun x := (a * x.1, b * x.2)
  invFun x := (a⁻¹ * x.1, b⁻¹ * x.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' z x := by ext <;> simp [mul_left_comm]
  left_inv x := by simp [ha, hb]
  right_inv x := by simp [ha, hb]

private theorem normalize (W : Doublet ≃ₗ[ℂ] Doublet) (J : End) (hinv : Function.Involutive J)
    (hcube : ∀ x, W (R (J (R (W.symm (R x))))) = spinRotation 18 • x) :
    ∃ L : Doublet ≃ₗ[ℂ] Doublet, (∀ x, L (R x) = R (L x)) ∧ (∀ x, L (J x) = F (L x)) := by
  obtain ⟨h₁, h₂, h₃⟩ := entries W J hinv hcube
  have hb : (J (0, 1)).1 ≠ 0 :=
    left_ne_zero_of_mul (h₃ ▸ pow_ne_zero 2 sqrt_c_ne : (J (0, 1)).1 * (J (1, 0)).2 ≠ 0)
  refine ⟨scale _ _ sqrt_c_ne hb, ?_, ?_⟩
  · intro x
    apply Prod.ext <;> simp [scale, R] <;> ring
  · intro x
    rw [on_vector J x, h₁, h₂]
    apply Prod.ext <;> simp [scale, F]
    · ring
    · linear_combination x.1 * h₃

/-- The half-twist constraint on the charged sector fixes crossing up to
diagonal changes of basis, with the same change on both neutral sectors. -/
theorem rigid (W : Doublet ≃ₗ[ℂ] Doublet) (J : Doublet →ₗ[ℂ] Doublet)
    (hinv : Function.Involutive J)
    (hcube : ∀ x, W (R (J (R (W.symm (R x))))) = spinRotation 18 • x) :
    ∃ K L : Doublet ≃ₗ[ℂ] Doublet, (∀ x, K (R x) = R (K x)) ∧
      (∀ x, L (R x) = R (L x)) ∧ (∀ x, L (J x) = F (L x)) ∧ (∀ x, K (W x) = F (L x)) := by
  obtain ⟨L, hLR, hLJ⟩ := normalize W J hinv hcube
  let K := W.symm.trans (L.trans reflection)
  have hK (x : Doublet) : K x = F (L (W.symm x)) := rfl
  have hKW (x : Doublet) : K (W x) = F (L x) := by rw [hK, W.symm_apply_apply]
  refine ⟨K, L, ?_, hLR, hLJ, hKW⟩
  intro x
  have hF : Function.Injective F := Function.Involutive.injective F_involutive
  apply hF
  apply R_bijective.injective
  apply hF
  apply R_bijective.injective
  apply hF
  rw [FR_cube, hK (R x), F_involutive, ← hLR, ← hLJ, ← hLR, ← hKW, hcube, map_smul]

open scoped Matrix

/-- Simplicity of the first-exchange spectrum forces a commuting equivalence to
rescale each of the six paths separately. -/
theorem diagonal_of_commute (D : Paths ≃ₗ[ℂ] Paths) (he : ∀ x, D (first x) = first (D x)) :
    ∃ d : Paths, (∀ i, d i ≠ 0) ∧ (∀ x i, D x i = d i * x i) := by
  let M := LinearMap.toMatrix' D.toLinearMap
  have hm (x : Paths) : M *ᵥ x = D x := LinearMap.toMatrix'_mulVec _ _
  have hc := conjugate M M (fun x ↦ by rw [hm, hm, he])
  let d : Paths := fun i ↦ M i i
  have hd : M = Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact by_contra fun hn ↦ h ((exchange_conj_iff M).mp hc i j hn)
  have hx (x : Paths) (i : Fin 6) : D x i = d i * x i := by
    rw [← hm, hd, Matrix.mulVec_diagonal]
  refine ⟨d, ?_, hx⟩
  intro i hz
  obtain ⟨x, h⟩ := D.surjective (fun _ ↦ 1)
  simpa [h, hz] using hx x i

/-- Lift the two doublet changes of basis to a single diagonal equivalence in
the original exchange eigenbasis. It preserves all three charge projectors. -/
theorem rigid_paths (W : Doublet ≃ₗ[ℂ] Doublet) (J : Doublet →ₗ[ℂ] Doublet)
    (hinv : Function.Involutive J)
    (hcube : ∀ x, W (R (J (R (W.symm (R x))))) = spinRotation 18 • x)
    (G : Paths → Paths)
    (hG : ∀ x, coords (G x) = (W (coords x).2.2, J (coords x).2.1, W.symm (coords x).1)) :
    ∃ (D : Paths ≃ₗ[ℂ] Paths) (d : Paths), (∀ i, d i ≠ 0) ∧
      (∀ x i, D x i = d i * x i) ∧ (∀ x, D (first x) = first (D x)) ∧
      (∀ x, D (G x) = H (D x)) ∧ (∀ x, D (S *ᵥ x) = S *ᵥ D x) ∧
      (∀ x, D (U *ᵥ x) = U *ᵥ D x) ∧ (∀ x, D (V *ᵥ x) = V *ᵥ D x) := by
  obtain ⟨K, L, hK, hL, hLJ, hKW⟩ := rigid W J hinv hcube
  let D := (coords.trans (K.prodCongr (L.prodCongr L))).trans coords.symm
  have hD (x : Paths) :
      coords (D x) = (K (coords x).1, L (coords x).2.1, L (coords x).2.2) := by
    simp [D, LinearEquiv.prodCongr_apply]
  have he (x : Paths) : D (first x) = first (D x) := by
    apply coords.injective
    simp only [hD, coords_first, map_smul, hK, hL]
  obtain ⟨d, hn, hd⟩ := diagonal_of_commute D he
  refine ⟨D, d, hn, hd, he, ?_, ?_, ?_, ?_⟩ <;> intro x <;> apply coords.injective
  · have hLW (y : Doublet) : L (W.symm y) = F (K y) := by
      simpa only [W.apply_symm_apply, F_involutive] using (congrArg F (hKW (W.symm y))).symm
    simp only [hD, hG, coords_H, hLW, hKW, hLJ]
  · simp [hD, coords_S]
  · simp [hD, coords_U]
  · simp [hD, coords_V]

end StatMech.ThreeState.Concrete
