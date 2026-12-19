module

public import StatMech.Potts.SquareBox

/-!
# Unit-separation normalization of square-lattice Potts spins

The infinite-volume connection probability between 0 and 1 fixes a unique positive field
factor at every mesh. It is used for all words, independently of the number of insertions
and the choice of volume. The normalization commutes with the infinite-volume limit.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox

abbrev unscaled := mesh (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

/-- Opposite-charge correlation at Euclidean separation one before field normalization. -/
def unitPair (k : ℕ) : ℝ :=
  (volumeLimit (unscaled k) 2 ![true,false] ![0,1]).re

/-- The reference value is a free FK connectivity probability. -/
theorem unitPair_tendsto (k : ℕ) :
    Tendsto (fun r ↦ (unscaled k r).event 2 ((unscaled k r).linked 0 1))
      atTop (𝓝 (unitPair k)) := by
  have ht := SpinLimit.balanced (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).spinLimit
    ![true,false] (Matrix.injective_pair_iff_ne.mpr (zero_ne_one : (0 : ℂ) ≠ 1))
  have hs : (![true,false] : Fin 2 → Bool) 0 ≠ ![true,false] 1 := by decide
  simp only [fun r ↦ (unscaled k r).pair _ ![0,1] hs] at ht
  exact ht

theorem unitPair_pos (k : ℕ) : 0 < unitPair k := by
  apply (volume_pos_iff (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k ![true,false] ![0,1]).mpr
  rw [Fin.sum_univ_two]
  decide

theorem unitPair_le_one (k : ℕ) : unitPair k ≤ 1 := by
  apply le_of_tendsto' ((nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).tendsto_re
    ![true,false] ![0,1])
  intro r
  exact ((unscaled k r).moment_re_le ![true,false] ![0,1]).trans (one_pow 2).le

/-- The same positive factor is used at every insertion. -/
def unitScale (k : ℕ) : ℝ := (Real.sqrt (unitPair k))⁻¹

theorem unitScale_pos (k : ℕ) : 0 < unitScale k :=
  inv_pos.mpr (Real.sqrt_pos.mpr (unitPair_pos k))

theorem unitScale_sq (k : ℕ) : unitScale k ^ 2 = (unitPair k)⁻¹ := by
  rw [unitScale, inv_pow, Real.sq_sqrt (unitPair_pos k).le]

abbrev normalized := mesh unitScale unitScale_pos

variable (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)

theorem volume_scale (k : ℕ) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    volumeLimit (mesh a ha k) n s x = (a k ^ n) • volumeLimit (unscaled k) n s x := by
  apply tendsto_nhds_unique ((nested a ha k).tendsto s x)
  have ht := (nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).tendsto s x
  refine (ht.const_smul (a k ^ n)).congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [SpinMesh.moment, mesh, one_pow, one_smul]
  rfl

theorem volume_unit_re (k : ℕ) :
    (volumeLimit (mesh a ha k) 2 ![true,false] ![0,1]).re = a k ^ 2 * unitPair k := by
  rw [volume_scale, Complex.smul_re, smul_eq_mul]
  rfl

/-- Normalization is exact at fixed mesh, before taking any continuum limit. -/
theorem normalized_unit (k : ℕ) :
    volumeLimit (normalized k) 2 ![true,false] ![0,1] = 1 := by
  rw [← (nested unitScale unitScale_pos k).real, volume_unit_re, unitScale_sq,
    inv_mul_cancel₀ (unitPair_pos k).ne', Complex.ofReal_one]

/-- No other positive field factor gives the same reference amplitude. -/
theorem unitScale_unique (k : ℕ)
    (h : volumeLimit (mesh a ha k) 2 ![true,false] ![0,1] = 1) :
    a k = unitScale k := by
  have hs : a k ^ 2 * unitPair k = unitScale k ^ 2 * unitPair k := by
    rw [← volume_unit_re a ha, ← volume_unit_re unitScale unitScale_pos, h, normalized_unit]
  have he := mul_right_cancel₀ (unitPair_pos k).ne' hs
  simpa only [Real.sqrt_sq (ha k).le, Real.sqrt_sq (unitScale_pos k).le] using
    congrArg Real.sqrt he

/-- All words are ratios of unscaled correlations with the unit pair as reference. -/
theorem normalized_ratio (k : ℕ) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    volumeLimit (normalized k) n s x =
      volumeLimit (unscaled k) n s x / (Real.sqrt (unitPair k) : ℂ) ^ n := by
  rw [volume_scale unitScale unitScale_pos, unitScale, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, div_eq_mul_inv, mul_comm]

variable {F : Correlations}

/-- Normalize a spin hierarchy by its opposite-charge amplitude at 0 and 1. -/
def normalize (G : Correlations) : Correlations := fun n s x ↦
  ((Real.sqrt (G 2 ![true,false] ![0,1]).re)⁻¹ ^ n) • G n s x

/-- Starting from any positive field factor yields the same normalized moments. -/
theorem normalize_volume (k : ℕ) :
    normalize (volumeLimit (mesh a ha k)) = volumeLimit (normalized k) := by
  funext n s x
  rw [normalize, volume_unit_re, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha k).le,
    volume_scale a ha, volume_scale unitScale unitScale_pos, smul_smul, ← mul_pow,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ha k).ne', mul_one, unitScale]

/-- A continuum limit with nonzero reference amplitude automatically transfers to
the canonically normalized boxes, even if the original field factors vary with the mesh. -/
theorem normalize_limit
    (h : IteratedSpinLimit (mesh a ha) (fun k ↦ volumeLimit (mesh a ha k)) F)
    (hp : 0 < (F 2 ![true,false] ![0,1]).re) :
    IteratedSpinLimit normalized (fun k ↦ volumeLimit (normalized k)) (normalize F) := by
  apply IteratedSpinLimit.of_nested (nested unitScale unitScale_pos)
  intro n s x hx
  have ht := (Complex.continuous_re.tendsto _).comp
    (h.mesh ![true,false] ![0,1] (Matrix.injective_pair_iff_ne.mpr zero_ne_one))
  have hs := ht.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne'
  refine ((hs.pow n).smul (h.mesh s x hx)).congr' (Eventually.of_forall fun k ↦ ?_)
  exact congrFun (congrFun (congrFun (normalize_volume a ha k) n) s) x

/-- The reference amplitude of any continuum limit of the normalized boxes is automatic. -/
theorem continuum_unit
    (h : IteratedSpinLimit normalized (fun k ↦ volumeLimit (normalized k)) F) :
    F 2 ![true,false] ![0,1] = 1 := by
  apply tendsto_nhds_unique (h.mesh ![true,false] ![0,1]
    (Matrix.injective_pair_iff_ne.mpr zero_ne_one))
  simp only [normalized_unit]
  exact tendsto_const_nhds

end StatMech.ThreeState.SquareBox
