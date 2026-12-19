module

public import StatMech.Potts.UnitPair
public import StatMech.Potts.MeshCompactness
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Dilations of square-lattice spin limits

At a rational ratio of mesh sizes, multiplying every insertion by that ratio makes all
the rounded sites agree exactly. A single reference pair therefore controls the change
in every word. Passing to two subsequences of any common continuum limit gives rational
dilation covariance without assuming regularity or a critical exponent. Continuity away
from the diagonals then forces a single power law for all positive dilation factors.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox

private theorem cell_dilate {d : ℝ} {k l : ℕ} (h : (k + 1 : ℝ) * d = l + 1) (z : ℂ) :
    cell k (↑d * z) = cell l z := by
  simp only [cell, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_assoc, h]

private theorem bare_dilate {d : ℝ} {k l : ℕ} (h : (k + 1 : ℝ) * d = l + 1)
    {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    volumeLimit (unscaled k) n s (fun i ↦ ↑d * x i) = volumeLimit (unscaled l) n s x := by
  have hs (r : ℕ) : site k r ∘ (fun i ↦ ↑d * x i) = site l r ∘ x := by
    funext i
    exact congrArg (mark r) (cell_dilate h (x i))
  apply congrArg (limUnder atTop)
  funext r
  simp only [SpinMesh.moment, unscaled, mesh, hs]
  rfl

/-- Exact change of mesh in the infinite square lattice. -/
theorem volume_dilate {d : ℝ} {k l : ℕ} (h : (k + 1 : ℝ) * d = l + 1)
    {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    volumeLimit (normalized k) n s (fun i ↦ ↑d * x i) =
      (unitScale k / unitScale l) ^ n • volumeLimit (normalized l) n s x := by
  rw [volume_scale unitScale unitScale_pos, volume_scale unitScale unitScale_pos l,
    bare_dilate h, smul_smul, ← mul_pow, div_mul_cancel₀ _ (unitScale_pos l).ne']

private theorem volume_dilate_pair {d : ℝ} {k l : ℕ} (h : (k + 1 : ℝ) * d = l + 1) :
    Real.sqrt (volumeLimit (normalized k) 2 ![true,false] ![0,↑d]).re =
      unitScale k / unitScale l := by
  have he : ![0,(d : ℂ)] = fun i ↦ ↑d * (![0,1] : Fin 2 → ℂ) i := by
    funext i
    fin_cases i <;> simp
  rw [he, volume_dilate h, normalized_unit, Complex.smul_re, smul_eq_mul, Complex.one_re,
    mul_one, Real.sqrt_sq (div_pos (unitScale_pos k) (unitScale_pos l)).le]

/-- The index obtained by refining each lattice cell by a factor of `m` in each direction. -/
def refineMesh (m r : ℕ) : ℕ := (r + 1) * m - 1

private theorem refineMesh_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (refineMesh m) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro r
  have h : r + 1 ≤ (r + 1) * m := Nat.le_mul_of_pos_right _ hm
  change r ≤ (r + 1) * m - 1
  omega

private theorem refineMesh_cast {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (refineMesh m r : ℝ) + 1 = (r + 1 : ℝ) * m := by
  rw [refineMesh, Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) hm)]
  push_cast
  ring

private theorem ratio_mesh {d : ℚ} (hd : 0 < d) (r : ℕ) :
    (refineMesh d.den r + 1 : ℝ) * d = refineMesh d.num.toNat r + 1 := by
  have hp := Rat.num_pos.mpr hd
  have hn : 0 < d.num.toNat := by omega
  have he : (d.num.toNat : ℝ) = (d.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [refineMesh_cast d.pos, refineMesh_cast hn, Rat.cast_def, he, mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr d.pos.ne')]

variable {F : Correlations}
  (h : IteratedSpinLimit normalized (fun k ↦ volumeLimit (normalized k)) F)
include h

/-- The unit-pair ratio converges on the common refinement of any two commensurate meshes. -/
theorem rat_scale_ratio (d : ℚ) (hd : 0 < d) :
    Tendsto (fun r ↦ unitScale (refineMesh d.den r) / unitScale (refineMesh d.num.toNat r))
      atTop (𝓝 (Real.sqrt (F 2 ![true,false] ![0,(d : ℂ)]).re)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht := h.mesh ![true,false] ![0,(d : ℂ)] (Matrix.injective_pair_iff_ne.mpr hd'.symm)
  have ht' := ((Complex.continuous_re.tendsto _).comp ht).sqrt
  refine (ht'.comp (refineMesh_tendsto d.pos)).congr' (Eventually.of_forall fun r ↦ ?_)
  simpa only [Complex.ofReal_ratCast, Function.comp_apply] using!
    volume_dilate_pair (ratio_mesh hd r)

/-- Positive rational dilations act on each field by the square root of the reference
two-point function. This holds for the full hierarchy in any common scaling limit. -/
theorem rat_dilation (d : ℚ) (hd : 0 < d) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ)
    (hx : Function.Injective x) :
    F n s (fun i ↦ (d : ℂ) * x i) = Real.sqrt (F 2 ![true,false] ![0,(d : ℂ)]).re ^ n •
      F n s x := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hy : Function.Injective (fun i ↦ (d : ℂ) * x i) :=
    fun _ _ he ↦ hx (mul_left_cancel₀ hd' he)
  apply tendsto_nhds_unique ((h.mesh s _ hy).comp (refineMesh_tendsto d.pos))
  have hn : 0 < d.num.toNat := by have := Rat.num_pos.mpr hd; omega
  have ht := (h.mesh s x hx).comp (refineMesh_tendsto hn)
  refine (((rat_scale_ratio h d hd).pow n).smul ht).congr' (Eventually.of_forall fun r ↦ ?_)
  simpa only [Complex.ofReal_ratCast, Function.comp_apply] using!
    (volume_dilate (ratio_mesh hd r) s x).symm

theorem nat_dilation (d : ℕ) (hd : 0 < d) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ)
    (hx : Function.Injective x) :
    F n s (fun i ↦ (d : ℂ) * x i) = Real.sqrt (F 2 ![true,false] ![0,(d : ℂ)]).re ^ n •
      F n s x := by
  simpa only [Rat.cast_natCast] using rat_dilation h d (Nat.cast_pos.mpr hd) s x hx

omit h in
private theorem scaled_pair (z : ℂ) :
    (fun i ↦ z * (![0,1] : Fin 2 → ℂ) i) = ![0,z] := by
  funext i
  fin_cases i <;> simp

omit h in
private theorem dilate_tendsto (hc : ContinuousSpins F)
    {u : ℕ → ℚ} {d : ℝ} (hd : 0 < d) (hu : ∀ k, 0 < u k)
    (ht : Tendsto (u · : ℕ → ℝ) atTop (𝓝 d)) {n : ℕ} (s : Fin n → Bool)
    (x : Fin n → ℂ) (hx : Function.Injective x) :
    Tendsto (fun k ↦ F n s (fun i ↦ (u k : ℂ) * x i)) atTop
      (𝓝 (F n s (fun i ↦ (d : ℂ) * x i))) := by
  have hi (z : ℂ) (hz : z ≠ 0) : Function.Injective (fun i ↦ z * x i) :=
    fun _ _ he ↦ hx (mul_left_cancel₀ hz he)
  have hm := hc s _ (hi d (Complex.ofReal_ne_zero.mpr hd.ne'))
  apply hm.tendsto.comp (f := fun k i ↦ (u k : ℂ) * x i)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, ?_⟩
  · simpa only [Complex.ofReal_ratCast] using ht.ofReal.mul_const (x i)
  exact Eventually.of_forall fun k ↦ hi _ (by exact_mod_cast (hu k).ne')

/-- Off-diagonal continuity extends the dilation law to all positive scales. -/
theorem real_dilation (hc : ContinuousSpins F) (d : ℝ) (hd : 0 < d)
    {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x) :
    F n s (fun i ↦ (d : ℂ) * x i) = Real.sqrt (F 2 ![true,false] ![0,(d : ℂ)]).re ^ n •
      F n s x := by
  obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto d
  have hp (k : ℕ) : 0 < u k := Rat.cast_pos.mp (hd.trans (hu k))
  have hpair := dilate_tendsto hc hd hp ht ![true,false] ![0,1]
    (Matrix.injective_pair_iff_ne.mpr zero_ne_one)
  simp only [scaled_pair] at hpair
  apply tendsto_nhds_unique (dilate_tendsto hc hd hp ht s x hx)
  have hr := ((Complex.continuous_re.tendsto _).comp hpair).sqrt
  exact ((hr.pow n).smul_const _).congr' (Eventually.of_forall fun k ↦
    (rat_dilation h _ (hp k) s x hx).symm)

/-- Applying a dilation to its reciprocal pair rules out vanishing reference amplitudes. -/
theorem real_pair_pos (hc : ContinuousSpins F) (d : ℝ) (hd : 0 < d) :
    0 < (F 2 ![true,false] ![0,(d : ℂ)]).re := by
  have hz := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : (fun i ↦ (d : ℂ) * (![0,(d : ℂ)⁻¹] : Fin 2 → ℂ) i) = ![0,1] := by
    funext i
    fin_cases i <;> simp [hz]
  have hs := real_dilation h hc d hd ![true,false] ![0,(d : ℂ)⁻¹]
    (Matrix.injective_pair_iff_ne.mpr (inv_ne_zero hz).symm)
  by_contra! hn
  rw [he, continuum_unit h, Real.sqrt_eq_zero_of_nonpos hn] at hs
  simp at hs

theorem real_pair_mul (hc : ContinuousSpins F) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (F 2 ![true,false] ![0,((d * e : ℝ) : ℂ)]).re =
      (F 2 ![true,false] ![0,(d : ℂ)]).re * (F 2 ![true,false] ![0,(e : ℂ)]).re := by
  have hx := Matrix.injective_pair_iff_ne.mpr (Complex.ofReal_ne_zero.mpr he.ne').symm
  have hv : (fun i ↦ (d : ℂ) * (![0,(e : ℂ)] : Fin 2 → ℂ) i) = ![0,↑(d * e)] := by
    funext i
    fin_cases i <;> simp
  rw [← hv, real_dilation h hc d hd _ _ hx, Complex.smul_re, smul_eq_mul,
    Real.sq_sqrt (real_pair_pos h hc d hd).le]

/-- The signed exponent of the two-point function read off at separation `exp 1`. -/
def pairExponent (G : Correlations) : ℝ :=
  Real.log (G 2 ![true,false] ![0,↑(Real.exp 1)]).re

/-- Taking logs turns multiplicativity of the positive pair into the continuous Cauchy
equation. Thus one number determines the entire positive real axis. -/
theorem real_pair_rpow (hc : ContinuousSpins F) (d : ℝ) (hd : 0 < d) :
    (F 2 ![true,false] ![0,(d : ℂ)]).re = d ^ pairExponent F := by
  let p (t : ℝ) := (F 2 ![true,false] ![0,↑(Real.exp t)]).re
  have hp (t : ℝ) : 0 < p t := real_pair_pos h hc _ (Real.exp_pos t)
  have cp : Continuous p := by
    have cx : Continuous (fun t : ℝ ↦ (![0,↑(Real.exp t)] : Fin 2 → ℂ)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      exact Complex.continuous_ofReal.comp Real.continuous_exp
    exact Complex.continuous_re.comp ((hc ![true,false]).comp_continuous cx fun t ↦
      Matrix.injective_pair_iff_ne.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne').symm)
  let L : ℝ →+ ℝ :=
    { toFun := fun t ↦ Real.log (p t)
      map_zero' := by simp [p, continuum_unit h]
      map_add' := fun x y ↦ by
        have hp' : p (x + y) = p x * p y := by
          simpa only [p, Real.exp_add] using real_pair_mul h hc (Real.exp_pos x) (Real.exp_pos y)
        rw [hp', Real.log_mul (hp x).ne' (hp y).ne'] }
  have cL : Continuous L := cp.log fun t ↦ (hp t).ne'
  have hl : L (Real.log d) = Real.log d * L 1 := by
    simpa only [smul_eq_mul, mul_one] using map_real_smul L cL (Real.log d) 1
  change Real.log (p (Real.log d)) = Real.log d * pairExponent F at hl
  rw [Real.rpow_def_of_pos hd, ← hl, Real.exp_log (hp _)]
  simp only [p, Real.exp_log hd]

/-- The same exponent, divided by two per insertion, governs every charge word. -/
theorem dilation_rpow (hc : ContinuousSpins F) (d : ℝ) (hd : 0 < d)
    {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x) :
    F n s (fun i ↦ (d : ℂ) * x i) = (d ^ (pairExponent F / 2)) ^ n • F n s x := by
  rw [real_dilation h hc d hd s x hx, real_pair_rpow h hc d hd, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hd.le, mul_one_div]

/-- The exponent measures the limiting ratio of actual free connection probabilities. -/
theorem pair_ratio_tendsto (hc : ContinuousSpins F) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k ↦ unitPair (refineMesh m k) / unitPair k) atTop
      (𝓝 ((m : ℝ) ^ pairExponent F)) := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← real_pair_rpow h hc m hp]
  have ht := h.mesh ![true,false] ![0,((m : ℝ) : ℂ)]
    (Matrix.injective_pair_iff_ne.mpr (Complex.ofReal_ne_zero.mpr hp.ne').symm)
  refine ((Complex.continuous_re.tendsto _).comp ht).congr' (Eventually.of_forall fun k ↦ ?_)
  have hr : (k + 1 : ℝ) * m = refineMesh m k + 1 := (refineMesh_cast hm k).symm
  have he : ![0,((m : ℝ) : ℂ)] = fun i ↦ ((m : ℝ) : ℂ) * (![0,1] : Fin 2 → ℂ) i :=
    (scaled_pair _).symm
  simp only [Function.comp_apply, he, volume_dilate hr, normalized_unit, Complex.smul_re,
    smul_eq_mul, Complex.one_re, mul_one, div_pow, unitScale_sq, inv_div_inv]

/-- One doubling ratio identifies the exponent for all words and all dilation factors. -/
theorem pairExponent_eq (hc : ContinuousSpins F) {a : ℝ}
    (ha : Tendsto (fun k ↦ unitPair (refineMesh 2 k) / unitPair k) atTop (𝓝 ((2 : ℝ) ^ a))) :
    pairExponent F = a := by
  apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective
  exact tendsto_nhds_unique (by simpa using pair_ratio_tendsto h hc 2 (by decide)) ha

/-- A positive exponent would force the bounded bare probabilities to grow geometrically. -/
theorem pairExponent_nonpos (hc : ContinuousSpins F) : pairExponent F ≤ 0 := by
  by_contra! hp
  have hg : 1 < (2 : ℝ) ^ pairExponent F := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  obtain ⟨b, hb, hb'⟩ := exists_between hg
  have hb0 : 0 < b := zero_lt_one.trans hb
  have ht := pair_ratio_tendsto h hc 2 (by decide)
  norm_num only [Nat.cast_ofNat] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hb'))
  let S := unitPair '' Set.Ici N
  have hB : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact unitPair_le_one k
  have hN' : unitPair N ∈ S := ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hpos := (unitPair_pos N).trans_le (le_csSup hB hN')
  apply (div_lt_self hpos hb).not_ge
  apply csSup_le ⟨_, hN'⟩
  rintro _ ⟨k, hk, rfl⟩
  have hk' : N ≤ refineMesh 2 k := by
    change N ≤ k at hk
    unfold refineMesh
    omega
  rw [le_div_iff₀ hb0, mul_comm]
  exact ((lt_div_iff₀ (unitPair_pos k)).mp (hN k hk)).le.trans
    (le_csSup hB ⟨_, hk', rfl⟩)

/-- A single lattice doubling estimate suffices for the Potts dilation exponent at every order. -/
theorem potts_dilation (hc : ContinuousSpins F)
    (ha : Tendsto (fun k ↦ unitPair (refineMesh 2 k) / unitPair k) atTop
      (𝓝 ((2 : ℝ) ^ ((-4 : ℝ) / 15)))) (d : ℝ) (hd : 0 < d)
    {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x) :
    F n s (fun i ↦ (d : ℂ) * x i) = (d ^ ((-2 : ℝ) / 15)) ^ n • F n s x := by
  rw [dilation_rpow h hc d hd s x hx, pairExponent_eq h hc ha,
    show (-4 : ℝ) / 15 / 2 = -2 / 15 by norm_num]

end StatMech.ThreeState.SquareBox
