module

public import StatMech.CFT.Connection
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FinCases

/-!
# Reconstructing the six-mode pairing on the overlap

Independence on a connected domain implies independence in each punctured
germ. After translating such a germ to zero, a single linear factor lets us
use the same polarization argument as for the collision charts.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Matrix
namespace StatMech.ThreeState.FourSpin
open Channel

theorem modes_analytic (i : Fin 6) :
    AnalyticOnNhd ℂ (fun z ↦ modes z i) lens := by
  intro z hz
  have h (q : Channel) := analytic_chart q hz.1 hz.2
  have hv := altVacuum_analytic hz.1 hz.2
  have he := altEnergy_analytic hz.1 hz.2
  fin_cases i
  · exact (hv.fun_add (h vacuum)).div_const
  · exact analyticAt_const.fun_mul (hv.fun_sub (h vacuum))
  · exact (he.fun_add (h energy)).div_const
  · exact (analyticAt_const.fun_mul (he.fun_sub (h energy))).div_const
  · exact h spin
  · exact h parafermion

/-- One complex neighborhood of physical diagonal values determines the
matrix, without any Hermiticity or positivity requirement. -/
theorem analytic_pairing_injective_of_germ {ι : Type*} [Fintype ι]
    {S : Set ℂ} (hs : IsPreconnected S) {c : ℂ} (hc : c ∈ S) {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (fun z ↦ f z i) S)
    (hi : ∀ v : ι → ℂ, (∀ z ∈ S, ∑ i, v i * f z i = 0) → ∀ i, v i = 0)
    (M N : Matrix ι ι ℂ)
    (he : ∀ᶠ z in 𝓝 c, star (f z) ⬝ᵥ (M *ᵥ f z) = star (f z) ⬝ᵥ (N *ᵥ f z)) : M = N := by
  have ht : Tendsto (fun z : ℂ ↦ z + c) (𝓝 (0 : ℂ)) (𝓝 c) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 0)).add_const c
  have hp : Tendsto (fun z : ℂ ↦ z + c) (𝓝[≠] (0 : ℂ)) (𝓝[≠] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz
  have hind (v : ι → ℂ) (hv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∑ i, v i * f (z + c) i = 0) :
      ∀ i, v i = 0 := by
    have ha : AnalyticOnNhd ℂ (fun z ↦ ∑ i, v i * f z i) S :=
      fun z hz ↦ univ.analyticAt_fun_sum fun i _ ↦ analyticAt_const.mul (hf i z hz)
    apply hi
    exact ha.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const (v := 0))
      hs hc (hp.frequently hv.frequently)
  have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ∑ i, ∑ j, star (f (z + c) i) * (M - N) i j * f (z + c) j = 0 := by
    filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually he] with z h
    simpa only [Matrix.mulVec, dotProduct, Pi.star_apply, mul_sum, Matrix.sub_apply, mul_sub,
      sub_mul, sum_sub_distrib, mul_assoc] using sub_eq_zero.mpr h
  have heq := independent_pairings_of_clearing (f := fun i z ↦ f (z + c) i)
    id (by filter_upwards [self_mem_nhdsWithin] with z hz using hz) (by
      intro i
      exact ⟨fun z ↦ z * f (z + c) i, analyticAt_id.fun_mul
        ((hf i c hc).comp_of_eq (analyticAt_id.fun_add analyticAt_const) (by simp)),
        by simp, Eventually.of_forall fun _ ↦ rfl⟩) hind (M - N) hz
  exact Matrix.ext fun i j ↦ sub_eq_zero.mp (heq i j)

private theorem lens_half : (1/2 : ℂ) ∈ lens := by
  rw [lens, Set.mem_ofPred_eq, show (1 : ℂ) - 1/2 = 1/2 by ring]
  norm_num [norm_div]

theorem lens_pairing_injective (M N : Pairing)
    (he : ∀ z ∈ lens, star (modes z) ⬝ᵥ (M *ᵥ modes z) =
      star (modes z) ⬝ᵥ (N *ᵥ modes z)) : M = N :=
  analytic_pairing_injective_of_germ lens_connected lens_half modes_analytic
    modes_realize.independent M N (by
      filter_upwards [lens_open.mem_nhds lens_half] with z hz using he z hz)


/-- Normalizations can vary by channel. The physical quadratic forms determine
the two matrices in the common leading-coefficient-one basis. -/
theorem lens_pairing_change (d e : Paths) (M N : Pairing)
    (he : ∀ z ∈ lens, star (d * modes z) ⬝ᵥ (M *ᵥ (d * modes z)) =
      star (e * modes z) ⬝ᵥ (N *ᵥ (e * modes z))) :
    star (Matrix.diagonal d) * M * Matrix.diagonal d =
      star (Matrix.diagonal e) * N * Matrix.diagonal e := by
  have h (v a : Paths) (P : Pairing) :
      star v ⬝ᵥ ((star (Matrix.diagonal a) * P * Matrix.diagonal a) *ᵥ v) =
      star (a * v) ⬝ᵥ (P *ᵥ (a * v)) := by
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.mul_apply, star_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  apply lens_pairing_injective
  intro z hz
  rw [h, h, he z hz]

theorem weighted_lens_pairing_injective (d : Paths) (hd : ∀ i, d i ≠ 0) (M N : Pairing)
    (he : ∀ z ∈ lens, star (d * modes z) ⬝ᵥ (M *ᵥ (d * modes z)) =
      star (d * modes z) ⬝ᵥ (N *ᵥ (d * modes z))) : M = N := by
  apply Matrix.ext
  intro i j
  have hij := Matrix.ext_iff.mpr (lens_pairing_change d d M N he) i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply] at hij
  exact mul_left_cancel₀ (star_ne_zero.mpr (hd i)) (mul_right_cancel₀ (hd j) hij)

end StatMech.ThreeState.FourSpin
