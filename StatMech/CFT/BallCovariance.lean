module

public import StatMech.CFT.MobiusForms
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Möbius covariance from ball comparisons

The analytic step of the multi-block FK connection theorem, part (iii), at `q = 3`.
The inputs concern continuum proxies at the original and transformed configurations.
Their construction and the comparison of their ball events are separate obligations.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState

private theorem tendsto_common_radius {n : ℕ} {Z : (Fin n → ℝ) → ℝ}
    {p : ℝ → ℝ} {ρ : ℕ → ℝ} {b : ℝ}
    (hp : ∀ s : ℝ, 0 < s → ∀ᶠ j in atTop, 0 < p (s * ρ j))
    (hr : ∀ s : ℝ, 0 < s → Tendsto (fun j ↦ p (s * ρ j) / p (ρ j)) atTop
      (𝓝 (s ^ ((2 : ℝ) / 15))))
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hz : Tendsto (fun j ↦ Z (fun i ↦ s i * ρ j) / ∏ i, p (s i * ρ j)) atTop (𝓝 b)) :
    Tendsto (fun j ↦ Z (fun i ↦ s i * ρ j) / p (ρ j) ^ n) atTop
      (𝓝 (b * ∏ i, s i ^ ((2 : ℝ) / 15))) := by
  have hratio : Tendsto (fun j ↦ ∏ i, p (s i * ρ j) / p (ρ j)) atTop
      (𝓝 (∏ i, s i ^ ((2 : ℝ) / 15))) :=
    tendsto_finsetProd _ fun i _ ↦ hr _ (hs i)
  refine (hz.mul hratio).congr' ?_
  filter_upwards [eventually_all.mpr (fun i ↦ hp _ (hs i))] with j hj
  have hpos : 0 < ∏ i, p (s i * ρ j) := Finset.prod_pos fun i _ ↦ hj i
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_mul_div_cancel₀ hpos.ne']

/-- Transfer the common normalized limits at the two configurations through a ball
sandwich. Each vector of positive scale factors is fixed before taking the radius limit. -/
theorem ball_covariance {n : ℕ} {x : Fin n → ℂ} {m : Mobius}
    (hd : ∀ i, m.denom (x i) ≠ 0) {Y Z : (Fin n → ℝ) → ℝ}
    {p : ℝ → ℝ} {ρ : ℕ → ℝ} {a b : ℝ}
    (hp : ∀ s : ℝ, 0 < s → ∀ᶠ j in atTop, 0 < p (s * ρ j))
    (hr : ∀ s : ℝ, 0 < s → Tendsto (fun j ↦ p (s * ρ j) / p (ρ j)) atTop
      (𝓝 (s ^ ((2 : ℝ) / 15))))
    (hy : Tendsto (fun j ↦ Y (fun _ ↦ ρ j) / p (ρ j) ^ n) atTop (𝓝 a))
    (hz : ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
      Tendsto (fun j ↦ Z (fun i ↦ s i * ρ j) / ∏ i, p (s i * ρ j)) atTop (𝓝 b))
    (hs : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ j in atTop,
      Z (fun i ↦ (1 - ε) * m.jac (x i) * ρ j) ≤ Y (fun _ ↦ ρ j) ∧
      Y (fun _ ↦ ρ j) ≤ Z (fun i ↦ (1 + ε) * m.jac (x i) * ρ j)) :
    b = (∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) * a := by
  have hj (i) := m.jac_pos (hd i)
  let F (t : ℝ) := b * ∏ i, (t * m.jac (x i)) ^ ((2 : ℝ) / 15)
  have ht (t : ℝ) (ht : 0 < t) :
      Tendsto (fun j ↦ Z (fun i ↦ t * m.jac (x i) * ρ j) / p (ρ j) ^ n) atTop (𝓝 (F t)) :=
    tendsto_common_radius hp hr _ (fun i ↦ mul_pos ht (hj i))
      (hz _ (fun i ↦ mul_pos ht (hj i)))
  have hp₁ : ∀ᶠ j in atTop, 0 < p (ρ j) := by simpa using hp 1 one_pos
  have hbounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (1 - ε) ≤ a ∧ a ≤ F (1 + ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have he := (hs ε hε.1 hε.2).and hp₁
    exact ⟨le_of_tendsto_of_tendsto (ht _ (sub_pos.mpr hε.2)) hy
      (he.mono fun _ h ↦ div_le_div_of_nonneg_right h.1.1 (pow_nonneg h.2.le _)),
      le_of_tendsto_of_tendsto hy (ht _ (add_pos one_pos hε.1))
      (he.mono fun _ h ↦ div_le_div_of_nonneg_right h.1.2 (pow_nonneg h.2.le _))⟩
  have hc : Continuous F := by
    refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
    exact (continuous_id.mul continuous_const).rpow_const fun _ ↦ .inr (by norm_num)
  have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : a = F 1 := by
    have hlo : Tendsto (fun ε ↦ F (1 - ε)) (𝓝[>] 0) (𝓝 (F 1)) := by
      simpa [Function.comp_def] using (hc.tendsto _).comp ((tendsto_const_nhds (x := 1)).sub hε)
    have hhi : Tendsto (fun ε ↦ F (1 + ε)) (𝓝[>] 0) (𝓝 (F 1)) := by
      simpa [Function.comp_def] using (hc.tendsto _).comp ((tendsto_const_nhds (x := 1)).add hε)
    exact le_antisymm (ge_of_tendsto hhi (hbounds.mono fun _ h ↦ h.2))
      (le_of_tendsto hlo (hbounds.mono fun _ h ↦ h.1))
  have hpos : 0 < ∏ i, m.jac (x i) ^ ((2 : ℝ) / 15) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hj i) _
  have hinv : (∏ i, m.jac (x i) ^ ((-2 : ℝ) / 15)) =
      (∏ i, m.jac (x i) ^ ((2 : ℝ) / 15))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [neg_div, Real.rpow_neg (hj i).le]
  simp only [F, one_mul] at ha
  rw [ha, hinv, mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

end StatMech.ThreeState
