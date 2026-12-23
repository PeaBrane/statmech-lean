module

public import StatMech.Percolation.HeavierKernels.RegularMajorant
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Slowly varying sequences

A slowly varying sequence grows more slowly than every positive power, uniformly: for every `η > 0`
there is `A` with `g v ≤ A (v / u) ^ η g u` for large `u` and all `v ≥ u`. So `g d / d ^ 2` is a
regular majorant.
-/

@[expose] public section
noncomputable section
open MeasureTheory NNReal Filter Topology Finset
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0} {g : ℕ → ℝ}

namespace RegularSlowlyVarying

/-- The factors `r` in `[1, 4]` for which `g ⌊r n⌋ / g n` is not within `1 / 2` of `1`. -/
def bad (g : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {r | 1 / 2 ≤ dist (g ⌊r * n⌋₊ / g n) 1} ∩ Set.Icc 1 4

theorem volume_bad_lt (hg : SlowlyVarying g) :
    ∀ᶠ n in atTop, volume (bad g n) < ENNReal.ofReal (1 / 2) := by
  have h : TendstoInMeasure (volume.restrict (Set.Icc (1 : ℝ) 4))
      (fun (n : ℕ) (r : ℝ) ↦ g ⌊r * n⌋₊ / g n) atTop fun _ ↦ 1 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ Measurable.aestronglyMeasurable ?_)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun r hr ↦
        hg.2 r (one_pos.trans_le hr.1)))
    exact ((measurable_from_nat (f := g)).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const _))).div_const _
  filter_upwards [(tendstoInMeasure_iff_dist.mp h (1 / 2) one_half_pos).eventually_lt_const
    (ENNReal.ofReal_pos.mpr one_half_pos)] with n hn
  rwa [Measure.restrict_apply' measurableSet_Icc] at hn

/-- A slowly varying sequence is bounded on `[u, 2 u]` by a multiple of `g u`, uniformly in `u`. -/
theorem le_of_le_two_mul (hg : SlowlyVarying g) :
    ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, v ≤ 2 * u → g v ≤ 4 * g u := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((volume_bad_lt hg).and
    (hg.1.and (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop n₀] with u hu v huv hvu
  obtain ⟨hbu, hgu, hu₁⟩ := hn₀ u hu
  obtain ⟨hbv, hgv, hv₁⟩ := hn₀ v (hu.trans huv)
  by_contra! H
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu₁
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv₁
  have huv' : (u : ℝ) ≤ v := Nat.cast_le.mpr huv
  have hvu' : (v : ℝ) ≤ 2 * u := by exact_mod_cast hvu
  have ha₁ : (u : ℝ) / v ≤ 1 := div_le_one_of_le₀ huv' hv'.le
  have ha₂ : 1 / 2 ≤ (u : ℝ) / v := by rw [le_div_iff₀ hv']; linarith
  have hsub : Set.Icc (2 : ℝ) 4 ⊆ bad g u ∪ (· * ((u : ℝ) / v)) ⁻¹' bad g v := by
    rintro r ⟨hr₁, hr₂⟩
    by_contra hr
    rw [Set.mem_union, not_or] at hr
    obtain ⟨h₁, h₂⟩ := hr
    have h₁ : dist (g ⌊r * u⌋₊ / g u) 1 < 1 / 2 := by
      by_contra! h
      exact h₁ ⟨h, by linarith, hr₂⟩
    have h₂ : dist (g ⌊r * (u / v) * v⌋₊ / g v) 1 < 1 / 2 := by
      by_contra! h
      exact h₂ ⟨h, by nlinarith, by nlinarith⟩
    rw [mul_assoc, div_mul_cancel₀ _ hv'.ne'] at h₂
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    have h₃ : g ⌊r * u⌋₊ / g u < 3 / 2 := by linarith
    have h₄ : 1 / 2 < g ⌊r * u⌋₊ / g v := by linarith
    rw [div_lt_iff₀ hgu] at h₃
    rw [lt_div_iff₀ hgv] at h₄
    linarith
  have h₁ : ENNReal.ofReal |((u : ℝ) / v)⁻¹| ≤ ENNReal.ofReal 2 := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_div, abs_of_pos (by positivity), div_le_iff₀ hu']
    exact hvu'
  have h₂ := (measure_mono hsub).trans (measure_union_le (μ := volume) _ _)
  rw [Real.volume_Icc, Real.volume_preimage_mul_right (by positivity)] at h₂
  have h₃ := h₂.trans (add_le_add hbu.le (mul_le_mul' h₁ hbv.le))
  rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h₃
  norm_num at h₃

end RegularSlowlyVarying

open RegularSlowlyVarying

/-- A slowly varying sequence grows more slowly than every positive power: for every `η > 0` there
is `A` with `g v ≤ A (v / u)^η g u` for large `u` and all `v ≥ u`. -/
theorem SlowlyVarying.eventually_le {g : ℕ → ℝ} (hg : SlowlyVarying g) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, g v ≤ A * ((v : ℝ) / u) ^ η * g u := by
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp ((le_of_le_two_mul hg).and (hg.1.and
    (((hg.2 2 two_pos).eventually_le_const (Real.one_lt_rpow one_lt_two hη)).and
    (eventually_ge_atTop 1))))
  refine ⟨4, eventually_atTop.mpr ⟨u₀, fun u hu v huv ↦ ?_⟩⟩
  obtain ⟨-, hgu, -, hu₁⟩ := hu₀ u hu
  have hle (i : ℕ) : u₀ ≤ 2 ^ i * u := hu.trans (Nat.le_mul_of_pos_left u (by positivity))
  have hiter (i : ℕ) : g (2 ^ i * u) ≤ ((2 : ℝ) ^ η) ^ i * g u := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨-, h₁, h₂, -⟩ := hu₀ _ (hle i)
      have h₃ : (2 : ℝ) * ((2 ^ i * u : ℕ) : ℝ) = ((2 ^ (i + 1) * u : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h₃, Nat.floor_natCast, div_le_iff₀ h₁] at h₂
      refine h₂.trans ?_
      rw [pow_succ', mul_assoc]
      gcongr
  set i := Nat.log 2 (v / u)
  have h₁ : 2 ^ i * u ≤ v :=
    (Nat.le_div_iff_mul_le hu₁).mp (Nat.pow_log_le_self 2 (Nat.div_pos huv hu₁).ne')
  have h₂ : v < 2 ^ (i + 1) * u :=
    (Nat.div_lt_iff_lt_mul hu₁).mp (Nat.lt_pow_succ_log_self one_lt_two (v / u))
  have h₃ : ((2 : ℝ) ^ η) ^ i ≤ ((v : ℝ) / u) ^ η := by
    rw [Real.rpow_pow_comm two_pos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    rw [le_div_iff₀ (Nat.cast_pos.mpr hu₁)]
    exact_mod_cast h₁
  calc g v ≤ 4 * g (2 ^ i * u) := (hu₀ _ (hle i)).1 v h₁ (by rw [pow_succ'] at h₂; linarith)
    _ ≤ 4 * (((2 : ℝ) ^ η) ^ i * g u) := by gcongr; exact hiter i
    _ ≤ 4 * (((v : ℝ) / u) ^ η * g u) := by gcongr
    _ = _ := by ring

/-- **Slowly varying corrections.** Let `g` vary slowly and let `J d ≤ C g d / d²` for large `d`. If
`J d ≥ c g d / d²` on a set of positive lower density, `c > 0`, then the condition on the large
couplings holds. -/
theorem levelCondition_of_slowlyVarying (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {g : ℕ → ℝ}
    (hg : SlowlyVarying g) {C c δ : ℝ} (hupper : ∀ᶠ d : ℕ in atTop, (J d : ℝ) ≤ C * g d / d ^ 2)
    (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * g d / (d : ℝ) ^ 2 ≤ J d}) :
    LevelCondition J := by
  have hC : 0 < C := by
    obtain ⟨d, h₁, h₂, h₃, h₄⟩ := (hupper.and (hg.1.and ((hheavy.eventually_gt_atTop 0).and
      (eventually_ge_atTop 1)))).exists
    have h₅ : 0 < C * g d / (d : ℝ) ^ 2 := (pos_of_mul_pos_right h₃ (by positivity)).trans_le h₁
    have h₆ : 0 < C * g d := (div_pos_iff_of_pos_right
      (pow_pos (Nat.cast_pos.mpr h₄) 2)).mp h₅
    exact pos_of_mul_pos_left h₆ h₂.le
  obtain ⟨A, hA⟩ := hg.eventually_le (one_half_pos (α := ℝ))
  refine levelCondition_of_majorant hJ hheavy (f := fun d ↦ C * g d / (d : ℝ) ^ 2) (A := A)
    (s := 3 / 2) (c := c / C) (by norm_num) ?_ hupper (by positivity) hδ ?_
  · filter_upwards [hA, eventually_ge_atTop 1] with u hu hu₁ v huv
    have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu₁
    have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr (hu₁.trans huv)
    have h₁ : ((u : ℝ) / v) ^ (3 / 2 : ℝ) = ((u : ℝ) / v) ^ 2 * ((v : ℝ) / u) ^ (1 / 2 : ℝ) := by
      rw [← inv_div (u : ℝ) v, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      norm_num
    calc C * g v / (v : ℝ) ^ 2 ≤ C * (A * ((v : ℝ) / u) ^ (1 / 2 : ℝ) * g u) / (v : ℝ) ^ 2 := by
          gcongr
          exact hu v huv
      _ = _ := by
          rw [h₁]
          field_simp
  · refine hlower.mono fun N hN ↦ hN.trans_eq ?_
    congr! 4 with d
    field_simp

end StatMech.Excess
