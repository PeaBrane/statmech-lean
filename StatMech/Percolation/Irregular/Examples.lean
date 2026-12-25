module

public import StatMech.Percolation.Irregular.SparseSpikes

/-!
# Examples of couplings that are large at sparse distances

The couplings `spikes f u` are `u d / d` at the distances `d = 2 ^ 2 ^ i` with `i ≥ 1`, and
`f d / d²` at all other `d ≥ 3`. Each of the following examples has a phase transition, without an
infinite cluster at the critical point.

* `theta_critical_spikes`: `f d ≤ (log d) ^ C` and `u d ≤ d ^ (o(1))`, with `d² J d → ∞`.
* `theta_critical_spikes_log`: `f d = log (log d)` and `u d = (log₂ d) ^ c` with any `c > 0`.
* `theta_critical_spikes_rpow`: `f d ≤ (log d) ^ C` with `f d → ∞`, and `u d = d ^ σ` with
  `0 < σ < 1/5`.

These are the examples after Theorems 1.1 and 1.2 of Y. R. Pei, *Continuity for one-dimensional
percolation with irregular couplings heavier than the inverse square*,
<https://doi.org/10.5281/zenodo.25610510>.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset Filter Topology
namespace StatMech.Excess

/-- The couplings (1.2) of the paper: `u d / d` at the distances `d = 2^(2^i)`, `i ≥ 1`, and
`f d / d²` at all other `d ≥ 3`. The couplings at `d ≤ 2`, which the paper leaves open, are `0`. -/
def spikes (f u : ℕ → ℝ≥0) (d : ℕ) : ℝ≥0 :=
  if d ≤ 2 then 0
  else if 2 ^ 2 ^ Nat.log 2 (Nat.log 2 d) = d then u d / d
  else f d / (d : ℝ≥0) ^ 2

theorem spikes_two_pow (f u : ℕ → ℝ≥0) {i : ℕ} (hi : 1 ≤ i) :
    spikes f u (2 ^ 2 ^ i) = u (2 ^ 2 ^ i) / 2 ^ 2 ^ i := by
  have h₁ : 2 ^ 2 ≤ 2 ^ 2 ^ i :=
    Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) 2)
  have h₂ : ¬2 ^ 2 ^ i ≤ 2 := by omega
  rw [spikes, ite_eq_right h₂, Nat.log_pow one_lt_two, Nat.log_pow one_lt_two, ite_eq_left rfl]
  push_cast
  rfl

theorem spikes_of_ne (f u : ℕ → ℝ≥0) {d : ℕ} (hd : 3 ≤ d) (h : ∀ i, d ≠ 2 ^ 2 ^ i) :
    spikes f u d = f d / (d : ℝ≥0) ^ 2 := by
  rw [spikes, ite_eq_right (by omega), ite_eq_right fun h' ↦ h _ h'.symm]

namespace Travel

variable {f u : ℕ → ℝ≥0} {C σ : ℝ}

/-- The distances `2 ^ 2 ^ i`. -/
def towers : Set ℕ := {d | ∃ i, d = 2 ^ 2 ^ i}

theorem spikes_of_mem {d : ℕ} (hd : 3 ≤ d) (h : d ∈ towers) :
    (spikes f u d : ℝ) = u d / d := by
  obtain ⟨i, rfl⟩ := h
  have hi : 1 ≤ i := by
    by_contra! hi
    obtain rfl : i = 0 := by omega
    norm_num at hd
  rw [spikes_two_pow f u hi]
  push_cast
  rfl

theorem spikes_of_notMem {d : ℕ} (hd : 3 ≤ d) (h : d ∉ towers) :
    (d : ℝ) ^ 2 * spikes f u d = f d := by
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [spikes_of_ne f u hd fun i hi ↦ h ⟨i, hi⟩]
  push_cast
  field_simp

theorem towers_sparse : ∀ m ∈ towers, ∀ n ∈ towers, m < n → (m : ℝ) ^ (1 + 1 : ℝ) ≤ n := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  have hij : i < j := (Nat.pow_lt_pow_iff_right one_lt_two).mp
    ((Nat.pow_lt_pow_iff_right one_lt_two).mp h)
  rw [one_add_one_eq_two, Real.rpow_two, ← Nat.cast_pow, ← pow_mul, ← pow_succ]
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hij))

theorem spikes_spike (hu : ∀ᶠ d : ℕ in atTop, (u d : ℝ) ≤ (d : ℝ) ^ σ) :
    ∀ᶠ d : ℕ in atTop, d ∈ towers → (spikes f u d : ℝ) ≤ (d : ℝ) ^ (-1 + σ) := by
  filter_upwards [hu, eventually_ge_atTop 3] with d h₁ h₂ h₃
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [spikes_of_mem h₂ h₃, Real.rpow_add hd₀, Real.rpow_neg_one, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem spikes_bulk (hf : ∀ᶠ d : ℕ in atTop, (f d : ℝ) ≤ Real.log d ^ C) :
    ∀ᶠ d : ℕ in atTop, d ∉ towers → (d : ℝ) ^ 2 * spikes f u d ≤ Real.log d ^ C := by
  filter_upwards [hf, eventually_ge_atTop 3] with d h₁ h₂ h₃
  rwa [spikes_of_notMem h₂ h₃]

/-- The couplings are heavier than the inverse square if `f d → ∞` and `u d ≥ 1`. -/
theorem tendsto_spikes (hf : Tendsto f atTop atTop) (hu : ∀ᶠ d : ℕ in atTop, 1 ≤ u d) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * spikes f u d) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [hf.eventually_ge_atTop b.toNNReal, hu,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b, eventually_ge_atTop 3]
    with d h₁ h₂ h₃ h₄
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases h : d ∈ towers
  · rw [spikes_of_mem h₄ h, show (d : ℝ) ^ 2 * (u d / d) = d * u d by field_simp]
    exact h₃.trans (le_mul_of_one_le_right hd₀.le (by exact_mod_cast h₂))
  · rw [spikes_of_notMem h₄ h]
    exact Real.toNNReal_le_iff_le_coe.mp h₁

end Travel

open Travel

/-- **The first example.** Let `f d ≤ (log d)^C`, `u d ≤ d^(o(1))` and `d² J d → ∞`. Then there is
a phase transition, without an infinite cluster at the critical point. -/
theorem theta_critical_spikes {f u : ℕ → ℝ≥0} {C : ℝ}
    (hf : ∀ᶠ d : ℕ in atTop, (f d : ℝ) ≤ Real.log d ^ C)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop, (u d : ℝ) ≤ (d : ℝ) ^ η)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * spikes f u d) atTop atTop) :
    ∃ hJ : Summable (spikes f u), 0 < (kernel (spikes f u) hJ).critical ∧
      (∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel (spikes f u) hJ).theta β) ∧
      (kernel (spikes f u) hJ).theta (kernel (spikes f u) hJ).critical = 0 := by
  have hJ : Summable (spikes f u) := summable_of_sparse one_pos (show (1 / 2 : ℝ) < 1 by norm_num)
    towers_sparse (spikes_spike (hu _ (by norm_num))) (spikes_bulk hf)
  obtain ⟨h₁, h₂⟩ := critical_pos_of_heavy hJ hheavy
  exact ⟨hJ, h₁, h₂, theta_critical_eq_zero_of_sparseSpikes hJ hheavy one_pos
    ⟨towers_sparse, fun η hη ↦ spikes_spike (hu η hη), spikes_bulk hf⟩⟩

/-- The case `f d = log (log d)` and `u d = (log₂ d)^c`, with any `c > 0`. -/
theorem theta_critical_spikes_log {c : ℝ} (hc : 0 < c) :
    let J := spikes (fun d ↦ (Real.log (Real.log d)).toNNReal) fun d ↦ (Nat.log 2 d : ℝ≥0) ^ c
    ∃ hJ : Summable J, 0 < (kernel J hJ).critical ∧
      (∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel J hJ).theta β) ∧
      (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine theta_critical_spikes (C := 1) (.of_forall fun d ↦ ?_) (fun η hη ↦ ?_)
    (tendsto_spikes ?_ ?_)
  · have h₁ : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    rw [Real.rpow_one, Real.coe_toNNReal']
    exact max_le (Real.log_le_self h₁) h₁
  · filter_upwards [eventually_log_rpow_le c hη (show (0 : ℝ) < (3 ^ c)⁻¹ by positivity),
      hlog.eventually_ge_atTop 1] with d h₁ h₂
    have h₂ : 1 ≤ Real.log d := h₂
    have h₃ : (Nat.log 2 d : ℝ) ≤ 3 * Real.log d := by
      have h₄ := lg_le_log d
      rw [Chain.lg] at h₄
      push_cast at h₄
      linarith
    push_cast
    calc (Nat.log 2 d : ℝ) ^ c ≤ (3 * Real.log d) ^ c :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h₃ hc.le
      _ = 3 ^ c * Real.log d ^ c := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 ^ c * ((3 ^ c)⁻¹ * (d : ℝ) ^ η) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (d : ℝ) ^ η := mul_inv_cancel_left₀ (by positivity) _
  · exact tendsto_real_toNNReal_atTop.comp (Real.tendsto_log_atTop.comp hlog)
  · filter_upwards [eventually_ge_atTop 2] with d hd
    refine NNReal.one_le_rpow ?_ hc.le
    exact_mod_cast Nat.log_pos one_lt_two hd

/-- **The second example**, which needs the criterion itself: `J d = d^(-1 + σ)` at the distances
`2^(2^i)`, with `0 < σ < 1/5`. -/
theorem theta_critical_spikes_rpow {f : ℕ → ℝ≥0} {C σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 5)
    (hf : ∀ᶠ d : ℕ in atTop, (f d : ℝ) ≤ Real.log d ^ C) (hf' : Tendsto f atTop atTop) :
    let J := spikes f fun d ↦ (d : ℝ≥0) ^ σ
    ∃ hJ : Summable J, 0 < (kernel J hJ).critical ∧
      (∃ β : ℝ, 0 ≤ β ∧ 0 < (kernel J hJ).theta β) ∧
      (kernel J hJ).theta (kernel J hJ).critical = 0 := by
  have hu : ∀ᶠ d : ℕ in atTop, (((d : ℝ≥0) ^ σ : ℝ≥0) : ℝ) ≤ (d : ℝ) ^ σ :=
    .of_forall fun d ↦ by push_cast; exact le_rfl
  have hheavy := tendsto_spikes (u := fun d ↦ (d : ℝ≥0) ^ σ) hf' (by
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact NNReal.one_le_rpow (by exact_mod_cast hd) hσ.le)
  have hJ : Summable (spikes f fun d ↦ (d : ℝ≥0) ^ σ) :=
    summable_of_sparse one_pos (show σ < 1 by linarith) towers_sparse (spikes_spike hu)
      (spikes_bulk hf)
  obtain ⟨h₁, h₂⟩ := critical_pos_of_heavy hJ hheavy
  obtain ⟨C', ε, hε, h⟩ := goodStretches_of_sparse hJ one_pos hσ (by linarith) towers_sparse
    (spikes_spike hu) (spikes_bulk hf)
  exact ⟨hJ, h₁, h₂, theta_critical_eq_zero_of_goodStretches hJ hheavy hε h⟩

end StatMech.Excess
