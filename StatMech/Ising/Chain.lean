module

public import StatMech.Ising.Chain.JoiningMain
public import StatMech.Ising.Chain.Order
public import StatMech.Ising.Chain.Pressure
public import StatMech.Ising.Chain.Response
public import StatMech.Ising.Chain.Volume
public import StatMech.Percolation.HeavierKernels

/-!
# The Ising chain with couplings heavier than the inverse square

Spins on `ℤ` with the coupling `J |x - y| ≥ 0` between `x` and `y`, where `J` is summable and
`d² J d → ∞`. The spontaneous magnetization is the limit of the mean of the middle spin of an
interval with all spins outside equal to `+1` (`tendsto_plusMean`). There is an ordered phase and
the critical point is positive (`critical_pos_of_heavy`).

The spontaneous magnetization vanishes at the critical point under any of the following conditions
on `J`, the same as for independent percolation in `StatMech.Percolation.HeavierKernels`.

* `spontaneous_critical_eq_zero_of_level`: the main condition. It compares `∑ d, min d N * J d` with
  the size of the `⌈ε N⌉`-th largest of `J 1, …, J N`.
* `spontaneous_critical_eq_zero_of_majorant`: `J` lies below a regularly decaying sequence and is
  comparable to it on a set of positive lower density.
* `spontaneous_critical_eq_zero_of_slowlyVarying`: the majorant is `g d / d²` with `g` slowly
  varying.

Then the spontaneous magnetization is continuous there (`continuousAt_spontaneous_critical`).

If there is order at `β`, then long intervals have a cluster of positive density in the free
random-cluster measure with positive probability, because removing the largest couplings lowers the
pressure (`eventually_response`, `denseBlocks_of_level`). As `d² J d → ∞`, such clusters in
different intervals are joined, and there is order already below `β` (`exists_lt_spontaneous_pos`).
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.Excess.ScaleChoice (crossing)
open StatMech.Excess (level SlowlyVarying LevelCondition levelCondition_of_majorant
  levelCondition_of_slowlyVarying)
open StatMech.Excess.LayerLevel (tendsto_sq_mul_level tendsto_mul_level frequently_step_le)
open StatMech.Excess.LayerDeletion (layer layer_le tsum_layer_mem_Icc)
namespace StatMech.IsingChain

variable {J : ℕ → ℝ≥0}

/-- If the large couplings satisfy the counting condition and the spontaneous magnetization is
positive for the couplings `β J`, then `β J` has dense blocks. -/
theorem denseBlocks_of_level (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {β : ℝ≥0} (hβ : 0 < β)
    (hm : 0 < magnetization (β • J) 0) (h : LevelCondition J) : DenseBlocks (β • J) := by
  have hK : Summable (β • J) := hJ.const_smul β
  set m := magnetization (β • J) 0
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  obtain ⟨ε, hε, hε', hfreq⟩ := h (m ^ 2 / 16) (by positivity)
  have hpow : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  let g : ℕ → ℝ := fun k ↦ 4 ^ k * (level J ε (2 ^ k) : ℝ)
  have hsq (k : ℕ) : (((2 ^ k : ℕ) : ℝ)) ^ 2 = 4 ^ k := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hg : Tendsto g atTop atTop :=
    ((tendsto_sq_mul_level hheavy hε hε').comp hpow).congr fun k ↦ by
      simp only [Function.comp_apply, hsq, g]
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hg.eventually_gt_atTop 0)
  have hb (k : ℕ) (hk : k₀ ≤ k) : 0 < level J ε (2 ^ k) :=
    NNReal.coe_pos.mp (pos_of_mul_pos_right (hk₀ k hk) (by positivity))
  -- The layers at the scales `2 ^ (k + k₀)`, where they are not empty.
  let D : ℕ → ℕ → ℝ≥0 := fun k ↦ layer J β ε (2 ^ (k + k₀))
  have hD (k : ℕ) : total (D k) ∈ Set.Icc
      (ε * ((2 ^ (k + k₀) : ℕ) : ℝ) * (β * level J ε (2 ^ (k + k₀))))
      (β * (((2 ^ (k + k₀) : ℕ) : ℝ) * level J ε (2 ^ (k + k₀)))) :=
    tsum_layer_mem_Icc β hε hε'.le (by positivity)
  have hpos (k : ℕ) : 0 < total (D k) := by
    refine lt_of_lt_of_le ?_ (hD k).1
    have := NNReal.coe_pos.mpr (hb (k + k₀) (Nat.le_add_left _ _))
    positivity
  have hsmall : Tendsto (fun k ↦ total (D k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hpos k).le) (fun k ↦ (hD k).2) ?_
    simpa using (((tendsto_mul_level hJ hε hε'.le).comp hpow).comp
      (tendsto_add_atTop_nat k₀)).const_mul (β : ℝ)
  have hresp := eventually_response hK (fun k ↦ layer_le β) hpos hsmall
    (c := 3 / 4 * m ^ 2) (by nlinarith [pow_pos hm 2])
  have hcross (k : ℕ) : deficit (β • J) (2 ^ k) ≤ β * crossing J (2 ^ k) := by
    refine (deficit_le hK _).trans_eq ?_
    rw [crossing, crossing, ← _root_.tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hzero : deficit (β • J) 0 = 0 := by
    simp [deficit, partition, weight, pairEnergy]
  have hstep := frequently_step_le (c := fun k ↦ deficit (β • J) (2 ^ k)) (g := g)
    (κ := m ^ 2 / 8 * β * ε) (by positivity)
    (fun k ↦ hzero.symm.trans_le (deficit_monotone hK (Nat.zero_le _)))
    (fun k ↦ by positivity) hg (hfreq.mono fun k hk ↦ by
      refine (hcross k).trans ((mul_le_mul_of_nonneg_left hk hβ'.le).trans_eq ?_)
      ring)
  have hev : ∀ᶠ k in atTop, k₀ ≤ k + 1 ∧ 3 / 4 * m ^ 2 * total (layer J β ε (2 ^ (k + 1))) ≤
      pressure (β • J) 0 - pressure (β • J - layer J β ε (2 ^ (k + 1))) 0 := by
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hresp
    filter_upwards [eventually_ge_atTop (k₀ + k₁)] with k hk
    refine ⟨by omega, ?_⟩
    have := hk₁ (k + 1 - k₀) (by omega)
    rwa [show k + 1 - k₀ + k₀ = k + 1 by omega] at this
  refine ⟨m ^ 2 * ε / 8, by positivity, (hpow.comp (tendsto_add_atTop_nat 1)).frequently
    ((hstep.and_eventually hev).mono fun k ⟨hk, hk₁, hk₂⟩ ↦ ?_)⟩
  exact Order.le_event_large_cluster hβ hε hε'.le (M := 2 ^ k) (N := 2 ^ (k + 1)) (by positivity)
    (by push_cast; ring) (hb _ hk₁)
    (deficit_monotone (NNReal.summable_of_le (fun d ↦ tsub_le_self) hK)
      (Nat.pow_le_pow_right two_pos k.le_succ))
    (by rw [hsq]; exact hk) hk₂

/-- **Proportion condition.** Let `J` be summable with `d² J d → ∞`. If
`inf_ε liminf_k Φ(2^k) / (ε ∑_{j ≤ k} 4^j b_j(ε)) = 0`, where `0 < ε < 1`,
`Φ(N) = ∑_d min(d, N) J d` and `b_j(ε)` is the `⌈ε 2^j⌉`-th largest of `J 1, …, J (2^j)`, then the
spontaneous magnetization vanishes at the critical point. -/
theorem spontaneous_critical_eq_zero_of_level (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ᶠ k in atTop,
      crossing J (2 ^ k) ≤ δ * (ε * ∑ j ∈ range (k + 1), 4 ^ j * (level J ε (2 ^ j) : ℝ))) :
    spontaneous J (critical J) = 0 := by
  have hc := (critical_pos_of_heavy hJ hheavy).1
  have h0 := spontaneous_eq (J := J) hc.le
  have hK : Summable ((critical J).toNNReal • J) := hJ.const_smul (critical J).toNNReal
  rw [h0]
  refine le_antisymm (not_lt.mp fun hm ↦ ?_) (magnetization_mem hK le_rfl).1
  have hdense : DenseBlocks ((critical J).toNNReal • J) :=
    denseBlocks_of_level hJ hheavy (Real.toNNReal_pos.mpr hc) hm h
  obtain ⟨β, hβ, hlt, hpos⟩ := exists_lt_spontaneous_pos hJ hheavy hc hdense
  have hmem : β ∈ {β | 0 ≤ β ∧ 0 < spontaneous J β} := ⟨hβ, hpos⟩
  have hbdd : BddBelow {β | 0 ≤ β ∧ 0 < spontaneous J β} := ⟨0, fun _ h ↦ h.1⟩
  exact (csInf_le hbdd hmem).not_gt hlt

/-- **Regular majorant.** Let `J` be summable with `d² J d → ∞` and `J d ≤ f d` for large `d`, where
`f v ≤ A (u / v)^s f u` for large `u` and all `v ≥ u`, with some `s > 1`. If `J d ≥ c f d` on a set
of positive lower density, `c > 0`, then the spontaneous magnetization vanishes at the critical
point. -/
theorem spontaneous_critical_eq_zero_of_majorant (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {f : ℕ → ℝ} {A s c δ : ℝ}
    (hs : 1 < s) (hf : ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, f v ≤ A * ((u : ℝ) / v) ^ s * f u)
    (hupper : ∀ᶠ d in atTop, (J d : ℝ) ≤ f d) (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * f d ≤ J d}) :
    spontaneous J (critical J) = 0 :=
  spontaneous_critical_eq_zero_of_level hJ hheavy
    (levelCondition_of_majorant hJ hheavy hs hf hupper hc hδ hlower)

/-- **Slowly varying corrections.** Let `J` be summable with `d² J d → ∞`, let `g` vary slowly and
let `J d ≤ C g d / d²` for large `d`. If `J d ≥ c g d / d²` on a set of positive lower density,
`c > 0`, then the spontaneous magnetization vanishes at the critical point. -/
theorem spontaneous_critical_eq_zero_of_slowlyVarying (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {g : ℕ → ℝ}
    (hg : SlowlyVarying g) {C c δ : ℝ} (hupper : ∀ᶠ d : ℕ in atTop, (J d : ℝ) ≤ C * g d / d ^ 2)
    (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * g d / (d : ℝ) ^ 2 ≤ J d}) :
    spontaneous J (critical J) = 0 :=
  spontaneous_critical_eq_zero_of_level hJ hheavy
    (levelCondition_of_slowlyVarying hJ hheavy hg hupper hc hδ hlower)

end StatMech.IsingChain
