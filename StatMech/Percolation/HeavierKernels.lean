module

public import StatMech.Percolation.HeavierKernels.LayerMain
public import StatMech.Percolation.HeavierKernels.RegularLevels
public import StatMech.Percolation.HeavierKernels.RegularSlowlyVarying

/-!
# No percolation at the critical point for kernels heavier than the inverse square

Open each pair `{x, y}` of integers independently with probability `1 - exp (-β J |x - y|)`, where
`J` is summable and `d² J d → ∞`. If `d² J d` has a finite positive limit, the density of the
infinite cluster is positive at the critical point `β_c`. Here it is `0` there, under any of the
following conditions on `J`.

* `theta_critical_eq_zero_of_level`: the main condition. It compares the mean number of open pairs
  that leave an interval with the size of the `⌈ε N⌉`-th largest of `J 1, …, J N`.
* `theta_critical_eq_zero_of_min`: the same with the minimum of `J` over an interval.
* `theta_critical_eq_zero_of_majorant`: `J` lies below a regularly decaying sequence and is
  comparable to it on a set of positive lower density.
* `theta_critical_eq_zero_of_regular`: `J` itself decays regularly.
* `theta_critical_eq_zero_of_slowlyVarying`: the majorant is `g d / d²` with `g` slowly varying.

If `β J` percolates, then long intervals contain a cluster of positive density with positive
probability, because removing the largest couplings lowers the mean excess per vertex. As
`d² J d → ∞`, clusters of any fixed density in neighboring intervals are joined, and percolation
occurs already below `β` (`exists_lt_theta_pos`).
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

/-- **Running minimum.** The same conclusion if
`inf_m liminf_k 2^{-m} Φ(2^k) / ∑_{j ≤ k - m} 4^j a_j = 0`, where `a_j` is the minimum of `J d` over
`n₀ ≤ d ≤ 2^j`, and `0` if there is no such `d`. -/
theorem theta_critical_eq_zero_of_min (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {n₀ : ℕ}
    (hn₀ : ∀ d ≥ n₀, 0 < J d)
    (h : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∃ᶠ k in atTop, crossing J (2 ^ k) ≤
      δ * (2 ^ m * ∑ j ∈ range (k - m + 1),
        4 ^ j * ((sInf (J '' Set.Icc n₀ (2 ^ j)) : ℝ≥0) : ℝ))) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 :=
  theta_critical_eq_zero_of_level hJ hheavy (levelCondition_of_min hheavy hn₀ h)

/-- **Regular majorant.** Let `J` be summable with `d² J d → ∞` and `J d ≤ f d` for large `d`, where
`f v ≤ A (u / v)^s f u` for large `u` and all `v ≥ u`, with some `s > 1`. If `J d ≥ c f d` on a set
of positive lower density, `c > 0`, then there is no percolation at the critical point. -/
theorem theta_critical_eq_zero_of_majorant (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {f : ℕ → ℝ} {A s c δ : ℝ}
    (hs : 1 < s) (hf : ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, f v ≤ A * ((u : ℝ) / v) ^ s * f u)
    (hupper : ∀ᶠ d in atTop, (J d : ℝ) ≤ f d) (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * f d ≤ J d}) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 :=
  theta_critical_eq_zero_of_level hJ hheavy
    (levelCondition_of_majorant hJ hheavy hs hf hupper hc hδ hlower)

/-- **Regular kernels.** Let `J` be summable with `d² J d → ∞`, and `J v ≤ A (u / v)^s J u` for
large `u` and all `v ≥ u`, with some `s > 1`. Then there is no percolation at the critical point. -/
theorem theta_critical_eq_zero_of_regular (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {A s : ℝ} (hs : 1 < s)
    (hreg : ∀ᶠ u : ℕ in atTop, ∀ v ≥ u, (J v : ℝ) ≤ A * ((u : ℝ) / v) ^ s * J u) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 :=
  theta_critical_eq_zero_of_level hJ hheavy (levelCondition_of_regular hJ hheavy hs hreg)

/-- **Slowly varying corrections.** Let `J` be summable with `d² J d → ∞`, let `g` vary slowly and
let `J d ≤ C g d / d²` for large `d`. If `J d ≥ c g d / d²` on a set of positive lower density,
`c > 0`, then there is no percolation at the critical point. -/
theorem theta_critical_eq_zero_of_slowlyVarying (hJ : Summable J)
    (hheavy : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * J d) atTop atTop) {g : ℕ → ℝ}
    (hg : SlowlyVarying g) {C c δ : ℝ} (hupper : ∀ᶠ d : ℕ in atTop, (J d : ℝ) ≤ C * g d / d ^ 2)
    (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop, δ * N ≤ #{d ∈ Icc 1 N | c * g d / (d : ℝ) ^ 2 ≤ J d}) :
    (kernel J hJ).theta (kernel J hJ).critical = 0 :=
  theta_critical_eq_zero_of_level hJ hheavy
    (levelCondition_of_slowlyVarying hJ hheavy hg hupper hc hδ hlower)

end StatMech.Excess
