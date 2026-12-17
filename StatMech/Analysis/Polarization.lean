module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring

/-! A holomorphic germ in independent left and right variables is determined
by its restriction to the real slice where the right variable is the conjugate
of the left one. -/
@[expose] public section
noncomputable section
open Filter Topology Metric

namespace StatMech

private def weight (t : ℂ) := (1 - Complex.I * t) / 2

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]

/-- The affine complex line through a point and its reflection across the real slice. -/
private def sliceLine (p : E × E) (t : ℂ) :=
  weight t • p + (1 - weight t) • (star p.2, star p.1)

private theorem sliceLine_fixed (y : E) (t : ℂ) :
    sliceLine (y, star y) t = (y, star y) := by
  simp only [sliceLine, star_star, ← add_smul, add_sub_cancel, one_smul]

private theorem sliceLine_I (p : E × E) : sliceLine p Complex.I = p := by
  have h : weight Complex.I = 1 := by norm_num [weight]
  simp [sliceLine, h]

variable [StarModule ℂ E]

private theorem sliceLine_real (p : E × E) (r : ℝ) :
    (sliceLine p r).2 = star (sliceLine p r).1 := by
  have h : star (weight r) = 1 - weight r := by
    simp [weight]
    ring
  have h' : star (1 - weight r) = weight r := by rw [← h, star_star]
  simp only [sliceLine, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, star_add,
    star_smul, star_star, h, h']
  exact add_comm _ _

variable [ContinuousStar E]

/-- Polarization for a complex normed space with a continuous conjugation. The
analytic function may take values in any complex Banach space. -/
theorem polarize_star {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {y : E} {H : (E × E) → F} (ha : AnalyticAt ℂ H (y, star y))
    (hz : ∀ᶠ z in 𝓝 y, H (z, star z) = 0) : ∀ᶠ p in 𝓝 (y, star y), H p = 0 := by
  have hlocal : ∀ᶠ q in 𝓝 (y, star y),
      AnalyticAt ℂ H q ∧ (q.2 = star q.1 → H q = 0) := by
    filter_upwards [ha.eventually_analyticAt, (continuous_fst.tendsto (y, star y)).eventually hz]
      with q hq hz'
    exact ⟨hq, fun he ↦ (Prod.ext rfl he : q = (q.1, star q.1)) ▸ hz'⟩
  have hc : Continuous (fun a : (E × E) × ℂ ↦ sliceLine a.1 a.2) := by
    unfold sliceLine weight
    fun_prop
  -- Compactness keeps the entire parameter disk in the germ's domain for nearby p.
  have hnear : ∀ᶠ p in 𝓝 (y, star y), ∀ t ∈ closedBall (0 : ℂ) 2,
      AnalyticAt ℂ H (sliceLine p t) ∧
      ((sliceLine p t).2 = star (sliceLine p t).1 → H (sliceLine p t) = 0) := by
    apply (isCompact_closedBall (0 : ℂ) 2).eventually_forall_of_forall_eventually
    intro t _
    have ht := hc.tendsto ((y, star y), t)
    rw [sliceLine_fixed] at ht
    exact ht.eventually hlocal
  filter_upwards [hnear] with p hp
  have hf : AnalyticOnNhd ℂ (H ∘ sliceLine p) (closedBall 0 2) := by
    intro t ht
    apply (hp t ht).1.comp
    unfold sliceLine weight
    fun_prop
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), (H ∘ sliceLine p) t = 0 := by
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (x := (0 : ℝ)) (s := {(0 : ℝ)}ᶜ) (t := {(0 : ℂ)}ᶜ) (fun r hr ↦ by simpa using hr)
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ closedBall (0 : ℂ) 2 :=
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (by norm_num))
    apply ht.frequently
    exact ((ht.eventually hsmall).mono fun r hr ↦ (hp _ hr).2 (sliceLine_real p r)).frequently
  have hzero := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall _ _).isPreconnected (mem_closedBall_self (by norm_num)) hfreq
  simpa [sliceLine_I] using hzero (show Complex.I ∈ closedBall (0 : ℂ) 2 by
    norm_num [mem_closedBall])
end

/-- Polarization on configurations of finitely many complex points. -/
theorem polarize {n : ℕ} {y : Fin n → ℂ} {H : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    (ha : AnalyticAt ℂ H (y, star y)) (hz : ∀ᶠ z in 𝓝 y, H (z, star z) = 0) :
    ∀ᶠ p in 𝓝 (y, star y), H p = 0 :=
  polarize_star ha hz

end StatMech
