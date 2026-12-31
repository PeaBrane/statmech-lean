module

public import StatMech.SpinGlass.PowerLaw.MetricComparison
public import StatMech.SpinGlass.PowerLaw.MetricDensity
public import StatMech.SpinGlass.PowerLaw.MetricField
public import StatMech.SpinGlass.PowerLaw.MetricChain
public import StatMech.SpinGlass.PowerLaw.MetricEdge
public import StatMech.SpinGlass.PowerLaw.MetricCoefficients
public import StatMech.SpinGlass.PowerLaw.MetricFreeze
public import StatMech.SpinGlass.PowerLaw.MetricMixture
public import StatMech.SpinGlass.PowerLaw.MetricSampling
public import StatMech.SpinGlass.PowerLaw.MetricSwitches

/-!
# Reduction to single-edge disintegrations and Gaussian replacement

This file proves implications with explicit inputs. The field bound is the
finite-prior form of Chan's linear positivity theorem. The other data identify
conditional averages and match the endpoints of a finite sequence of changes
of measure. None of the metric loss estimates are required of the caller.
-/

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Topology
namespace StatMech.SpinGlass.PowerLaw.Metric

variable {d H g y b p a M : ℝ}
variable {V : Type} [Fintype V] [DecidableEq V] [MetricSpace V]

/-- For a block, expose one multiplier at a time. For two separated blocks,
identify the initial and final two-replica tests of a replacement chain.
Here M controls third moments of the two laws on a successful switch only.
The coefficient bound is normalized by absorbing any fixed prefactors in those laws. -/
structure Slices (μ : Law V) (d H g y b p a M : ℝ) : Prop where
  edges : ∀ t : ℝ, 0 ≤ t → ∀ A : Finset V, A.Nonempty →
    Narrow A ((H + 4) * exp (t / d)) →
    Nonempty (EdgeData μ A (a / (1 + exp (g*t-y))))
  switches : ∀ t : ℝ, 0 ≤ t → ∀ A B : Finset V, A.Nonempty → B.Nonempty →
    Narrow (A ∪ B) ((H + 4) * exp (t / d)) →
    Far A B (exp ((1 - slack g)*t / d)) →
    ∀ z : ℝ, z = b + y - g*t + (log (mass A) + log (mass B))/2 → 1 ≤ z →
    ∃ f : MaskedField ↥A ↥B p z,
      ReplacementChain (neg μ A B) f.test (A.card * B.card)
        (exp (y - g*(1 - slack g)*t)) M

theorem Slices.localData {μ : Law V} (h : Slices μ d H g y b p a M)
    (hc : ChanInput) (hM : 0 < M) : LocalData μ d H g y b p a (32 * M) where
  scores t ht A hA hw := (h.edges t ht A hA hw).elim edge_scores
  masks t ht A B hA hB hw hf z hz hz' := by
    obtain ⟨f, steps⟩ := h.switches t ht A B hA hB hw hf z hz hz'
    apply field_witness hc hA hB f
    · unfold mass
      positivity
    have he := chain_bound steps (exp_pos _).le hM.le
    rw [Nat.cast_mul, ← exp_nat_mul] at he
    have hx : (↑(3 : ℕ) : ℝ) * (y - g*(1 - slack g)*t) =
        3*y - 3*g*(1 - slack g)*t := by push_cast; ring
    rw [hx] at he
    exact he

/-- Pei, Theorem 1, conditional on finite-prior Gaussian positivity and the
slice representations for the model. The threshold and multiplicative constant
are uniform in the space, its size, the temperature and the prior. -/
theorem metric_reduction {α : ℝ} (hc : ChanInput)
    (hd : 0 < d) (hH : 1 ≤ H) (hα : d < α) (hα' : α < 2*d)
    (b : ℝ) (hp : 0 < p) (ha : 0 < a) (hM : 0 < M) :
    ∃ β₀ A : ℝ, 1 < β₀ ∧ 0 < A ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] [MetricSpace W]
        (e : Ensemble W) (β : ℝ), β₀ ≤ β → Geometry W d H →
        Slices e.law d H (α/(2*d)) (log β) b p a M →
        1 - e.square ≤ A * (pop W ^ (-(1 / 2 : ℝ)) + log β ^ (-(1 / 4 : ℝ))) := by
  have hg : 1/2 < α/(2*d) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hg' : α/(2*d) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨β₀,A,hβ,hA,h⟩ := finite_order hd hH hg hg' b hp ha (mul_pos (by norm_num : (0:ℝ) < 32) hM)
  refine ⟨β₀,A,hβ,hA,?_⟩
  intro W _ _ _ _ e β hb geo hs
  exact h e β hb geo (hs.localData hc hM)

/-- For arbitrary relative growth of inverse temperature and volume. -/
theorem metric_limits {α : ℝ} (hc : ChanInput)
    (hd : 0 < d) (hH : 1 ≤ H) (hα : d < α) (hα' : α < 2*d)
    (hp : 0 < p) (ha : 0 < a) (hM : 0 < M)
    {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Nonempty (W i)] [∀ i, MetricSpace (W i)]
    (e : ℝ → (i : ℕ) → Ensemble (W i))
    (hn : Tendsto (fun i ↦ pop (W i)) atTop atTop)
    (geo : ∀ i, Geometry (W i) d H)
    (hs : ∀ᶠ β : ℝ in atTop, ∀ i, Slices (e β i).law d H (α/(2*d)) (log β) b p a M) :
    Tendsto (fun z : ℝ × ℕ ↦ (e z.1 z.2).square) (atTop ×ˢ atTop) (𝓝 1) ∧
      ∀ᶠ β in atTop, 0 < liminf (fun i ↦ (e β i).square) atTop := by
  have hg : 1/2 < α/(2*d) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hg' : α/(2*d) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  apply order_limits (b := b) hd hH hg hg' hp ha (mul_pos (by norm_num : (0:ℝ) < 32) hM)
    e hn geo
  exact hs.mono fun _ he i ↦ (he i).localData hc hM

/-- The constants for a positive-density subset are independent of the subset
and of the side length. Either distance formula is allowed. -/
theorem site_order {k : ℕ} {ρ α : ℝ} (hc : ChanInput)
    (hk : 0 < k) (hρ : 0 < ρ) (hα : (k : ℝ) < α) (hα' : α < 2*(k : ℝ))
    (b : ℝ) (hp : 0 < p) (ha : 0 < a) (hM : 0 < M) :
    ∃ β₀ D : ℝ, 1 < β₀ ∧ 0 < D ∧
      ∀ {L : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] [MetricSpace W]
        (X : W → Fin k → Fin L) (e : Ensemble W) (β : ℝ),
        β₀ ≤ β → 0 < L → Function.Injective X → ρ * (L : ℝ)^k ≤ pop W →
        ((∀ i j, dist i j ^ 2 = ∑ l, coordGap (X i l) (X j l) ^ 2) ∨
         (∀ i j, dist i j ^ 2 = ∑ l, circularGap (X i l) (X j l) ^ 2)) →
        Slices e.law k (densityH k ρ (√k)) (α/(2*(k:ℝ))) (log β) b p a M →
        1 - e.square ≤ D * (pop W ^ (-(1 / 2 : ℝ)) + log β ^ (-(1 / 4 : ℝ))) := by
  have hd : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨β₀,D,hβ,hD,h⟩ := metric_reduction hc hd (one_le_densityH k ρ (√k)) hα hα' b hp ha hM
  refine ⟨β₀,D,hβ,hD,?_⟩
  intro L W _ _ _ _ X e β hb hL hinj hn hm hs
  exact h e β hb (density_geometry_euclidean hk hL hρ hinj hn hm) hs

end StatMech.SpinGlass.PowerLaw.Metric
