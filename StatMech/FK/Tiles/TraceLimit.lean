module

public import StatMech.FK.Tiles.PlaneDomination
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local insertions in the large torus limit

At fixed mesh a finite collection of marked strands can be traced in a growing window.
If each trace eventually closes almost surely in the plane, convergence on each fixed
window suffices for bounded insertions read on success. The window is chosen before
the torus size. The two finite laws below distinguish the all-loop normalisation from
the unprojected arrow vacuum.
-/
@[expose] public section
noncomputable section
open Filter Finset Real Topology MeasureTheory Classical
namespace StatMech.Tiles

/-- A probability mass function on a finite configuration space. -/
structure FiniteLaw (S : Type*) [Fintype S] where
  prob : S → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

namespace FiniteLaw

variable {S : Type*} [Fintype S]

/-- Complex expectation under a probability mass function. -/
def mean (P : FiniteLaw S) (f : S → ℂ) : ℂ := ∑ x, (P.prob x : ℂ) * f x

/-- Normalise a nonnegative weight with positive partition function. -/
def ofWeights (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (hz : 0 < ∑ x, w x) : FiniteLaw S where
  prob x := w x / ∑ y, w y
  nonneg x := div_nonneg (hw x) hz.le
  total := by rw [← sum_div, div_self hz.ne']

theorem mean_ofWeights (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (hz : 0 < ∑ x, w x) (f : S → ℂ) :
    (ofWeights w hw hz).mean f = (∑ x, (w x : ℂ) * f x) / ((∑ x, w x : ℝ) : ℂ) := by
  simp only [mean, ofWeights, Complex.ofReal_div, div_mul_eq_mul_div, sum_div]

theorem mean_sum {ι : Type*} (P : FiniteLaw S) (s : Finset ι) (f : ι → S → ℂ) :
    P.mean (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, P.mean (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

theorem dist_mean_le (P : FiniteLaw S) (f g : S → ℂ) (e : S → ℝ)
    (h : ∀ x, ‖f x - g x‖ ≤ e x) :
    dist (P.mean f) (P.mean g) ≤ ‖P.mean fun x ↦ (e x : ℂ)‖ := by
  rw [dist_eq_norm, mean, mean, mean, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ x, (P.prob x : ℂ) * e x) = ((∑ x, P.prob x * e x : ℝ) : ℂ) := by simp
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  refine (sum_le_sum fun x _ ↦ ?_).trans (le_abs_self _)
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (P.nonneg x)]
  exact mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

end FiniteLaw

variable {S : ℕ → Type*} [∀ k, Fintype (S k)] {Ω : Type*} [MeasurableSpace Ω]
  {P : ∀ k, FiniteLaw (S k)} {μ : Measure Ω}

/-- The finite and plane restrictions to a window have the same finite alphabet.
Convergence is required only for tests at a fixed window size. -/
structure CylinderLimit (P : ∀ k, FiniteLaw (S k)) (μ : Measure Ω) where
  Window : ℕ → Type
  finite : ∀ r, Finite (Window r)
  box : ∀ r k, S k → Window r
  plane : ∀ r, Ω → Window r
  measurable : ∀ r (g : Window r → ℂ), AEStronglyMeasurable (fun ω ↦ g (plane r ω)) μ
  tendsto : ∀ r (g : Window r → ℂ),
    Tendsto (fun k ↦ (P k).mean fun x ↦ g (box r k x)) atTop (𝓝 (∫ ω, g (plane r ω) ∂μ))

/-- A common local rule reads the observable when all marked strands have closed.
The size bound is uniform in the torus size, but may depend on the mesh and drawing. -/
structure LocalTrace (L : CylinderLimit P μ) (F : ∀ k, S k → ℂ) (f : Ω → ℂ) where
  marks : ℕ
  closed : ∀ r, Fin marks → L.Window r → Prop
  read : ∀ r, L.Window r → ℂ
  closes : ∀ i, ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, closed r i (L.plane r ω)
  correct : ∀ r, ∀ᶠ k in atTop, ∀ x, (∀ i, closed r i (L.box r k x)) →
    F k x = read r (L.box r k x)
  correct_plane : ∀ r, ∀ᵐ ω ∂μ, (∀ i, closed r i (L.plane r ω)) → f ω = read r (L.plane r ω)
  bound : ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ k in atTop, ∀ x, ‖F k x‖ ≤ C) ∧ ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C

namespace LocalTrace

variable {L : CylinderLimit P μ} {F : ∀ k, S k → ℂ} {f : Ω → ℂ} (T : LocalTrace L F f)

/-- The finitely many marks close simultaneously, with no independence assumption. -/
theorem all_close : ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, ∀ i, T.closed r i (L.plane r ω) := by
  filter_upwards [ae_all_iff.mpr T.closes] with ω hω using eventually_all.mpr hω

/-- The plane observable is integrable even if its values on nonclosing traces were
specified arbitrarily. -/
theorem integrable [IsProbabilityMeasure μ] (T : LocalTrace L F f) : Integrable f μ := by
  obtain ⟨C, -, -, hf⟩ := T.bound
  refine (integrable_const C).mono' ?_ hf
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun r ↦ L.measurable r (T.read r)) ?_
  filter_upwards [T.all_close, ae_all_iff.mpr T.correct_plane] with ω hω hc
  exact tendsto_const_nhds.congr' (hω.mono fun r hr ↦ hc r hr)

private def penalty (C : ℝ) (r : ℕ) (w : L.Window r) : ℝ := if ∀ i, T.closed r i w then 0 else C

private theorem penalty_tendsto [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun r ↦ ∫ ω, (T.penalty C r (L.plane r ω) : ℂ) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℂ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun r ↦ L.measurable r (fun w ↦ (T.penalty C r w : ℂ))) (integrable_const C) ?_ ?_
  · intro r
    filter_upwards with ω
    dsimp [penalty]
    split <;> simp [abs_of_nonneg hC, hC]
  filter_upwards [T.all_close] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with r hr
  simp [penalty, hr]

/-- All sufficiently large fixed windows have arbitrarily small failure probability
on sufficiently large tori. The torus threshold may depend on the window. -/
theorem rare_failure [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ k in atTop,
      (∑ x, if ∀ i, T.closed r i (L.box r k x) then 0 else (P k).prob x) < ε := by
  have h := (T.penalty_tendsto zero_le_one).norm
  rw [norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with r hr
  have ht := (L.tendsto r (fun w ↦ (T.penalty 1 r w : ℂ))).norm
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  have eq : (P k).mean (fun x ↦ (T.penalty 1 r (L.box r k x) : ℂ)) =
      ((∑ x, if ∀ i, T.closed r i (L.box r k x) then 0 else (P k).prob x : ℝ) : ℂ) := by
    rw [FiniteLaw.mean, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp [penalty]
    split <;> simp
  rw [eq, Complex.norm_real, Real.norm_eq_abs] at hk
  exact lt_of_le_of_lt (le_abs_self _) hk

/-- **Transfer from fixed cylinders to bounded traced insertions.** Failure contributes
at most the uniform bound times a cylinder probability. For each tolerance we first choose
a window with small plane error, then take a sufficiently large torus for that window. -/
theorem tendsto [IsProbabilityMeasure μ] (T : LocalTrace L F f) :
    Tendsto (fun k ↦ (P k).mean (F k)) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨C, hC, hF, hf⟩ := T.bound
  let ok (r : ℕ) (w : L.Window r) := ∀ i, T.closed r i w
  let g (r : ℕ) (w : L.Window r) := if ok r w then T.read r w else 0
  let err := T.penalty C
  have hg : Tendsto (fun r ↦ ∫ ω, g r (L.plane r ω) ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun r ↦ L.measurable r (g r)) (integrable_const C) ?_ ?_
    · intro r
      filter_upwards [hf, T.correct_plane r] with ω hb hr
      by_cases h : ok r (L.plane r ω)
      · simpa only [g, ite_eq_left h, ← hr h] using hb
      · simpa only [g, ite_eq_right h, norm_zero] using hC
    filter_upwards [T.all_close, ae_all_iff.mpr T.correct_plane] with ω hω hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with r hr
    exact (hc r hr).trans (ite_eq_left (show ok r (L.plane r ω) from hr)).symm
  have he := T.penalty_tendsto hC
  have htotal := he.norm.add (hg.dist (tendsto_const_nhds (x := ∫ ω, f ω ∂μ)))
  simp only [dist_self, norm_zero, add_zero] at htotal
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := (htotal.eventually (gt_mem_nhds hε)).exists
  have ht := (L.tendsto r (fun w ↦ (err r w : ℂ))).norm.add
    ((L.tendsto r (g r)).dist (tendsto_const_nhds (x := ∫ ω, f ω ∂μ)))
  filter_upwards [ht.eventually (gt_mem_nhds hr), T.correct r, hF] with k hk hc hb
  refine lt_of_le_of_lt ((dist_triangle _ ((P k).mean fun x ↦ g r (L.box r k x)) _).trans
    (add_le_add (FiniteLaw.dist_mean_le _ _ _ (fun x ↦ err r (L.box r k x)) ?_) le_rfl)) hk
  intro x
  by_cases h : ∀ i, T.closed r i (L.box r k x)
  · simp [g, ok, err, penalty, h, hc x h]
  · simpa [g, ok, err, penalty, h] using hb x

end LocalTrace

namespace Diagram

variable {M : ℕ} [NeZero M] {lam : ℝ}

private theorem cos_pos_range (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : 0 < cos lam :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- The probability law used for capped means, including the empty all-loop law. -/
def capLaw (D : Diagram M) (cap : Flag M → Flag M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    FiniteLaw (Tile M → Bool) :=
  .ofWeights (D.capWeight lam cap) (fun σ ↦ (D.capWeight_pos cap h₀ h₁ σ).le)
    (D.sum_capWeight_pos cap h₀ h₁)

theorem capLaw_mean (D : Diagram M) (cap : Flag M → Flag M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (g : (Tile M → Bool) → ℝ) :
    (D.capLaw cap h₀ h₁).mean (fun σ ↦ (g σ : ℂ)) = (D.capMean lam cap g : ℂ) := by
  rw [capLaw, FiniteLaw.mean_ofWeights, capMean]
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Reweight the empty all-loop law by the change in loop count and a local tilt. -/
def loopInsertion (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M)
    (g : (Tile M → Bool) → ℝ) (σ : Tile M → Bool) : ℝ :=
  (2 * cos lam) ^ D.loops cap σ * g σ / (2 * cos lam) ^ (empty M).loops id σ

theorem mean_loopInsertion (D : Diagram M) (cap : Flag M → Flag M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (g : (Tile M → Bool) → ℝ) :
    ((empty M).capLaw id h₀ h₁).mean (fun σ ↦ (D.loopInsertion lam cap g σ : ℂ)) =
      (D.loopRatio lam cap g : ℂ) := by
  rw [capLaw_mean, capMean_eq_loopMass_div _ _ h₀ h₁, loopRatio]
  have hc := cos_pos_range h₀ h₁
  congr 2
  refine sum_congr rfl fun σ _ ↦ ?_
  exact mul_div_cancel₀ _ (by positivity)

/-- The empty orientation sum at fixed switches, with the common tile coefficients omitted.
Each essential loop carries weight two. -/
def arrowVacuum (lam : ℝ) (σ : Tile M → Bool) : ℝ :=
  (2 * cos lam) ^ (empty M).loops id σ * (cos lam)⁻¹ ^ windingCount σ

theorem arrowVacuum_pos (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (σ : Tile M → Bool) :
    0 < arrowVacuum lam σ := by
  have hc := cos_pos_range h₀ h₁
  unfold arrowVacuum
  positivity

/-- The unprojected arrow law on switches. Its identification with the arrow sum
uses even side length in `mean_arrowInsertion`. -/
def arrowLaw (M : ℕ) [NeZero M] (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    FiniteLaw (Tile M → Bool) :=
  .ofWeights (arrowVacuum lam) (fun σ ↦ (arrowVacuum_pos h₀ h₁ σ).le)
    (sum_pos (fun σ _ ↦ arrowVacuum_pos h₀ h₁ σ) univ_nonempty)

/-- An inserted orientation sum relative to the empty one, at fixed switches. -/
def arrowInsertion (D : Diagram M) (lam : ℝ) (σ : Tile M → Bool) : ℂ :=
  (∑ c : Flag M → Bool, if D.Valid σ c then ∏ f, D.flagWeight lam σ f (c f) else 0) /
    (arrowVacuum lam σ : ℂ)

theorem mean_arrowInsertion (D : Diagram M) (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    (arrowLaw M h₀ h₁).mean (D.arrowInsertion lam) = D.value lam / (empty M).value lam := by
  have hs : (switchWeight lam : ℂ) ^ (M ^ 2) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (switchWeight_pos h₀ (by linarith [pi_pos])).ne')
  rw [arrowLaw, FiniteLaw.mean_ofWeights, D.value_eq, ← mul_sum,
    value_empty_eq_loopMass he (cos_pos_range h₀ h₁), Complex.ofReal_mul, Complex.ofReal_pow,
    mul_div_mul_left _ _ hs]
  congr 1
  refine sum_congr rfl fun σ _ ↦ ?_
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (arrowVacuum_pos h₀ h₁ σ).ne')

/-- Sum of the relative insertions over both choices of marked steps. -/
def pathInsertion (D : Diagram M) (lam : ℝ) (v : Tile M) (l m : List ℤ) (σ : Tile M → Bool) : ℂ :=
  ∑ i : Fin l.length, ∑ j : Fin m.length,
    ((D.mark lam v (l.take i) l[i]).mark lam v (m.take j) m[j]).arrowInsertion lam σ

theorem mean_pathInsertion (D : Diagram M) (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (v : Tile M) (l m : List ℤ) :
    (arrowLaw M h₀ h₁).mean (D.pathInsertion lam v l m) =
      D.twoPaths lam v l m / (empty M).value lam := by
  unfold pathInsertion twoPaths
  simp only [FiniteLaw.mean_sum, mean_arrowInsertion _ he h₀ h₁, sum_div]

end Diagram

namespace TorusStencil

open Diagram

variable {lam c₀ A δ K b : ℝ} {J n : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {seq : ℕ → TorusStencil} {tips fragments : ∀ k, Flag (seq k).M → ℝ}
  {cap : ∀ k, Flag (seq k).M → Flag (seq k).M} {r : ℕ → ℕ}

/-- The two-path insertion at one of the six probes, before averaging over switches. -/
def probeInsertion (t : TorusStencil) (lam : ℝ) (e : Option (Fin 2)) (a : Bool) :
    (Tile t.M → Bool) → ℂ :=
  t.D.pathInsertion lam t.v (e.elim t.l fun i ↦ t.l ++ [t.a i, t.a i])
    (if a then t.m ++ [t.b, t.b] else t.m)

theorem mean_probeInsertion (t : TorusStencil) (he : Even (t.M : ℕ))
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (e : Option (Fin 2)) (a : Bool) :
    (arrowLaw t.M h₀ h₁).mean (t.probeInsertion lam e a) = t.probe lam e a :=
  t.D.mean_pathInsertion he h₀ h₁ t.v _ _

/-- A positive limiting loop mass gives the same comparison factor two for every
drawing. The threshold for the torus size may depend on the drawing. -/
theorem Dominated.of_mass_limit (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hb : 0 < b)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    {Ξ : Option (Fin 2) → Bool → ℂ}
    (hΞ : ∀ e a, Tendsto (fun k ↦ (seq k).probe lam e a) atTop (𝓝 (Ξ e a)))
    (hm : Tendsto (fun k ↦ (seq k).D.loopRatio lam (cap k) ((seq k).D.rootTilt lam (r k)))
      atTop (𝓝 b))
    (hp : mixed Ξ ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      ∃ z : (seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k),
        z.cap = cap k ∧ z.r = r k) :
    Dominated c₀ A δ K J n B u v 2 b (mixed Ξ) := by
  refine of_loop_probes (tips := tips) (fragments := fragments) h₀ h₁ hb hM hΞ fun hw ↦ ?_
  filter_upwards [hp hw, hm.eventually (gt_mem_nhds (show b < b * 2 by linarith))]
    with k hk hlt hn
  obtain ⟨z, hz, hr⟩ := hk hn
  exact ⟨z, by rw [hz, hr]; exact hlt.le⟩

/-- **Domination from local traces at a fixed mesh.** Both laws must converge locally
to the plane law. The tilt must use the same caps and cutoff as the eventual placements.
Neither cylinder convergence nor the closure and agreement rules for the physical
insertions are asserted here. -/
theorem Dominated.of_traces [IsProbabilityMeasure μ] (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (he : ∀ᶠ k in atTop, Even ((seq k).M : ℕ))
    (L : CylinderLimit (fun k ↦ (empty (seq k).M).capLaw id h₀ h₁) μ)
    (V : CylinderLimit (fun k ↦ arrowLaw (seq k).M h₀ h₁) μ)
    {g : Ω → ℝ} {f : Option (Fin 2) → Bool → Ω → ℂ}
    (hb : 0 < ∫ ω, g ω ∂μ)
    (mass : LocalTrace L (fun k σ ↦
      ((seq k).D.loopInsertion lam (cap k) ((seq k).D.rootTilt lam (r k)) σ : ℂ))
      (fun ω ↦ (g ω : ℂ)))
    (probes : ∀ e a, LocalTrace V (fun k ↦ (seq k).probeInsertion lam e a) (f e a))
    (hp : mixed (fun e a ↦ ∫ ω, f e a ω ∂μ) ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      ∃ z : (seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k),
        z.cap = cap k ∧ z.r = r k) :
    Dominated c₀ A δ K J n B u v 2 (∫ ω, g ω ∂μ) (mixed fun e a ↦ ∫ ω, f e a ω ∂μ) := by
  refine of_mass_limit (tips := tips) (fragments := fragments) (cap := cap) (r := r)
    h₀ h₁ hb hM ?_ ?_ hp
  · intro e a
    refine (probes e a).tendsto.congr' ?_
    filter_upwards [he] with k hk using (seq k).mean_probeInsertion hk h₀ h₁ e a
  have hm := mass.tendsto
  rw [integral_complex_ofReal] at hm
  simpa only [Function.comp_def, mean_loopInsertion _ _ h₀ h₁, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hm

end TorusStencil
end StatMech.Tiles
