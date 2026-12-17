module

public import StatMech.Probability.Activation
public import StatMech.Finite.Product
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The interpolation step in the disordered XY comparison. For a normalized
correlation f with one varying coupling, g is Cov(O,b), c is Cov(O,b²) and
m is the bond mean. The covariance inequalities are hypotheses. -/
@[expose] public section
noncomputable section

open Finset
namespace StatMech.XY

/-- The one-edge differentiation identities and the two Ginibre signs. -/
def Response (f : ℝ → ℝ) : Prop :=
  ∃ g c m : ℝ → ℝ, ∀ t, 0 ≤ t →
    HasDerivAt f (g t) t ∧ HasDerivAt g (c t - 2 * m t * g t) t ∧
    0 ≤ g t ∧ 0 ≤ c t ∧ m t ≤ 1

private theorem change_deriv {p : ℝ} (hp : p < 1) :
    HasDerivAt (fun x ↦ Bond.rate x / 2) (1 / (2 * (1 - p))) p := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
    simpa using (hasDerivAt_id' p).const_sub 1
  unfold Bond.rate
  apply ((hd.log (sub_ne_zero.mpr hp.ne')).neg.div_const 2).congr_deriv
  have := sub_pos.mpr hp
  field_simp

/-- In the activation coordinate the curvature numerator is c + 2(1-m)g. -/
theorem Response.convex {f : ℝ → ℝ} (h : Response f) :
    ConvexOn ℝ (Set.Ico (0 : ℝ) 1) (fun p ↦ f (Bond.rate p / 2)) := by
  obtain ⟨g, c, m, H⟩ := h
  let k := fun p ↦ Bond.rate p / 2
  let d := fun p ↦ g (k p) / (2 * (1 - p))
  let dd := fun p ↦ (c (k p) + 2 * (1 - m (k p)) * g (k p)) / (2 * (1 - p)) ^ 2
  have hk (p : ℝ) (hp : p ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ k p :=
    div_nonneg (Bond.rate_nonneg ⟨hp.1, hp.2.le⟩) (by norm_num)
  have hd (p : ℝ) (hp : p ∈ Set.Ico (0 : ℝ) 1) :
      HasDerivAt (fun x ↦ f (k x)) (d p) p := by
    simpa only [d, k, Function.comp_def, mul_one_div] using
      (H _ (hk p hp)).1.comp p (change_deriv hp.2)
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := d) (f'' := dd) (convex_Ico 0 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) ?_ ?_
  · intro p hp
    have hp' := interior_subset hp
    have hpos := sub_pos.mpr hp'.2
    have hg := (H _ (hk p hp')).2.1.comp p (change_deriv hp'.2)
    have ha := ((hasDerivAt_id' p).const_sub 1).const_mul 2
    have hq := hg.div ha (by dsimp; positivity)
    apply HasDerivAt.hasDerivWithinAt
    apply hq.congr_deriv
    dsimp [dd]
    field_simp
    ring
  · intro p hp
    obtain ⟨_, _, hg, hc, hm⟩ := H _ (hk p (interior_subset hp))
    exact div_nonneg (add_nonneg hc (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hm)) hg)) (sq_nonneg _)

variable {Ω : Type*} [Fintype Ω]

/-- The effective coupling uses the Laplace transform of the original disorder law. -/
def effective (μ : Weight Ω) (K : Ω → ℝ) : ℝ :=
  -Real.log (μ.expect (fun i ↦ Real.exp (-(2 * K i)))) / 2

theorem effective_eq (μ : Weight Ω) (K : Ω → ℝ) :
    effective μ K = Bond.rate (μ.expect (fun i ↦ Bond.activation (2 * K i))) / 2 := by
  unfold effective Bond.rate
  simp only [Weight.expect_prob, Bond.activation, mul_sub, mul_one, sum_sub_distrib,
    Weight.sum_prob, sub_sub_cancel]

/-- Jensen's inequality for quenched normalized correlations with one random edge. -/
theorem one_edge_comparison {f : ℝ → ℝ} (h : Response f) (μ : Weight Ω)
    (K : Ω → ℝ) (hK : ∀ i, 0 ≤ K i) :
    f (effective μ K) ≤ μ.expect (fun i ↦ f (K i)) := by
  have hj := h.convex.map_sum_le (w := μ.prob) (p := fun i ↦ Bond.activation (2 * K i))
    (fun i _ ↦ μ.prob_nonneg i) μ.sum_prob
    (fun i _ ↦ Bond.activation_mem (by have := hK i; positivity))
  rw [effective_eq]
  simpa only [Weight.expect_prob, smul_eq_mul, Bond.rate_activation, mul_div_cancel_left₀
    _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hj

theorem effective_nonneg (μ : Weight Ω) (K : Ω → ℝ) (hK : ∀ i, 0 ≤ K i) :
    0 ≤ effective μ K := by
  rw [effective_eq]
  apply div_nonneg _ (by norm_num)
  apply Bond.rate_nonneg
  constructor
  · rw [← μ.expect_const (0 : ℝ)]
    exact μ.expect_mono fun i ↦ (Bond.activation_mem (by have := hK i; positivity)).1
  · rw [← μ.expect_const (1 : ℝ)]
    exact μ.expect_mono fun _ ↦ (Bond.activation_lt_one _).le

/-- Independent finite disorder, with possibly different laws and strengths on each edge.
The observable is already thermally normalized before the disorder average. -/
theorem independent_comparison {E : Type*} [DecidableEq E] [Fintype E]
    (μ : E → Weight Ω) (K : E → Ω → ℝ) (hK : ∀ e i, 0 ≤ K e i)
    (F : (E → ℝ) → ℝ)
    (hF : ∀ e x, (∀ j, 0 ≤ x j) → Response (fun t ↦ F (Function.update x e t))) :
    F (fun e ↦ effective (μ e) (K e)) ≤
      (Weight.product μ).expect (fun ω ↦ F (fun e ↦ K e (ω e))) := by
  let k := fun e (_ : Ω) ↦ effective (μ e) (K e)
  have h := Weight.independent_comparison μ μ (Set.Ici 0) k K
    (fun e _ ↦ effective_nonneg _ _ (hK e)) hK F fun e x hx ↦ by
      simpa only [k, Weight.expect_const] using one_edge_comparison (hF e x hx) (μ e) _ (hK e)
  simpa only [k, Weight.expect_const] using h

end StatMech.XY
