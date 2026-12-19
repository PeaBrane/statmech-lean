module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Contractions from a dilation identity on generators

Cauchy–Schwarz turns the Gram identity into an inequality relating a radius and its
square. Any positive excess over the initial norm would double at each squaring,
contradicting boundedness near zero. Apply this argument to finite combinations
before extending the dilation to the completion.
-/
@[expose] public section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech

private theorem bound_of_squaring {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hsq : ∀ r : ℝ, 0 < r → r < 1 → f r ^ 2 ≤ c * f (r * r))
    (hb : ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≤ C)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) : f r ≤ c := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    nlinarith [hsq r hr hr']
  have step (s : ℝ) (hs : 0 < s) (hs' : s < 1) : 2 * (f s - c) ≤ f (s * s) - c := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (f s - c), hsq s hs hs']
  have grow (n : ℕ) : 2 ^ n * (f r - c) ≤ f (r ^ (2 ^ n : ℕ)) - c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_mul, sq]
      linarith [step (r ^ (2 ^ n : ℕ)) (pow_pos hr _) (pow_lt_one₀ hr.le hr' (by positivity))]
  by_contra! h
  obtain ⟨C, hC⟩ := hb
  have ht := (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hr hr').comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have hu := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).atTop_mul_const
    (sub_pos.mpr h)
  obtain ⟨n, hn, hn'⟩ :=
    ((ht.eventually hC).and (hu.eventually (eventually_gt_atTop (C - c)))).exists
  exact hn'.not_ge ((grow n).trans (sub_le_sub_right hn c))

/-- A dilation rule on a total family extends to a contraction if its Gram matrix at
radius `r` is the mixed Gram matrix at `r²` and each orbit is bounded near zero. -/
theorem gram_contraction {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : X → H) (d : ℝ → X → H)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set H))
    (hsq : ∀ r : ℝ, 0 < r → r < 1 → ∀ x y, ⟪d r x, d r y⟫_ℂ = ⟪v x, d (r * r) y⟫_ℂ)
    (hb : ∀ x, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖d r x‖ ≤ C)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ ∀ x, T (v x) = d r x := by
  have dense : DenseRange (Finsupp.linearCombination ℂ v) := by
    rw [← Finsupp.range_linearCombination] at hd
    exact hd
  have bound (z : X →₀ ℂ) : ‖Finsupp.linearCombination ℂ (d r) z‖ ≤
      1 * ‖Finsupp.linearCombination ℂ v z‖ := by
    rw [one_mul]
    let w := fun s ↦ Finsupp.linearCombination ℂ (d s) z
    refine bound_of_squaring (norm_nonneg _) (fun s ↦ ‖w s‖) ?_ ?_ r hr hr'
    · intro s hs hs'
      have gram : ⟪w s, w s⟫_ℂ = ⟪Finsupp.linearCombination ℂ v z, w (s * s)⟫_ℂ := by
        simp only [w, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, hsq s hs hs']
      have h := norm_inner_le_norm (𝕜 := ℂ) (Finsupp.linearCombination ℂ v z) (w (s * s))
      rwa [← gram, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        sq_abs] at h
    · choose C hC using hb
      refine ⟨∑ i ∈ z.support, ‖z i‖ * C i, ?_⟩
      filter_upwards [(eventually_all_finset z.support).mpr fun i _ ↦ hC i] with s hs
      simp only [w, Finsupp.linearCombination_apply, Finsupp.sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hs i hi) (norm_nonneg _))
  refine ⟨_, LinearMap.opNorm_extendOfNorm_le dense zero_le_one bound, fun x ↦ ?_⟩
  simpa using LinearMap.extendOfNorm_eq dense ⟨1, bound⟩ (Finsupp.single x 1)

end StatMech
