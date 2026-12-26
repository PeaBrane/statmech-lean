module

public import StatMech.FK.Tiles.UniformReduction
public import StatMech.FK.Tiles.VacuumWinding
import Mathlib.Algebra.BigOperators.Field

/-!
# A one-sided comparison for the plane mixed difference

At fixed mesh, only the mixed numerator in units of the empty arrow partition has to
converge. A uniform upper bound on the torus normalisation in units of the plane one
suffices. We enlarge the denominator *after* obtaining the finite inputs from a placement.
This leaves the baseline and all leaf comparisons unchanged.
-/
@[expose] public section
noncomputable section
open Filter Real Topology
namespace StatMech.Tiles.TorusStencil

open Diagram

variable {lam c₀ A A₀ δ K D b : ℝ} {J n : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {t : TorusStencil} {w : ℂ}

/-- Only the root lower bound in the finite inputs depends on the normalisation. -/
theorem Supported.mono_B (h : t.Supported lam c₀ A δ K J n) (hb : t.B ≤ b) :
    ({ t with B := b } : TorusStencil).Supported lam c₀ A δ K J n := by
  obtain ⟨r, f, g, E, P, Q, G, β, hg, he, hi⟩ := h
  exact ⟨r, f, g, E, P, Q, G, β, hg, he, { hi with
    normalisation := hi.normalisation.trans (mul_le_mul_of_nonneg_right hb (exp_pos K).le) }⟩

/-- The comparison uses the empty arrow partition, even though the numerator of the
normalisation is a tilted loop sum. -/
theorem Placement.B_le_iff {T F : Flag t.M → ℝ} (z : t.Placement c₀ A δ K J n B u v T F)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (x : ℝ) :
    t.B ≤ x ↔ switchWeight lam ^ ((t.M : ℕ) ^ 2) * t.D.loopMass lam z.cap (t.D.rootTilt lam z.r) ≤
      x * ‖(empty t.M).value lam‖ := by
  have hp := norm_value_empty_pos (M := t.M) h₀ (by linarith [pi_pos])
  rw [← mul_le_mul_iff_left₀ hp, z.norm, rootNormalisation_mul_empty _ _ h₀ h₁]

/-- Winding loops increase the empty arrow partition. Consequently the tilted loop
ratio is an upper bound for the normalization in arrow units. -/
theorem Placement.B_le_loopRatio {T F : Flag t.M → ℝ} (z : t.Placement c₀ A δ K J n B u v T F)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    t.B ≤ t.D.loopRatio lam z.cap (t.D.rootTilt lam z.r) := by
  have hv := (exp_vacuumLog_lt_one z.polygon.even h₀ h₁).le
  have hp := z.positive h₀ h₁
  rw [z.norm, rootNormalisation, partition_mul_capMean_eq _ _ h₀ h₁] at hp ⊢
  exact mul_le_of_le_one_left (pos_of_mul_pos_right hp (exp_pos _).le).le hv

/-- The stencil of the normalised function uses one common denominator. -/
theorem mixed_div (Ξ : Option (Fin 2) → Bool → ℂ) (b : ℝ) :
    mixed (fun e a ↦ Ξ e a / (b : ℂ)) = mixed Ξ / (b : ℂ) := by
  simp only [mixed, Finset.sum_div, mul_div_assoc, add_div, sub_div]

/-- At a fixed mesh, `w` is the limiting mixed numerator in magnitude, and `b` is the
positive plane normalisation, common to the six evaluations. Only nonzero roots need
placements and comparison with `b * D`, and only for a nonzero limiting numerator. -/
def Dominated (c₀ A δ K : ℝ) (J n : ℕ) (B : FeatureCosts) (u v : ChargeList lam)
    (D b : ℝ) (w : ℂ) : Prop :=
  0 < b ∧ ∃ (seq : ℕ → TorusStencil) (tips fragments : ∀ k, Flag (seq k).M → ℝ),
    Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop ∧
    Tendsto (fun k ↦ ‖(seq k).root lam / (empty (seq k).M).value lam‖) atTop (𝓝 ‖w‖) ∧
    (w ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k)) ∧
        (seq k).B ≤ b * D)

/-- Convergence of the six arrow vacuum expectations suffices for the numerator. -/
theorem Dominated.of_probes (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hb : 0 < b)
    {seq : ℕ → TorusStencil} {tips fragments : ∀ k, Flag (seq k).M → ℝ}
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    {Ξ : Option (Fin 2) → Bool → ℂ}
    (hΞ : ∀ e a, Tendsto (fun k ↦ (seq k).probe lam e a) atTop (𝓝 (Ξ e a)))
    (hp : mixed Ξ ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k)) ∧
        (seq k).B ≤ b * D) :
    Dominated c₀ A δ K J n B u v D b (mixed Ξ) := by
  refine ⟨hb, seq, tips, fragments, hM, ?_, hp⟩
  have h := IsLimit.of_probes (T := fun k ↦ { seq k with B := 1 }) h₀ h₁ hM
    (B := 1) one_pos tendsto_const_nhds hΞ
  simpa only [denominator, root, mul_one, Complex.ofReal_one, div_one, norm_div] using h.converges

/-- It suffices to compare the tilted loop sums to the plane normalizer. The winding
correction for the empty torus is already included in the result. -/
theorem Dominated.of_loop_probes (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hb : 0 < b)
    {seq : ℕ → TorusStencil} {tips fragments : ∀ k, Flag (seq k).M → ℝ}
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    {Ξ : Option (Fin 2) → Bool → ℂ}
    (hΞ : ∀ e a, Tendsto (fun k ↦ (seq k).probe lam e a) atTop (𝓝 (Ξ e a)))
    (hp : mixed Ξ ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      ∃ z : (seq k).Placement c₀ A δ K J n B u v (tips k) (fragments k),
        (seq k).D.loopRatio lam z.cap ((seq k).D.rootTilt lam z.r) ≤ b * D) :
    Dominated c₀ A δ K J n B u v D b (mixed Ξ) := by
  refine of_probes (tips := tips) (fragments := fragments) h₀ h₁ hb hM hΞ fun h ↦ ?_
  filter_upwards [hp h] with k hk hr
  obtain ⟨z, hz⟩ := hk hr
  exact ⟨⟨z⟩, (z.B_le_loopRatio h₀ h₁).trans hz⟩

/-- Replace each finite normalisation by the same upper bound. The rescaled limit now
meets the hypotheses of the plane estimate. -/
theorem Dominated.approximated (z : Dominated c₀ A δ K J n B u v D b w)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ) (hD : 0 < D)
    (hf : ∀ (M : ℕ) [NeZero M] (E : Diagram M), E.ChargePartition u v →
      E.FeatureBounds lam c₀ A δ K n (B.P n) (B.Q lam n) (B.G lam n)) :
    Approximated lam c₀ A δ K J n (w / (b : ℂ) / (D : ℂ)) := by
  obtain ⟨hb, seq, tips, fragments, hM, hlim, hp⟩ := z
  let L := fun k ↦ (seq k).labeled (B.G lam n) (tips k) (fragments k)
  let S := fun k ↦ { L k with B := b * D }
  have hr (k) : (S k).root lam = (seq k).root lam := root_labeled ..
  refine ⟨S, ⟨hM, ?_, ?_⟩, fun hw ↦ ?_⟩
  · filter_upwards with k
    exact mul_pos (norm_value_empty_pos h₀ (by linarith [pi_pos])) (mul_pos hb hD)
  · rw [norm_div, norm_div, Complex.norm_of_nonneg hb.le, Complex.norm_of_nonneg hD.le]
    simp only [hr, denominator, div_div]
    simpa only [norm_div, div_div, S, L, labeled] using hlim.div_const (b * D)
  have hw' : w ≠ 0 := fun he ↦ hw (by simp [he])
  filter_upwards [hp hw'] with k hk hn
  rw [hr] at hn
  obtain ⟨⟨p⟩, hle⟩ := hk hn
  exact (p.supported h₀ h₁ hδ hf).mono_B hle

/-- **Uniform mixed difference saving with a one-sided denominator comparison.**
The factor `D` is fixed across meshes and probes. The threshold for the torus size may
depend on both. No limit or uniform lower comparison for the torus normalisations is needed. -/
theorem uniform_reduction_of_domination (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀)
    (hA : 0 ≤ A) (hA₀ : A₀ < A) (h : FeatureBudget lam c₀ A₀ B) (J : ℕ)
    (u v : ChargeList lam) :
    ∃ δ > 0, ∃ K₀ ≥ 0, ∀ K ≥ K₀, ∃ C > 0, ∀ D > 0,
      (∀ᶠ n in atTop, ∀ b w, Dominated c₀ A δ K J n B u v D b w →
        ‖w / (b : ℂ)‖ ≤ C * D * (n : ℝ) ^ (-2 - c₀ / 4)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ b w, Dominated c₀ A δ K J n B u v D b w →
        (n : ℝ) ^ 2 * ‖w / (b : ℂ)‖ < ε := by
  obtain ⟨δ, hδ, q⟩ := plane_power_saving h₀ h₁ hc₀ hA J
  obtain ⟨K₀, hK₀, hb⟩ := h.eventually_bounds h₀ h₁ hA₀ hδ u v
  refine ⟨δ, hδ, K₀, hK₀, fun K hK ↦ ?_⟩
  obtain ⟨C, hC, bound, small⟩ := q K
  refine ⟨C, hC, fun D hD ↦ ?_⟩
  have ev : ∀ᶠ n in atTop, ∀ b w, Dominated c₀ A δ K J n B u v D b w →
      Approximated lam c₀ A δ K J n (w / (b : ℂ) / (D : ℂ)) := by
    filter_upwards [hb] with n hn b w hw
    exact hw.approximated h₀ h₁ hδ hD fun M _ E p ↦
      hn K hK M E p (B.G lam n) fun _ _ ↦ ⟨rfl, rfl⟩
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · filter_upwards [ev, eventually_ge_atTop 2] with n e hn b w hw
    have hle := bound n hn _ (e b w hw)
    rw [norm_div, Complex.norm_of_nonneg hD.le, div_le_iff₀ hD, mul_right_comm] at hle
    exact hle
  filter_upwards [ev, small (ε / D) (div_pos hε hD)] with n e hs b w hw
  have hlt := hs _ (e b w hw)
  rw [norm_div, Complex.norm_of_nonneg hD.le, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right hD] at hlt
  exact hlt

end StatMech.Tiles.TorusStencil
