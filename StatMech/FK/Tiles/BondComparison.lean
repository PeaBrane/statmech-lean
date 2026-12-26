module

public import StatMech.FK.Tiles.SwitchCount
public import StatMech.FK.Tiles.LoopDensity
public import StatMech.FK.Tiles.Collars

/-!
# FK comparison for capped loops by a single-switch argument

The two extreme loop counts determine the exponent in the comparison. The proof works for
arbitrary caps, including after conditioning on any nonempty set of switch configurations.
For uniform applications the upper bound on the exponent must be independent of the size
of the diagram.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {lam : ℝ} {D : Diagram M} {cap : Flag M → Flag M}
  {σ : Tile M → Bool} {h : ℕ}

/-- The critical FK expectation on the graph of the reference smoothing. -/
def bondMean (lam : ℝ) (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (g : (Tile M → Bool) → ℝ) : ℝ :=
  D.fkSum lam cap σ univ g / D.fkSum lam cap σ univ 1

/-- A reference smoothing and caps with a bound on the deficit at full occupancy. -/
structure Reference (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (h : ℕ) : Prop where
  wall : ∀ f, D.wall (opp f) = D.wall f
  caps : D.Caps cap
  bound : D.deficit cap σ univ ≤ h

namespace Reference

variable (z : D.Reference cap σ h) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
include z h₀ h₁

/-- Comparison under conditioning on the same event in the two representations. -/
theorem conditional (S : Finset (Finset (Tile M))) (hS : S.Nonempty)
    (g : (Tile M → Bool) → ℝ) (hg : ∀ τ, 0 ≤ g τ) :
    D.capMean lam cap (switchOn σ S g) / D.capMean lam cap (switchOn σ S 1) ≤
      (2 * cos lam) ^ h * (D.fkSum lam cap σ S g / D.fkSum lam cap σ S 1) ∧
    D.fkSum lam cap σ S g / D.fkSum lam cap σ S 1 ≤
      (2 * cos lam) ^ h * (D.capMean lam cap (switchOn σ S g) /
        D.capMean lam cap (switchOn σ S 1)) := by
  have hc := loop_count_bounds z.wall z.caps z.bound
  exact D.capMean_cond_fkSum_bounds cap σ h₀ h₁ (fun A ↦ (hc A).1) (fun A ↦ (hc A).2) S hS g hg

/-- Comparison for an arbitrary nonnegative observable. -/
theorem comparison (g : (Tile M → Bool) → ℝ) (hg : ∀ τ, 0 ≤ g τ) :
    D.capMean lam cap g ≤ (2 * cos lam) ^ h * D.bondMean lam cap σ g ∧
    D.bondMean lam cap σ g ≤ (2 * cos lam) ^ h * D.capMean lam cap g := by
  have hc := loop_count_bounds z.wall z.caps z.bound
  exact D.capMean_fkSum_bounds cap σ h₀ h₁ (fun A ↦ (hc A).1) (fun A ↦ (hc A).2) g hg

/-- An upper estimate on the FK side gives an upper estimate in the capped law. -/
theorem transfer {X : (Tile M → Bool) → ℝ} {Y : ℝ} (hx : ∀ τ, 0 ≤ X τ)
    (hb : (2 * cos lam) ^ h * D.bondMean lam cap σ X ≤ Y) :
    D.capMean lam cap X ≤ Y := (z.comparison h₀ h₁ X hx).1.trans hb

/-- One collar with a fixed surrounding assignment. The comparison is used on each
conditional mean and once in the other direction on the marginal. -/
theorem collar {X : (Tile M → Bool) → ℝ} {R : Finset (Tile M)} {c : ℝ}
    (hx : ∀ τ, 0 ≤ X τ)
    (hb : ∀ η, let S := univ.filter fun A ↦ switchTrace Rᶜ (switched σ A) = η
               S.Nonempty → (2 * cos lam) ^ h * ((2 * cos lam) ^ h *
                 (D.fkSum lam cap σ S X / D.fkSum lam cap σ S 1)) ≤
                 exp c * D.bondMean lam cap σ X) :
    D.CollarBound lam cap R c X := by
  intro η
  let U := univ.filter fun τ ↦ switchTrace Rᶜ τ = η
  let S := univ.filter fun A ↦ switchTrace Rᶜ (switched σ A) = η
  by_cases hU : U.Nonempty
  · have hS : S.Nonempty := by
      obtain ⟨τ, hτ⟩ := hU
      obtain ⟨A, rfl⟩ := (switchEquiv σ).surjective τ
      exact ⟨A, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2⟩⟩
    have hsw (g : (Tile M → Bool) → ℝ) :
        D.capMean lam cap (switchOn σ S g) =
          (∑ τ ∈ U, D.capWeight lam cap τ * g τ) / ∑ τ, D.capWeight lam cap τ := by
      unfold capMean
      congr 1
      rw [show U = univ.filter (fun τ ↦ switchTrace Rᶜ τ = η) from rfl, sum_filter]
      apply sum_congr rfl
      intro τ _
      have he : switched σ ((switchEquiv σ).symm τ) = τ :=
        (switchEquiv σ).apply_symm_apply τ
      simp [switchOn, S, he, mul_ite]
    have hu : 0 < ∑ τ ∈ U, D.capWeight lam cap τ :=
      sum_pos (fun τ _ ↦ D.capWeight_pos cap h₀ h₁ τ) hU
    have cmp := (z.conditional h₀ h₁ S hS X hx).1
    rw [hsw, hsw, div_div_div_cancel_right₀ (D.sum_capWeight_pos cap h₀ h₁).ne'] at cmp
    simp only [Pi.one_apply, mul_one] at cmp
    have hd : 0 < (2 * cos lam) ^ h := by
      have := cos_pos_of_mem_Ioo (show lam ∈ Set.Ioo (-(π / 2)) (π / 2) from
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
      positivity
    apply (div_le_iff₀ hu).mp
    refine cmp.trans ((mul_le_mul_iff_right₀ hd).mp ?_)
    refine (hb η hS).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (z.comparison h₀ h₁ X hx).2 (exp_pos _).le
  · have he := not_nonempty_iff_eq_empty.mp hU
    rw [show univ.filter (fun τ ↦ switchTrace Rᶜ τ = η) = ∅ from he]
    simp

end Reference
end StatMech.Tiles.Diagram
