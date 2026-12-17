module

public import StatMech.XY.Comparison
public import StatMech.Finite.Bernoulli
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The bond dilution comparison between two densities. -/
@[expose] public section
noncomputable section
namespace StatMech.XY

/-- Strength after retaining a fraction r of occupied edges in the activation coordinate. -/
def thinned (r β : ℝ) : ℝ := Bond.rate (r * Bond.activation (2 * β)) / 2

theorem effective_bernoulli (r : Set.Icc (0 : ℝ) 1) (β : ℝ) :
    effective (Weight.bernoulli r) (fun b ↦ if b then β else 0) = thinned r β := by
  rw [effective_eq, Weight.bernoulli_expect]
  simp [thinned, Bond.activation]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Quenched response of a bond-diluted graph with a common present-edge coupling. -/
def diluted (F : (E → ℝ) → ℝ) (p : Set.Icc (0 : ℝ) 1) (β : ℝ) : ℝ :=
  (Weight.product (fun _ : E ↦ Weight.bernoulli p)).expect
    (fun ω ↦ F (fun e ↦ if ω e then β else 0))

/-- Compare two bond densities, including p = 0 and q = 1. Only the one-edge
response hypotheses on the normalized observable are required. -/
theorem dilution_comparison (F : (E → ℝ) → ℝ)
    (hF : ∀ e x, (∀ j, 0 ≤ x j) → Response (fun t ↦ F (Function.update x e t)))
    {p q : Set.Icc (0 : ℝ) 1} (hpq : p ≤ q) (hq : 0 < q.val) {β : ℝ} (hβ : 0 ≤ β) :
    diluted F q (thinned (p.val / q.val) β) ≤ diluted F p β := by
  let r : Set.Icc (0 : ℝ) 1 := ⟨p.val / q.val, div_nonneg p.property.1 hq.le,
    (div_le_one hq).mpr hpq⟩
  let K := fun b : Bool ↦ if b then β else 0
  have hK (b : Bool) : 0 ≤ K b := by
    cases b
    · exact le_rfl
    · exact hβ
  have ht : 0 ≤ thinned r β := by
    rw [← effective_bernoulli]
    exact effective_nonneg _ _ hK
  refine Weight.independent_comparison (fun _ : E ↦ Weight.bernoulli q)
    (fun _ ↦ Weight.bernoulli p) (Set.Ici 0) (fun _ b ↦ if b then thinned r β else 0)
    (fun _ ↦ K) ?_ (fun _ ↦ hK) F ?_
  · intro _ b
    cases b
    · exact le_rfl
    · exact ht
  intro i z hz
  let f := fun t ↦ F (Function.update z i t)
  have h : f (effective (Weight.bernoulli r) K) ≤
      (Weight.bernoulli r).expect (fun b ↦ f (K b)) :=
    one_edge_comparison (hF i z hz) _ _ hK
  unfold K at h ⊢
  rw [effective_bernoulli, Weight.bernoulli_expect] at h
  rw [Weight.bernoulli_expect, Weight.bernoulli_expect]
  change q.val * f (thinned r β) + (1 - q.val) * f 0 ≤ p.val * f β + (1 - p.val) * f 0
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left h hq.le) _) ?_
  dsimp [r]
  field_simp
  exact le_of_eq (by ring)

end StatMech.XY
