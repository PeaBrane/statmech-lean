module

public import StatMech.FK.Tiles.RootDensity

/-!
# Lower density for the capped switch law

Step 7 of [the leaf estimate](https://doi.org/10.5281/zenodo.25583534) uses the lower
collar comparison. Passing from the FK law to the capped law costs three comparisons.
Forgetting switches on either side of the collar costs nothing.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
  {σ : Tile M → Bool} {m : ℕ} {lam C : ℝ} {I R : Finset (Tile M)}

/-- Compare the two marginal events in one direction and the joint event in the other.
No division by a pattern probability is necessary. -/
theorem Reference.traceLower (ref : D.Reference cap σ m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hC : 0 ≤ C) (h : TraceLower (D.bondMean lam cap σ) I R C) :
    TraceLower (D.capMean lam cap) I R (((2 * cos lam) ^ m) ^ 3 * C) := by
  intro η ξ
  let X := fun τ ↦ if switchTrace I τ = ξ then (1 : ℝ) else 0
  let Y := fun τ ↦ if switchTrace Rᶜ τ = η then (1 : ℝ) else 0
  let Z := fun τ ↦ if switchTrace Rᶜ τ = η ∧ switchTrace I τ = ξ then (1 : ℝ) else 0
  have hx : ∀ τ, 0 ≤ X τ := fun _ ↦ ite_nonneg zero_le_one le_rfl
  have hy : ∀ τ, 0 ≤ Y τ := fun _ ↦ ite_nonneg zero_le_one le_rfl
  have hz : ∀ τ, 0 ≤ Z τ := fun _ ↦ ite_nonneg zero_le_one le_rfl
  have hX := (ref.comparison h₀ h₁ X hx).1
  have hY := (ref.comparison h₀ h₁ Y hy).1
  have hZ := (ref.comparison h₀ h₁ Z hz).2
  refine (mul_le_mul hX hY (capMean_nonneg h₀ h₁ cap hy)
    ((capMean_nonneg h₀ h₁ cap hx).trans hX)).trans ?_
  rw [mul_mul_mul_comm, ← sq]
  refine (mul_le_mul_of_nonneg_left ((h η ξ).trans (mul_le_mul_of_nonneg_left hZ hC))
    (sq_nonneg _)).trans_eq ?_
  change _ = _ * D.capMean lam cap Z
  ring

private theorem capMean_mem {α : Type*} [DecidableEq α] (f : (Tile M → Bool) → α)
    (s : Finset α) :
    D.capMean lam cap (fun τ ↦ if f τ ∈ s then 1 else 0) =
      ∑ x ∈ s, D.capMean lam cap (fun τ ↦ if f τ = x then 1 else 0) := by
  unfold capMean
  rw [← sum_div, sum_comm]
  simp [mul_ite]

/-- Lower density extends from individual trace pairs to arbitrary events on each trace. -/
theorem TraceLower.cap_events (h : TraceLower (D.capMean lam cap) I R C)
    (s t : Finset (Tile M → Bool)) :
    D.capMean lam cap (fun τ ↦ if switchTrace I τ ∈ s then 1 else 0) *
      D.capMean lam cap (fun τ ↦ if switchTrace Rᶜ τ ∈ t then 1 else 0) ≤
    C * D.capMean lam cap
      (fun τ ↦ if switchTrace Rᶜ τ ∈ t ∧ switchTrace I τ ∈ s then 1 else 0) := by
  have joint := capMean_mem (D := D) (lam := lam) (cap := cap)
    (fun τ ↦ (switchTrace Rᶜ τ, switchTrace I τ)) (t ×ˢ s)
  simp only [mem_product, sum_product, Prod.mk.injEq] at joint
  rw [joint, capMean_mem, capMean_mem, mul_sum, mul_sum]
  refine sum_le_sum fun η _ ↦ ?_
  rw [sum_mul, mul_sum]
  exact sum_le_sum fun ξ _ ↦ h η ξ

/-- Read a new configuration on a possibly smaller torus. Its two traces must each
depend only on the corresponding original trace, so forgetting cannot mix the two sides. -/
theorem TraceLower.cap_reading {N : ℕ} [NeZero N] {J S : Finset (Tile N)}
    (h : TraceLower (D.capMean lam cap) I R C) (f : (Tile M → Bool) → Tile N → Bool)
    (hi : ∀ τ, switchTrace J (f (switchTrace I τ)) = switchTrace J (f τ))
    (ho : ∀ τ, switchTrace Sᶜ (f (switchTrace Rᶜ τ)) = switchTrace Sᶜ (f τ)) :
    TraceLower (fun X ↦ D.capMean lam cap (X ∘ f)) J S C := by
  intro η ξ
  simpa only [Function.comp_apply, mem_filter, mem_univ, true_and, hi, ho] using!
    h.cap_events (univ.filter fun τ ↦ switchTrace J (f τ) = ξ)
      (univ.filter fun τ ↦ switchTrace Sᶜ (f τ) = η)

omit [NeZero M] in
private theorem trace_restrict {J : Finset (Tile M)} (h : J ⊆ I) (τ : Tile M → Bool) :
    switchTrace J (switchTrace I τ) = switchTrace J τ := by
  funext x
  by_cases hx : x ∈ J
  · simp [switchTrace, hx, h hx]
  · simp [switchTrace, hx]

/-- Enlarging the collar by discarding interior or exterior switches preserves the cost. -/
theorem TraceLower.cap_mono {J S : Finset (Tile M)}
    (h : TraceLower (D.capMean lam cap) I R C) (hi : J ⊆ I) (ho : R ⊆ S) :
    TraceLower (D.capMean lam cap) J S C := by
  exact h.cap_reading id (trace_restrict hi) (trace_restrict (compl_le_compl ho))

/-- The fixed-pattern test for the normalized cap weights, with a common log cost
covering the comparison constant. This includes conditioning on fewer exterior switches. -/
theorem TraceLower.cap_lowerDensity {J S : Finset (Tile M)} {c : ℝ}
    (h : TraceLower (D.capMean lam cap) I R C) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hc : C ≤ exp c) (hi : J ⊆ I) (ho : R ⊆ S) :
    LowerDensity (fun τ ↦ D.capWeight lam cap τ / ∑ υ, D.capWeight lam cap υ) J S c := by
  rw [lowerDensity_iff]
  have eq : (fun g ↦ ∑ τ, (D.capWeight lam cap τ / ∑ υ, D.capWeight lam cap υ) * g τ) =
      D.capMean lam cap := by
    funext g
    simp only [capMean, div_mul_eq_mul_div, sum_div]
  rw [eq]
  intro η ξ
  exact (h.cap_mono hi ho η ξ).trans (mul_le_mul_of_nonneg_right hc
    (capMean_nonneg h₀ h₁ cap fun _ ↦ ite_nonneg zero_le_one le_rfl))

end StatMech.Tiles.Diagram
