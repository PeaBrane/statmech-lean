module

public import StatMech.FK.Tiles.PointDensity

/-!
# Upper comparison at a slit tip

The diameter cutoff in the leaf observable puts every counted strand in a square
about the terminal flag. A screening estimate between that square and the exterior
of the doubled box pays for one FK collar. The two changes of law cost a further
factor of the fugacity to the power `2 * n`.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram
open Occupation

variable {M r n : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {lam C c : ℝ}

/-- The tip branch of `rootFactor_local` uses the crossing window for every counted arc. -/
theorem tipFactor_local (hD : D.Regular r) (lam : ℝ) (t : Flag M) :
    SwitchLocal (cutoffBox r (.inl t.1)) (D.tipFactor lam r t) :=
  rootFactor_local hD lam (.inr t)

/-- A barrier bounds the conditional FK mean on every exterior switch trace.
The screening test may detach one vertex, but the FK mass uses the original network. -/
theorem traceBound_of_barrier {σ : Tile M → Bool} {I O : Finset (Tile M)}
    {X : (Tile M → Bool) → ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hx : ∀ τ, 0 ≤ X τ)
    (hX : SwitchLocal I X) (disj : Disjoint I O)
    (bar : Barrier (D.network cap σ) (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) I O C) :
    D.TraceBound lam cap σ O X (C * D.bondMean lam cap σ X) := by
  obtain ⟨key, good, sp, h⟩ := bar.split
  have hd := TorusStencil.fugacity h₀ h₁
  have pos (A) : 0 < (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) A := by
    simpa [fkSum] using D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)
  have hC := pos_of_mul_pos_left ((table_pos pos disj univ univ).trans_le h)
    (sum_nonneg fun A _ ↦ (pos A).le)
  apply traceBound_of_corners h₀ h₁ hx hX disj
  exact corners_of_screen pos
    ((D.network cap σ).fkMass_fkg (fun _ ↦ zero_le_one.trans hd) (one_le_pow₀ hd)) sp hC.le h

/-- Uniform screening at the tips gives the collar field of `SlitEstimates`.
Regularity already implies a positive radius. Cap validity and the bound on the
reference exponent enter when applying `TipCollars.product`. -/
theorem Regular.tipCollars_of_barrier (hD : D.Regular r) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (bar : ∀ t ∈ D.tipEnds, Barrier (D.network cap (checker hD.even 0))
      (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) (cutoffBox r (.inl t.1)) (pointBox r t.1)ᶜ C)
    (budget : (2 * cos lam) ^ (2 * n) * C ≤ exp c) :
    D.TipCollars lam c r n cap (checker hD.even 0) := by
  intro t ht η U X hU
  have bound := traceBound_of_barrier h₀ h₁ (tipFactor_nonneg h₀ h₁ t) (tipFactor_local hD lam t)
    (cutoff_inside hD.pos le_rfl t.1) (bar t ht)
  have test := (traceBound_iff h₀ h₁).mp bound η hU
  have hd := pow_nonneg (zero_le_one.trans (TorusStencil.fugacity h₀ h₁)) n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left test hd) hd).trans ?_
  rw [← mul_assoc, ← pow_add, ← two_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right budget
  rw [← exp_originalTip h₀ h₁]
  exact (exp_pos _).le

end StatMech.Tiles.Diagram
