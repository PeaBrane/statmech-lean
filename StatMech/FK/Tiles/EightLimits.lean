module

public import StatMech.FK.Tiles.DirectPlane
public import StatMech.FK.Tiles.TransferLaw
import Mathlib.Algebra.BigOperators.Field

/-!
# Trace only the eight surviving terms

Take the mixed difference algebraically before tracing any local insertion. Only the
final marked steps enter the resulting sum. In particular, no interpretation of a
separate undifferenced observable with coincident lanes is required. All eight use
the empty unprojected arrow law and the same denominator.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace StatMech.Tiles.TorusStencil
open Diagram LocalLaw

/-- A term indexed by the high direction and the two offsets. -/
def inserted (t : TorusStencil) (lam : ℝ) (e i j : Fin 2) : Diagram t.M :=
  (t.D.mark lam t.v (t.l ++ List.replicate i (t.a e)) (t.a e)).mark lam t.v
    (t.m ++ List.replicate j t.b) t.b

/-- Sum in the order of the mixed difference. -/
def eight (f : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑ e : Fin 2, ∑ i, ∑ j, Complex.I ^ (e : ℕ) * f e i j

theorem root_div (t : TorusStencil) (lam : ℝ) :
    t.root lam / (empty t.M).value lam =
      eight (fun e i j ↦ (t.inserted lam e i j).value lam / (empty t.M).value lam) := by
  rw [root, stencil_eq]
  have h : List.finRange 2 = [0, 1] := rfl
  simp only [Comb.value, stencilTerms, h, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, add_zero, eight, Fin.sum_univ_two, inserted,
    add_div, mul_div_assoc]
  abel

variable {lam c₀ A δ K C b : ℝ} {n : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {seq : ℕ → TorusStencil} {tips fragments : ∀ k, Flag (seq k).M → ℝ}
  {ι : Type*} {p : ι → Pattern lam c₀} {a : ι}

/-- It suffices to take the limit on each inserted diagram at fixed mesh. -/
theorem Direct.of_eight (hb : 0 < b)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    {f : Fin 2 → Fin 2 → Fin 2 → ℂ}
    (h : ∀ e i j, Tendsto (fun k ↦ ((seq k).inserted lam e i j).value lam /
      (empty (seq k).M).value lam) atTop (𝓝 (f e i j)))
    (hp : eight f ≠ 0 → ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Drawing (p a) A δ K n B u v (tips k) (fragments k) b)) :
    Direct p A δ K n B u v (eight f / (b : ℂ)) := by
  refine ⟨a, b, eight f, seq, tips, fragments, hb, rfl, hM, ?_,
    fun hw ↦ hp fun he ↦ hw (by simp [he])⟩
  simp_rw [root_div]
  apply Tendsto.norm
  unfold eight
  exact tendsto_finsetSum _ fun e _ ↦ tendsto_finsetSum _ fun i _ ↦
    tendsto_finsetSum _ fun j _ ↦ (h e i j).const_mul _

/-- Local FK inputs, tracing the affected arrows, and the plane lower comparison
suffice for the direct reduction. A trace includes the physical identifications,
closure under the plane law, and uniform boundedness at fixed mesh. -/
theorem Direct.of_fk_traces {μ : Measure Plane} [IsProbabilityMeasure μ]
    (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3) (hb : 0 < b)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (he : ∀ k, Even ((seq k).M : ℕ))
    (hμ : Converges atTop (fun k ↦ ((seq k).M : ℕ))
      (fun k ↦ (Diagram.empty (seq k).M).bondMean lam id (checker (he k) 0))
      (fun f ↦ ∫ ω, f ω ∂μ)) (hv : VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ))
    (hC : 0 ≤ C) (ht : ∀ᶠ k in atTop, SeamTails lam C (he k))
    (s : ℕ → Finset (ℤ × ℤ)) {f : Fin 2 → Fin 2 → Fin 2 → Plane → ℂ}
    (traces : ∀ e i j, LocalTrace (arrowCylinders (even := he) h₀ h₁ hM hμ hv hC ht s)
      (fun k ↦ ((seq k).inserted lam e i j).arrowInsertion lam) (f e i j))
    (hp : eight (fun e i j ↦ ∫ ω, f e i j ω ∂μ) ≠ 0 →
      ∀ᶠ k in atTop, (seq k).root lam ≠ 0 →
      Nonempty ((seq k).Drawing (p a) A δ K n B u v (tips k) (fragments k) b)) :
    Direct p A δ K n B u v (eight (fun e i j ↦ ∫ ω, f e i j ω ∂μ) / (b : ℂ)) := by
  refine of_eight (tips := tips) (fragments := fragments) hb hM ?_ hp
  intro e i j
  exact (traces e i j).tendsto.congr' (Eventually.of_forall fun k ↦
    mean_arrowInsertion _ (he k) h₀ h₁)

end StatMech.Tiles.TorusStencil
