module

public import StatMech.FK.DualWeight
public import StatMech.FK.SquareDual
public import StatMech.Potts.ExteriorResponse
import StatMech.FK.SquareSize
import StatMech.FK.SquareOrthogonal
import StatMech.FK.FluxBasis

/-! Exact finite-volume planar duality on the induced square. The dual
identifies all external faces. The theorem concerns the free primal law. -/

public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox
open RandomCurrent

theorem cycles_eq_cuts (m : ℕ) (p : Edge m → Bit) :
    flux (net m) p = 0 ↔ ∃ ψ : Face m → Bit, ∀ e,
      p e = ψ ((dualNet m).src e) + ψ ((dualNet m).dst e) := by
  let _ : Nonempty (Vertex m) := ⟨⟨(0, 0), by simp [box]⟩⟩
  refine ⟨(net m).flux_basis (dualNet m) connected dual_connected
    (square_euler m) (dual_even m) p, ?_⟩
  rintro ⟨ψ, hψ⟩
  rw [funext hψ]
  exact dual_even m ψ

theorem square_isDual (m : ℕ) : (net m).IsDual (dualNet m) :=
  Network.IsDual.of_cycles_eq_cuts (cycles_eq_cuts m)

theorem squareFK_dual (m : ℕ) (P : Finset (Edge m) → Prop) :
    Wiring.event (squareFK m) P =
      Wiring.event ((dualNet m).fk (fun _ ↦ Real.sqrt 3)
        (fun _ ↦ Real.sqrt_nonneg _) 3 (by norm_num)) (fun A ↦ P Aᶜ) :=
  (square_isDual m).event_sqrt (by norm_num : (0 : ℝ) < 3) P

end StatMech.ThreeState.SquareBox
