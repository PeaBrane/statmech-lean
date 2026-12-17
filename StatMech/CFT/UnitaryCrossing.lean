module

public import StatMech.CFT.Connection
public import StatMech.CFT.BraidRigidity
public import StatMech.CFT.SlitPair
public import StatMech.CFT.BranchPhase
public import StatMech.CFT.Continue
public import StatMech.CFT.Cube
import Mathlib.Tactic.FinCases

/-!
# Unitary crossing for the six explicit spin functions

Reflection on the overlap is fixed by continuation of the charged doublet.
The branch phases force the cube identity. Rigidity then identifies the
connection up to nonzero constants on the six channels. No lattice limit,
physical unitarity or connection matrix is supplied as a hypothesis.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix
namespace StatMech.ThreeState.FourSpin
open Concrete

theorem Connection.cube (C : Connection) (x : Doublet) :
    C.W (R (C.J (R (C.W.symm (R x))))) = spinRotation 18 • x :=
  charged_cube_of_independent C charged_independent
    (charged_cube C slitPair slitPair_eq
      (crossing_continuation C slitPair slitPair_analytic slitPair_eq regular_lower regular_upper)
      charged_lower) x

/-- Recombine the three charge doublets in the pair-channel basis. -/
def unscaled (z : ℂ) : Paths := coords.symm (chargedPair z, alternatePair z, regularPair z)

def prefactor : Paths := ![2 * h, (h:ℂ) / 1053, 2 * h, 2 * (h:ℂ) / 21, 1, 1]

theorem prefactor_ne (i : Fin 6) : prefactor i ≠ 0 := by
  have hn : h ≠ 0 := by unfold h; positivity
  fin_cases i <;> simp [prefactor, hn]

theorem unscaled_modes (z : ℂ) (i : Fin 6) :
    unscaled z i = prefactor i * modes z i := by
  fin_cases i <;>
    simp [unscaled, coords, chargedPair, alternatePair, regularPair, prefactor, modes] <;> ring

def Connection.reflect (C : Connection) (x : Paths) :=
  coords.symm (C.W (coords x).2.2, C.J (coords x).2.1, C.W.symm (coords x).1)

theorem Connection.reflect_unscaled (C : Connection) {z : ℂ} (hz : z ∈ lens) :
    unscaled (1-z) = C.reflect (unscaled z) := by
  have he : C.W.symm (chargedPair z) = regularPair (1-z) := by
    have ht := C.regular (1-z) (lens_reflect hz)
    rw [sub_sub_cancel] at ht
    rw [ht, C.W.symm_apply_apply]
  simp only [unscaled, reflect, LinearEquiv.apply_symm_apply, C.regular z hz, C.alternate z hz, he]

/-- One simultaneous normalization of all six channels on the overlap. -/
structure Normalization where
  d : Paths
  nz : ∀ i, d i ≠ 0
  crossing : ∀ z ∈ lens, (fun i ↦ d i * modes (1-z) i) = H (fun i ↦ d i * modes z i)

/-- The connection coefficients exist and give the explicit unitary
Fibonacci reflection in the same basis as the first exchange. -/
theorem unitary_crossing : Nonempty Normalization := by
  obtain ⟨C⟩ := connection_exists
  obtain ⟨D, d, hn, hd, _, hH, _⟩ := rigid_paths C.W C.J C.involutive C.cube C.reflect
    (fun x ↦ coords.apply_symm_apply _)
  refine ⟨fun i ↦ d i * prefactor i, fun i ↦ mul_ne_zero (hn i) (prefactor_ne i), ?_⟩
  have he (z : ℂ) : (fun i ↦ d i * prefactor i * modes z i) = D (unscaled z) := by
    funext i
    rw [hd, unscaled_modes, mul_assoc]
  intro z hz
  rw [he, he, C.reflect_unscaled hz, hH]

namespace Normalization
variable (N : Normalization)

def column (z : ℂ) : Paths := fun i ↦ N.d i * modes z i
def lifted (ξ : ℂ) : Paths := fun i ↦ N.d i * six i ξ

theorem overlap : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ lens → N.column z = N.lifted (root15 z) := by
  filter_upwards [modes_realize] with z h hz
  funext i
  simp only [column, lifted, h hz]

theorem reflect {z : ℂ} (hz : z ∈ lens) : N.column (1-z) = H (N.column z) := N.crossing _ hz

theorem exchange_zero :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), (1 - ξ ^ 15)^(-2/15 : ℂ) • N.lifted (halfRoot ξ) =
      first (N.lifted ξ) := by
  filter_upwards [eventually_all.mpr six_half] with ξ he
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, first_apply, lifted]
  linear_combination N.d i * he i

/-- The continuation written in the channel basis at the second collision. -/
def aroundOne (ξ : ℂ) := H (N.lifted ξ)

theorem overlap_one :
    ∀ᶠ w in 𝓝 (0:ℂ), w ∈ lens → N.column (1-w) = N.aroundOne (root15 w) := by
  filter_upwards [N.overlap] with w hw hl
  rw [N.reflect hl, hw hl, aroundOne]

theorem exchange_one :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), (1 - ξ ^ 15)^(-2/15 : ℂ) • N.aroundOne (halfRoot ξ) =
      T (N.aroundOne ξ) := by
  filter_upwards [N.exchange_zero] with ξ he
  rw [aroundOne, aroundOne, ← map_smul, he, T_apply, H_involutive]

theorem independent (v : Paths) (he : ∀ z ∈ lens, ∑ i, v i * N.column z i = 0) :
    ∀ i, v i = 0 := by
  have hv := modes_realize.independent (fun i ↦ v i * N.d i) (by
    intro z hz
    simpa only [column, mul_assoc] using he z hz)
  exact fun i ↦ (mul_eq_zero.mp (hv i)).resolve_right (N.nz i)

end Normalization
end StatMech.ThreeState.FourSpin
