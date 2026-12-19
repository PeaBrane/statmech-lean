module

public import StatMech.RandomCurrent.Envelope
public import StatMech.RandomCurrent.TorusReflection
public import StatMech.RandomCurrent.TorusLimit

/-!
# The transition of the nearest-neighbor Ising model in three dimensions

The finite-torus bound applies to each finite family of free two-point functions.
The diagonal test forces an ordered phase, and the averaged test gives continuity
at the lower edge of that phase. Only the finite spin sums enter the definitions.
-/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace StatMech.RandomCurrent.Box
open Torus NearestNeighbor

variable {β : ℝ}

theorem envelope_green_bound (hβ : 0 < β)
    (hz : ∀ b ∈ Set.Ioo 0 β, spontaneous b = 0) (B : Finset Site) :
    ∑ x ∈ B, ∑ y ∈ B, envelope β x y ≤
      (2 / β) * ∑ x ∈ B, ∑ y ∈ B, green (x - y) := by
  refine sum_envelope_le β B fun p => ?_
  exact averaged_bound hβ hz (fun n _ _ hb => gaussian (even_two_mul n) hb)
    B (fun b x y => free b (p x y).a (p x y).b)
    (fun _ _ => continuous_free _ _)
    (fun _ hb x _ y _ => placement_comparison (p x y) hb.1.le)

theorem vanishing_at_transition (hβ : 0 < β)
    (hz : ∀ b ∈ Set.Ioo 0 β, spontaneous b = 0) : Vanishing (envelope β) :=
  vanishing_of_green_domination (by positivity : 0 < 2 / β)
    (envelope_green_bound hβ hz) (vanishing_green (by decide : 3 ≤ 3))

theorem zero_of_zero_below (hβ : 0 < β)
    (hz : ∀ b ∈ Set.Ioo 0 β, spontaneous b = 0) : spontaneous β = 0 :=
  spontaneous_eq_zero_of_vanishing hβ (vanishing_at_transition hβ hz)

/-- Positive inverse temperatures with nonzero spontaneous magnetization. -/
def ordered : Set ℝ := {b | 0 < b ∧ 0 < spontaneous b}

def criticalBeta : ℝ := sInf ordered

theorem ordered_bddBelow : BddBelow ordered :=
  ⟨0, fun _ h => h.1.le⟩

/-- The diagonal of the Green kernel gives an explicit upper bound. -/
theorem upper_of_zero_below (hβ : 0 < β)
    (hz : ∀ b ∈ Set.Ioo 0 β, spontaneous b = 0) :
    β ≤ 2 * green (0 : Site) := by
  have h := envelope_green_bound hβ hz {0}
  simp only [sum_singleton, envelope_self, sub_self] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ, one_mul] at h
  exact h

theorem ordered_nonempty : ordered.Nonempty := by
  by_contra hn
  have hz (b : ℝ) (hb : 0 < b) : spontaneous b = 0 :=
    le_antisymm (le_of_not_gt fun h => hn ⟨b, hb, h⟩) (spontaneous_nonneg hb.le)
  let g := 2 * green (0 : Site)
  have h := upper_of_zero_below (show 0 < max 0 g + 1 by positivity)
    (fun b hb => hz b hb.1)
  exact (lt_of_le_of_lt (le_max_right 0 g) (lt_add_one _)).not_ge h

theorem zero_below_critical : ∀ b ∈ Set.Ioo 0 criticalBeta, spontaneous b = 0 := by
  intro b hb
  exact le_antisymm (le_of_not_gt fun h =>
    hb.2.not_ge (csInf_le ordered_bddBelow (show b ∈ ordered from ⟨hb.1, h⟩)))
    (spontaneous_nonneg hb.1.le)

end StatMech.RandomCurrent.Box
