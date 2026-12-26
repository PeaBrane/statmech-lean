module

public import StatMech.FK.Tiles.CountExtraction
public import StatMech.FK.Tiles.SlabSchedule

/-!
# Terminal folds of a finite schedule

A terminal run follows one branch through the end folds and the abscissa folds.
It records the actual list at the end and requires the discarded norm diagrams
to be admissible with an empty inventory. It carries no numerical rate hypothesis.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles

namespace Diagram

variable {M : ℕ}

/-- Whole-word folds retain one branch and discard the other. -/
inductive TerminalRun (r d : ℕ) (live : ℕ → Comb M → List Bool → Prop) :
    ℕ → Comb M → List Bool → Prop
  | done {N xs} (h : live d N xs) : TerminalRun r d live 0 N xs
  | left {N L R s xs} (h : Axis r N L R) (e : live d R [])
      (q : TerminalRun r d live s L xs) : TerminalRun r d live (s + 1) N xs
  | right {N L R s xs} (h : Axis r N L R) (e : live d L [])
      (q : TerminalRun r d live s R xs) : TerminalRun r d live (s + 1) N xs

namespace TerminalRun

variable {r d b : ℕ} {live : ℕ → Comb M → List Bool → Prop}

/-- Mean costs are determined by the final list and the number of remaining folds. -/
def stage (r b d : ℕ) (live : ℕ → Comb M → List Bool → Prop)
    (s : ℕ) (N : Comb M) (u : ℝ → ℝ) : Prop :=
  ∃ xs : List Bool, xs.length ≤ b ∧ TerminalRun r d live s N xs ∧
    ∀ t, u t = Inventory.cost (insertion t) xs / 2 ^ s

theorem last : LastFolds r b d live (stage r b d live) where
  done := by
    rintro N u ⟨xs, hb, q, h⟩
    cases q with
    | done hz => exact ⟨xs, hb, hz, fun t ↦ by simpa using h t⟩
  next := by
    rintro s N u ⟨xs, hb, q, h⟩
    have hc (t : ℝ) : 2 * u t = Inventory.cost (insertion t) xs / 2 ^ s := by
      rw [h, pow_succ]
      field_simp
    cases q with
    | left ha he hz => exact ⟨_, _, ha, .inl ⟨⟨xs, hb, hz, hc⟩, he⟩⟩
    | right ha he hz => exact ⟨_, _, ha, .inr ⟨he, xs, hb, hz, hc⟩⟩

end TerminalRun
end Diagram

open Fold

namespace SlabPlan

variable {α : Type*} {f g : α → Bool} {w : List α} {ρ c₀ η : ℝ} {C : Bool → SlabCell}
  (p : SlabPlan f g w ρ c₀ η C)

/-- A bound on every inventory, fixed before choosing the mesh and the median depth.
Every word in the request list has length bounded by the sum of the lengths. -/
def inventoryBound : ℕ := 2 ^ p.stageBound * (p.jobs.map fun j ↦ j.2.1.length).sum

theorem copies_le {j : Request α} (hj : j ∈ p.jobs) {s : ℕ} (hs : s ≤ p.stageBound) :
    2 ^ s * j.2.1.length ≤ p.inventoryBound := by
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
  suffices ∀ l : List ℕ, j.2.1.length ∈ l → j.2.1.length ≤ l.sum from
    this _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mem_cons, List.sum_cons]
    rintro (h|h)
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

end SlabPlan
end StatMech.Tiles
