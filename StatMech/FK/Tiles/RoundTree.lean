module

public import StatMech.FK.Tiles.StringLines
public import StatMech.FK.Tiles.MenuPaths

/-!
# Rounding a whole tree of axis cuts

Choose the integer coordinate after the earlier cuts and before either of its children.
The displacement bound is fixed at the root, without a union over siblings or a bound
on string lengths. The non-string margins can therefore be checked on perturbed lifts.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame
open StatMech.Tiles.Fold
open StatMech.Tiles.Diagram.Seam

variable {M : ℕ} [NeZero M] {p : BoxFrame M} {d F r B : ℕ}

/-- The normal coordinate is in lattice units. The first child retains the prefix. -/
def seamAt (M : ℕ) (axis : List Bool → Bool) (c : List Bool → ℤ) (h : List Bool) :
    BoxFrame.Seam M := (axis h, key M true (c h))

/-- A deterministic choice depending only on the history and its current product. -/
private def visit (p : BoxFrame M) (axis : List Bool → Bool)
    (next : List Bool → BoxFrame M → ℤ) : List Bool → BoxFrame M
  | [] => p
  | b :: h =>
    let q := visit p axis next h
    q.child (axis h, key M true (next h q)) b

omit [NeZero M] in
private theorem visit_eq (p : BoxFrame M) (axis : List Bool → Bool)
    (next : List Bool → BoxFrame M → ℤ) (h : List Bool) :
    p.node (seamAt M axis (fun j ↦ next j (visit p axis next j))) h = visit p axis next h := by
  induction h with
  | nil => rfl
  | cons b h ih => rw [node, ih]; rfl

/-- A common lattice rounding for all histories of length at most `d`. -/
theorem round_tree (he : Even M) (axis : List Bool → Bool) (u : List Bool → ℝ)
    (hF : ∀ a, (p.terms.stringLines a).card ≤ F) (hM : 2 ^ d * F < M / 2) :
    ∃ c : List Bool → ℤ, ∀ h : List Bool, h.length ≤ d →
      |(c h : ℝ) - u h| ≤ ((2 ^ d * F : ℕ) : ℝ) + 1 ∧
      ∀ lower, ∀ q ∈ (p.node (seamAt M axis c) h).terms, ∀ f,
        OnCut (axis h) (key M lower (c h)) f → q.2.string f = 0 := by
  have pick (h : List Bool) (q : BoxFrame M) :
      ∃ c : ℤ, (q.terms.stringLines (axis h)).card ≤ 2 ^ d * F →
        |(c : ℝ) - u h| ≤ ((2 ^ d * F : ℕ) : ℝ) + 1 ∧
        ∀ lower, ∀ w ∈ q.terms, ∀ f, OnCut (axis h) (key M lower c) f → w.2.string f = 0 := by
    by_cases hc : (q.terms.stringLines (axis h)).card ≤ 2 ^ d * F
    · obtain ⟨c, h⟩ := Comb.round_string he (u h) hc hM
      exact ⟨c, fun _ ↦ h⟩
    exact ⟨0, fun t ↦ (hc t).elim⟩
  choose next hn using pick
  let c := fun h ↦ next h (visit p axis next h)
  refine ⟨c, fun h hd ↦ ?_⟩
  have hc : ((p.node (seamAt M axis c) h).terms.stringLines (axis h)).card ≤ 2 ^ d * F := by
    apply le_trans (p.card_stringLines_node _ _ _)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (hF _)
  rw [show p.node (seamAt M axis c) h = visit p axis next h from visit_eq ..] at hc ⊢
  exact hn _ _ hc

/-- The physically realized seams of a row menu. -/
def rowSeams (M : ℕ) (c : List Bool → ℤ) : List Bool → BoxFrame.Seam M :=
  seamAt M (fun _ ↦ true) c

variable {α : Type*} {T : RowPlan α}

/-- The simultaneous mesh displacement on every menu request, including its prefixes. -/
def CloseRows (T : RowPlan α) (target : List Bool → ℝ) (n : ℕ) (ε : ℝ) (c : List Bool → ℤ) : Prop :=
  ∀ z ∈ T.jobs, |(c z.1 : ℝ) / n - target z.1| ≤ ε

/-- One rounded seam at each interior request of the real menu. The `clearance`
premise involves only centers, walls, sources and points, and the chart size. -/
theorem round_menu (ht : T.Realizes d) {target : List Bool → ℝ} (he : Even M) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hF : ∀ a, (p.terms.stringLines a).card ≤ F) (hM : 2 ^ d * F < M / 2)
    (mesh : ((2 ^ d * F : ℕ) : ℝ) + 1 ≤ ε * n)
    (clearance : ∀ c, CloseRows T target n ε c → ∀ {h u j}, (h, u, some j) ∈ T.jobs →
      (p.node (rowSeams M c) h).Clearance r B true (c h)) :
    ∃ c, CloseRows T target n ε c ∧ ∀ {h u j}, (h, u, some j) ∈ T.jobs →
      (p.node (rowSeams M c) h).Clear r (rowSeams M c h) := by
  obtain ⟨c, hc⟩ := round_tree he (fun _ ↦ true) (fun h ↦ target h * n) hF hM
  have depth : ∀ z ∈ T.jobs, z.1.length ≤ d := by
    intro z hz
    have hl := ht.depth z hz
    simpa using hl
  have hp : 0 < (n : ℝ) := by positivity
  have close : CloseRows T target n ε c := by
    intro z hz
    rw [div_sub' hp.ne', mul_comm (n : ℝ), abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact (hc z.1 (depth z hz)).1.trans mesh
  refine ⟨c, close, fun {_ _ _} h ↦ (clearance c close h).clear he true ?_⟩
  exact (hc _ (depth _ h)).2 true

end StatMech.Tiles.Diagram.BoxFrame
