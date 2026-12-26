module

public import StatMech.FK.Tiles.PhysicalTree

/-!
# Scheduled readouts on the physical frames

Full remaining depth forces the diagonal word to be empty. Thus all the readout
tests see only the axis entries, even when the norm products below them are drawn
using different row tables and feature logs.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.BoxFrame.Readout Diagram.Inventory AngularFamily

variable {J α : Type} {M h d n : ℕ} {B : BoxFrame M} {tag : B.ι → Bool}
  {ds : List (BoxFrame.Seam M × Bool)} {x : J → ℤ} {guards : Set ℝ} {U : Projected}

namespace AngularFamily.Schedule

variable (S : Schedule J α h d) {D E : Address J α h d → Comb M} {C : Comb M}

theorem realizes_depth_le {m : ℕ} (w : S.family.realizes D m C U) : m ≤ d := by
  obtain ⟨p, live, _⟩ := w
  have := S.length_add live
  omega

/-- At full depth every realization has an entry witness with exactly the same terms. -/
theorem realizes_iff_entry :
    S.family.realizes D d C U ↔
      ∃ a, S.family.Live (entry a) d U ∧ C = D (entry a) := by
  constructor
  · rintro ⟨p, live, eq⟩
    have len := S.length_add live
    have empty : p.2.val = [] := List.length_eq_zero_iff.mp (by omega)
    have hp : p = entry p.1 := Prod.ext rfl (Subtype.ext empty)
    exact ⟨p.1, hp ▸ live, eq.trans (congrArg D hp)⟩
  rintro ⟨a, live, eq⟩
  exact ⟨entry a, live, eq⟩

/-- The diagonal choices can change arbitrarily below the entries. -/
theorem realizes_eq_of_entry (same : ∀ a, D (entry a) = E (entry a)) :
    S.family.realizes D d = S.family.realizes E d := by
  funext C U
  simp only [S.realizes_iff_entry, same]

/-- Each axis entry accounts for at most one pair of terms and projected inventory.
The bound is independent of the diagonal depth and of the torus period. -/
theorem realizes_count [Finite J] [Finite α] (D : Address J α h d → Comb M) :
    {y : Comb M × Projected | S.family.realizes D d y.1 y.2}.encard ≤
      Nat.card (Base J α h) := by
  let : Finite (Words (CutId J × Bool) h) := List.finite_length_le _ h
  let : Finite (Base J α h) := by unfold Base; infer_instance
  let := Fintype.ofFinite (Base J α h)
  let f (a : Base J α h) :=
    {y : Comb M × Projected | S.family.Live (entry a) d y.2 ∧ y.1 = D (entry a)}
  have cover : {y : Comb M × Projected | S.family.realizes D d y.1 y.2} ⊆ ⋃ a, f a := by
    intro y hy
    exact Set.mem_iUnion.mpr (S.realizes_iff_entry.mp hy)
  refine ((Set.encard_mono cover).trans (Set.encard_iUnion_le_of_fintype f)).trans ?_
  have one (a) : (f a).encard ≤ 1 := by
    apply Set.encard_le_one_iff_subsingleton.mpr
    rintro y ⟨ly, ey⟩ z ⟨lz, ez⟩
    exact Prod.ext (ey.trans ez.symm) (ly.unique lz S.splitIndex).2
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ one a)

variable (B x n) (A : AxisInventory M)

theorem realizes_sums_eq_frame (k : Diagonals J α h) (t : Logs J α h M) :
    S.family.realizes (sums B x k t) d =
      S.family.realizes (fun p ↦ (S.frame B x A n p).terms) d :=
  S.realizes_eq_of_entry fun _ ↦ rfl

theorem realizes_rowSums_eq_frame (rows : RowKey J α h d → ℤ) (t : Logs J α h M) :
    S.family.realizes (rowSums B x rows t) d =
      S.family.realizes (fun p ↦ (S.frame B x A n p).terms) d :=
  S.realizes_eq_of_entry fun _ ↦ rfl

variable {S B x n} {a : Base J α h}

/-- The actual axis entry itself supplies the witness, even for an empty cut alphabet. -/
theorem realizes_frame_of_axisCuts (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (init : S.initial a = some U) :
    S.family.realizes (fun p ↦ (S.frame B x A n p).terms) d (B.follow ds).terms U := by
  refine S.realizes_iff_entry.mpr ⟨a, S.start ok home init, ?_⟩
  rw [frame_entry, route, path]

/-- A chosen slot and one aligned grid with the required margins yield an actual
initial inventory and its realization by the physical frame. -/
theorem frame_slot_witness {slots : Base J α h → Option Slot} {R : Slot}
    (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (inj : Function.Injective tag)
    (init : S.initial a = initialMap tag x n S.gap slots a) (pick : slots a = some R)
    {e : ↥R.grid ↪ B.Copies ds} {L : B.Copies ds → ℤ × ℤ}
    (aligned : Aligned tag R.words e L)
    (apart : ∀ i j, i ≠ j → 2 * S.gap < |intercept n (L i) - intercept n (L j)|)
    (vacant : ∀ z, ∀ y ∈ R.guards, 2 * S.gap < |intercept n (L (e z)) - y|) :
    ∃ V, Seed tag ds R.words R.guards n S.gap V ∧ S.initial a = some V ∧
      S.family.realizes (fun p ↦ (S.frame B x A n p).terms) d (B.follow ds).terms V := by
  obtain ⟨V, seed, chosen, _⟩ := initialMap_live path ok home inj init pick aligned apart vacant
  exact ⟨V, seed, chosen, realizes_frame_of_axisCuts A path ok home chosen⟩

end AngularFamily.Schedule

namespace TorusStencil.Pattern.GridHistories
open Fold AngularFamily.Schedule

variable {r : ℕ} {lam c₀ base X τ δ γ : ℝ} {T : Pattern lam c₀}
  {D : CellChart ℕ} {b p : ProbePair} {solid : ℝ → ℝ → Prop} {q : List Bool} {u : List ℕ}
  {a : Base J α h} {S : Schedule J α h T.plan.fixed.d}

/-- The slot tests give the exterior condition for the same frames that carry
the physical norm products and their inherited feature logs. -/
theorem exterior_of_frame_slots
    (H : T.GridHistories D base b p X (T.plan.menuTolerance T.plan.fixed.s) solid q u δ γ)
    (A : AxisInventory M) {slots : Base J α h → Option Slot}
    (path : axisCuts M x a.1.val = ds) (ok : S.Allowed a.1.val)
    (home : a.1.val = [] → a.2 = S.home) (inj : Function.Injective tag)
    (init : S.initial a = initialMap tag x n S.gap slots a) (pick : slots a = some (H.slot guards))
    (vacant : ∀ (e : ↥(T.grid p X u) ↪ B.Copies ds) (L : B.Copies ds → ℤ × ℤ),
      Aligned tag (H.slot guards).words e L →
      ∀ z, ∀ y ∈ guards, 2 * S.gap < |intercept n (L (e z)) - y|) :
    Exterior H B tag ds n r τ S.gap (S.family.realizes (fun i ↦ (S.frame B x A n i).terms)) := by
  intro L e center central _ kind bits apart _
  have aligned : Aligned tag (H.slot guards).words e L := ⟨center, central, kind, bits⟩
  have clear := vacant e L aligned
  obtain ⟨_, seed, _, realized⟩ :=
    frame_slot_witness A path ok home inj init pick aligned apart clear
  exact ⟨guards, clear, (aligned.physical_iff inj seed).mpr realized⟩

end TorusStencil.Pattern.GridHistories
end StatMech.Tiles
