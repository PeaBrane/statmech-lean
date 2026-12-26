module

public import StatMech.FK.Tiles.FiniteInventories
public import StatMech.FK.Tiles.StableReadout
public import StatMech.FK.Tiles.TreePivots

/-!
# Finite guard levels at a fixed mesh

Diagonal tests use guards only at signed lattice rows. Intersecting the guard set
with a sufficiently large finite grid keeps those tests and the same readout,
including the excluded centers. Clearance can only improve. The bound supplied by
one frame need not be uniform over a family of periods.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Diagram Diagram.BoxFrame Diagram.Inventory Diagram.Inventory.Projected

variable {M n L r d : ℕ} {U : Projected} {g : ℝ} {B : BoxFrame M}
  {t lo hi m : ℤ} {xs : List (FeatureLog M)}

namespace Diagram.Inventory.Projected

/-- Keep the full ordered list, including multiplicities, and restrict only protection. -/
def trimGuards (U : Projected) (n L : ℕ) : Projected :=
  ⟨U.copies, U.solid ∩ ↑(signedLevels n L)⟩

@[simp] theorem trimGuards_copies (U : Projected) (n L : ℕ) :
    (U.trimGuards n L).copies = U.copies := rfl

theorem trimGuards_solid (U : Projected) (n L : ℕ) :
    (U.trimGuards n L).solid ⊆ ↑(signedLevels n L) := Set.inter_subset_right

theorem trimGuards_finite (U : Projected) (n L : ℕ) : (U.trimGuards n L).solid.Finite :=
  (signedLevels n L).finite_toSet.subset (U.trimGuards_solid n L)

theorem OnGrid.trimGuards (h : U.OnGrid n) (L : ℕ) : (U.trimGuards n L).OnGrid n := h

theorem Safe.trimGuards (h : U.Safe g) (n L : ℕ) : (U.trimGuards n L).Safe g :=
  ⟨h.pos, h.gap, fun x hx s hs ↦ h.clear x hx s hs.1⟩

theorem LatticeBand.trimGuards (h : U.LatticeBand n r t lo hi) (L : ℕ) :
    (U.trimGuards n L).LatticeBand n r t lo hi :=
  ⟨h.pivot, fun z hz ↦ h.solid z hz.1, h.other⟩

theorem GridRow.of_trimGuards (h : (U.trimGuards n L).GridRow n t) : U.GridRow n t :=
  h.imp_left And.left

variable (bound : ∀ z : ℤ, U.GridRow n z → |z| ≤ (L : ℤ))
include bound

theorem trimGuards_protects (h : (t : ℝ) / n ∈ U.solid) :
    (t : ℝ) / n ∈ (U.trimGuards n L).solid :=
  ⟨h, mem_signedLevels.mpr ⟨t, bound t (.inl h), rfl⟩⟩

theorem GridRow.trimGuards (h : U.GridRow n t) : (U.trimGuards n L).GridRow n t :=
  h.imp_left (trimGuards_protects bound)

/-- A uniform row bound gives one finite alphabet, even for continuous guard sets. -/
theorem Safe.exists_gridCode_trimGuards (h : U.Safe g) (grid : U.OnGrid n) :
    ∃ c : GridCode n L, c.decode = U.trimGuards n L := by
  apply (h.trimGuards n L).exists_gridCode_of_onGrid (grid.trimGuards L) _
    (fun z hz ↦ bound z hz.of_trimGuards)
  intro s hs
  obtain ⟨z, _, eq⟩ := mem_signedLevels.mp (U.trimGuards_solid n L hs)
  exact ⟨z, eq⟩

theorem LatticeBand.NearProtected.trimGuards {v : Tile M} (h : NearProtected U n r lo hi v) :
    NearProtected (U.trimGuards n L) n r lo hi v := by
  obtain ⟨w, ⟨z, hw, chart, hz⟩, near⟩ := h
  exact ⟨w, ⟨z, hw, chart, trimGuards_protects bound hz⟩, near⟩

/-- Arbitrary real labels may fall outside the grid. The signed center labels lie on it. -/
theorem Covers.trimGuards {ι : Type} {a : ι → ℝ × Bool} (h : U.Covers a)
    (grid : ∀ i, ∃ z : ℤ, (a i).1 = (z : ℝ) / n) : (U.trimGuards n L).Covers a := by
  refine ⟨fun i ↦ (h.all i).imp_left ?_, h.unique⟩
  obtain ⟨z, hz⟩ := grid i
  rw [hz]
  exact trimGuards_protects bound

end Diagram.Inventory.Projected

namespace Diagram.BoxFrame

/-- The signed row and tag at every center stay unchanged. -/
def CenterRows.trimGuards (a : B.CenterRows U n)
    (bound : ∀ z : ℤ, U.GridRow n z → |z| ≤ (L : ℤ)) : B.CenterRows (U.trimGuards n L) n :=
  ⟨a.row, a.tag, a.lift, a.covers.trimGuards bound fun i ↦ ⟨a.row i, rfl⟩⟩

theorem DiagonalModel.trimGuards (h : B.DiagonalModel U n r lo hi xs)
    (bound : ∀ z : ℤ, U.GridRow n z → |z| ≤ (L : ℤ)) :
    B.DiagonalModel (U.trimGuards n L) n r lo hi xs where
  regular := h.regular
  separated := h.separated
  centers i := by
    obtain ⟨z, lift, chart, hz⟩ := h.centers i
    exact ⟨z, lift, chart, GridRow.trimGuards bound hz⟩
  walls f hf := (h.walls f hf).trimGuards bound
  points v hv := (h.points v hv).trimGuards bound
  sources f hf := (h.sources f hf).imp_left fun p ↦ p.trimGuards bound
  strings := h.strings
  labels := h.labels
  sites x hx := (h.sites x hx).trimGuards bound

end Diagram.BoxFrame

namespace AngularFamily.Schedule

/-- All entry tests survive on the same frame, depth, band width and feature logs. -/
theorem Ready.trimGuards (h : Ready B U n r d m xs)
    (bound : ∀ z : ℤ, U.GridRow n z → |z| ≤ (L : ℤ)) :
    Ready B (U.trimGuards n L) n r d m xs where
  centers := h.centers.map fun a ↦ a.trimGuards bound
  sources := h.sources
  room := by
    obtain ⟨J, rows, strings, period⟩ := h.room
    exact ⟨J, fun z hz ↦ rows z hz.of_trimGuards, strings, period⟩
  model t ht := (h.model t ht.of_trimGuards).trimGuards bound

end AngularFamily.Schedule

namespace Diagram.BoxFrame.Readout

variable {frame : BoxFrame M} {tag : frame.ι → Bool} {ds : List (BoxFrame.Seam M × Bool)}
  {α : Type} {grid : Finset (α × Bool)} {words : ↥grid → List Bool} {guards : Set ℝ}

/-- Trimming the external guards gives exactly the trimmed seed. In particular no
unselected center is dropped, even if it also belonged to the external guards. -/
theorem Seed.trimGuards (h : Seed tag ds words guards n g U)
    (bound : ∀ z : ℤ, U.GridRow n z → |z| ≤ (L : ℤ)) :
    Seed tag ds words (guards ∩ ↑(signedLevels n L)) n g (U.trimGuards n L) := by
  obtain ⟨e, x, a, s, perm, rfl, safe⟩ := h
  let A := markers tag e x n guards
  let S : Set ℝ := ↑(signedLevels n L)
  have points : (↑A.points : Set ℝ) ⊆ S := by
    intro y hy
    have mem : y ∈ A.protectedLevels := Or.inr hy
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hy
    have eq : y = (((x i).2 - (x i).1 : ℤ) : ℝ) / n := by
      rw [← he]
      simp [intercept]
    rw [eq] at mem ⊢
    exact mem_signedLevels.mpr ⟨_, bound _ (.inl mem), rfl⟩
  have levels : A.protectedLevels ∩ S = (markers tag e x n (guards ∩ S)).protectedLevels := by
    change (guards ∪ ↑A.points) ∩ S = (guards ∩ S) ∪ ↑A.points
    rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left points]
  exact ⟨e, x, a, s, perm, congrArg (A.readout s A.time) levels, safe.trimGuards n L⟩

/-- The decoded label carries both the readout and all entry tests on the original frame. -/
theorem Seed.exists_gridCode (h : Seed tag ds words guards n g U)
    (ready : AngularFamily.Schedule.Ready B U n r d m xs)
    (bound : ∀ z : ℤ, U.GridRow n z → |z| ≤ (L : ℤ)) :
    ∃ c : GridCode n L, c.decode = U.trimGuards n L ∧
      Seed tag ds words (guards ∩ ↑(signedLevels n L)) n g c.decode ∧
      AngularFamily.Schedule.Ready B c.decode n r d m xs := by
  have safe : U.Safe g := by
    obtain ⟨_, _, _, _, _, _, hs⟩ := h
    exact hs
  obtain ⟨c, eq⟩ := safe.exists_gridCode_trimGuards bound h.onGrid
  exact ⟨c, eq, eq.symm ▸ h.trimGuards bound, eq.symm ▸ ready.trimGuards bound⟩

/-- At a single scheduled entry the room test already supplies a sufficient cutoff.
For several periods one needs a common bound to use the same finite grid. -/
theorem Seed.exists_trimGuards (h : Seed tag ds words guards n g U)
    (ready : AngularFamily.Schedule.Ready B U n r d m xs) :
    ∃ J : ℕ, ∀ L ≥ J, Seed tag ds words (guards ∩ ↑(signedLevels n L)) n g (U.trimGuards n L) ∧
      AngularFamily.Schedule.Ready B (U.trimGuards n L) n r d m xs := by
  obtain ⟨J, rows, _, _⟩ := ready.room
  refine ⟨J, fun L hL ↦ ?_⟩
  have bound (z : ℤ) (hz : U.GridRow n z) : |z| ≤ (L : ℤ) :=
    (rows z hz).trans (by exact_mod_cast hL)
  exact ⟨h.trimGuards bound, ready.trimGuards bound⟩

end Diagram.BoxFrame.Readout
end StatMech.Tiles
