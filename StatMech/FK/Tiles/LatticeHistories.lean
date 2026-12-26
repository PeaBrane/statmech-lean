module

public import StatMech.FK.Tiles.MarkerHistories
public import StatMech.FK.Tiles.SplitHistories
public import StatMech.FK.Tiles.StableRows
import Mathlib.Tactic.Linarith

/-!
# Lifting the successful grid to a rounded lattice path

The same row and column words survive the rounded cuts. Their concatenation embeds
the selected grid in the surviving boxes, even when projected positions coincide.
The lift uses the original marker and the actual bits of every survivor, including
those outside the grid.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles
open Fold Diagram Diagram.BoxFrame Diagram.Seam

variable {p : ProbePair} {δ γ μ η : ℝ}

/-- Each axis spends its own clearance on perturbing the initial center and its cuts.
The sum of the two displacement bounds controls both diagonal coordinates. -/
theorem MarkerHistory.stableInteger {rows : List (Bool × ℝ)} {cuts : List ℝ}
    (h : MarkerHistory p rows cuts δ γ) {x : ℤ × ℤ} (hμ : 0 < μ)
    (hx : |(scaledCenter μ x).1 - (p h.tag).1| ≤ η)
    (hy : |(scaledCenter μ x).2 - (p h.tag).2| ≤ η)
    {lower right : Fin rows.length → Bool} {a : Fin rows.length → ℤ} {b : Fin cuts.length → ℤ}
    (hf : ∀ i, (lower i != right i) = (rows.get i).1)
    (ha : ∀ i, |μ * a i - (rows.get i).2| ≤ η) (hb : ∀ i, |μ * b i - cuts.get i| ≤ η)
    (hr : (1 + 2 * (rows.length : ℝ)) * η ≤ δ)
    (hc : (1 + 2 * (cuts.length : ℝ)) * η ≤ γ) :
    (Survives (orderedSide (fun _ ↦ false) lower right a)
        (fun i ↦ reflectTile true (a i)) h.row x ∧
      Survives (orderedSide (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ false) b)
        (fun i ↦ reflectTile false (b i)) h.column x) ∧
    AxisHistory.pointError (scaledCenter μ
      ((axisTiles (fun _ ↦ true) h.column b x).1, (axisTiles (fun _ ↦ false) h.row a x).2))
      h.center ≤ (2 + 2 * ((rows.length : ℝ) + cuts.length)) * η := by
  obtain ⟨hs, he⟩ := h.reaches.stableInteger hμ hf ha hy hr
  have near : ∀ i, |(fun i ↦ μ * b i) i - cuts.get i| ≤ η := hb
  have col := h.column_ok.perturb (x' := (scaledCenter μ x).1) (g := 0) near
    (by linarith only [hx, hc])
  refine ⟨⟨hs, col.integer hμ le_rfl⟩, ?_⟩
  change |(scaledCenter μ (axisTiles (fun _ ↦ true) h.column b x)).1 -
      columnPos h.column cuts.get (p h.tag).1| +
    |(scaledCenter μ (applyMirrors h.row (fun i ↦ reflectTile true (a i)) x)).2 -
      h.center.2| ≤ _
  rw [scaledCenter_vertical]
  exact (add_le_add (columnPos_perturb h.column near _ _) he).trans (by linarith only [hx])

namespace TorusStencil.Pattern.GridHistories

variable {lam c₀ : ℝ} {T : Pattern lam c₀} {D : CellChart ℕ} {base X ε : ℝ}
  {anchor : ProbePair} {solid : ℝ → ℝ → Prop} {q : List Bool} {u : List ℕ} {M B K : ℕ}

/-- Embed all successful indices, preserving their exact labels and reflection words.
The lift on all surviving copies is compatible with the integer path, and on the
selected image it approximates the ideal grid with a bound independent of the torus.
The inverse on that image supplies the matching and label tests in `Readout`. -/
theorem latticeHistories (H : T.GridHistories D base anchor p X ε solid q u δ γ)
    {frame : BoxFrame M} (orig : Bool ≃ frame.ι) (he : Even M) (x : frame.ι → ℤ × ℤ)
    (hcenter : ∀ i, frame.boxes.center i = Diagram.Seam.lift M (x i))
    (hB : ∀ i v, |normal v (x i)| ≤ B) (hμ : 0 < μ)
    (hx : ∀ i, |(scaledCenter μ (x (orig i))).1 - (p i).1| ≤ η)
    (hy : ∀ i, |(scaledCenter μ (x (orig i))).2 - (p i).2| ≤ η) :
    let rows := T.markerRows D base q
    let cuts := T.markerCuts p X u
    ∀ (lower right : Fin rows.length → Bool) (a : Fin rows.length → ℤ) (b : Fin cuts.length → ℤ),
      (∀ i, (lower i != right i) = (rows.get i).1) →
      (∀ i, |μ * a i - (rows.get i).2| ≤ η) → (∀ i, |μ * b i - cuts.get i| ≤ η) →
      (1 + 2 * (rows.length : ℝ)) * η ≤ δ → (1 + 2 * (cuts.length : ℝ)) * η ≤ γ →
      (∀ i, |a i| ≤ K) → (∀ i, |b i| ≤ K) →
      B + (rows.length + cuts.length) * (2 * K + 1) < M / 2 →
      ∀ ds, ds = List.ofFn (latticeCuts M (SplitHistories.axes rows.length cuts.length)
        (Fin.append lower (fun _ ↦ true)) (Fin.append right (fun _ ↦ false)) (Fin.append a b)) →
      ∃ (L : frame.Copies ds → ℤ × ℤ) (e : ↥(T.grid p X u) ↪ frame.Copies ds),
        (∀ i, destination i = Diagram.Seam.lift M (L i)) ∧
        (∀ z, orig.symm (e z).val.1 = z.val.2) ∧
        (∀ i : frame.Copies ds, ∃ (r : Fin rows.length → Bool) (s : Fin cuts.length → Bool),
          List.ofFn i.val.2 = List.ofFn r ++ List.ofFn s ∧
          L i = axisTiles (SplitHistories.axes rows.length cuts.length) (Fin.append r s)
            (Fin.append a b) (x i.val.1)) ∧
        (∀ z, List.ofFn (e z).val.2 =
          List.ofFn (H.history z).row ++ List.ofFn (H.history z).column) ∧
        (∀ z, AxisHistory.pointError (scaledCenter μ (L (e z))) (H.history z).center ≤
          (2 + 2 * ((rows.length : ℝ) + cuts.length)) * η) ∧
        let selected := (T.grid p X u).attach.map e
        let xs := abscissas (p (T.winner u)).1 cuts
        ∃ index : frame.Copies ds → (ℕ × Fin xs.length) × Bool, (∀ z, index (e z) = z.val) ∧
          Set.BijOn index ↑selected (SetLike.coe (T.grid p X u)) ∧
          ∀ i ∈ selected, (index i).2 = orig.symm i.val.1 := by
  intro rows cuts lower right a b hf ha hb hr hc hA hC room ds path
  obtain ⟨f, h⟩ := SplitHistories.copies lower right (fun _ ↦ true) (fun _ ↦ false) a b
    frame he x hcenter hB hA hC room ds path
  let P := SplitHistories.Pairs lower right (fun _ ↦ true) (fun _ ↦ false) a b x
  let pos : P → ℤ × ℤ := fun z ↦
    ((axisTiles (fun _ ↦ true) z.val.2.2 b (x z.val.1)).1,
     (axisTiles (fun _ ↦ false) z.val.2.1 a (x z.val.1)).2)
  let L := fun i ↦ pos (f.symm i)
  have stable (z) := (H.history z).stableInteger hμ (hx _) (hy _) hf ha hb hr hc
  let pair : ↥(T.grid p X u) → P := fun z ↦
    ⟨(orig (H.history z).tag, (H.history z).row, (H.history z).column), (stable z).1⟩
  let e : ↥(T.grid p X u) ↪ frame.Copies ds :=
    ⟨fun z ↦ f (pair z), fun _ _ eq ↦ H.bits_injective
      (congrArg (fun z : P ↦ z.val.2) (f.injective eq))⟩
  have tag (z) : orig.symm (e z).val.1 = (H.history z).tag :=
    (congrArg orig.symm (h (pair z)).1).trans (orig.symm_apply_apply _)
  refine ⟨L, e, ?_, fun z ↦ (tag z).trans (H.tag z), ?_, fun z ↦ (h (pair z)).2.1,
    ?_, H.matched e (fun i ↦ orig.symm i.val.1) tag⟩
  · intro i
    obtain ⟨z, rfl⟩ := f.surjective i
    rw [show L (f z) = pos z by unfold L; rw [f.symm_apply_apply]]
    exact (h z).2.2
  · intro i
    obtain ⟨z, rfl⟩ := f.surjective i
    refine ⟨z.val.2.1, z.val.2.2, (h z).2.1, ?_⟩
    rw [show L (f z) = pos z by unfold L; rw [f.symm_apply_apply], (h z).1]
    exact (SplitHistories.integer_pair lower right (fun _ ↦ true) (fun _ ↦ false) a b
      z.val.2.1 z.val.2.2 (x z.val.1)).2.symm
  intro z
  rw [show L (e z) = pos (pair z) by exact congrArg pos (f.symm_apply_apply _)]
  exact (stable z).2

end TorusStencil.Pattern.GridHistories
end StatMech.Tiles
