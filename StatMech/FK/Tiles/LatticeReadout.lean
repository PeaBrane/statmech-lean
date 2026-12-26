module

public import StatMech.FK.Tiles.IntegerPaths
public import StatMech.FK.Tiles.CutSeparation
public import StatMech.FK.Tiles.LatticeHistories
public import StatMech.FK.Tiles.ReadoutConstruction

/-!
# Reading a rounded branch of the menu

The successful copies have both the prescribed marker and the prescribed
reflection bits. They occur among the actual torus survivors. Separation uses
the shared vector of shifted cut coordinates, whereas survival uses nearness
to the nominal schedule. These are different tests.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.TorusStencil.Pattern
open Fold Diagram Diagram.BoxFrame Diagram.Seam Inventory

variable {M n B K s : ℕ} {lam c₀ base X ε δ γ η gap : ℝ} {T : Pattern lam c₀}
  {D : CellChart ℕ} {anchor p : ProbePair} {solid : ℝ → ℝ → Prop}
  {q : List Bool} {u : List ℕ} {frame : BoxFrame M}
  {c : List Bool → ℤ} {cs : List (BoxFrame.Seam M × Bool)}

private theorem time_error (n : ℕ) (w : ℤ × ℤ) (y : ℝ × ℝ) :
    |intercept n w - (y.2 - y.1)| ≤
      AxisHistory.pointError (scaledCenter (n : ℝ)⁻¹ w) y := by
  have h : intercept n w =
      (scaledCenter (n : ℝ)⁻¹ w).2 - (scaledCenter (n : ℝ)⁻¹ w).1 := by
    simp only [intercept, scaledCenter, center, div_eq_mul_inv]
    ring
  rw [h]
  exact (AxisHistory.diagonals_le _ _).1

/-- An actual cut path in the safe neighborhood of a shared vector. Only
the coordinates read along this path have to be prescribed. -/
def ReadsVector (T : Pattern lam c₀) (l : T.plan.CutLeaf) (p : ProbePair)
    (n : ℕ) (gap : ℝ) {m d : ℕ} (a : Fin m → ℤ) (b : Fin d → ℤ) : Prop :=
  ∃ v : T.CutVector, T.Separated p v (2 * gap) ∧
    (T.plan.cutPath l.val.1 l.val.2).map (fun e ↦ (T.plan.branchCuts.vertical e.2, v e.2)) =
      List.ofFn (fun t ↦ (SplitHistories.axes m d t, (n : ℝ)⁻¹ * Fin.append a b t))

/-- Quantitative tests on the cuts, in chronological order. -/
def PathTests (T : Pattern lam c₀) (D : CellChart ℕ) (base : ℝ) (p : ProbePair) (X : ℝ)
    (q : List Bool) (u : List ℕ) (job : (q, u, none) ∈ T.plan.jobs)
    (n K : ℕ) (η gap : ℝ) (probe : ProbePair) (ds : List (BoxFrame.Seam M × Bool)) : Prop :=
  let rows := T.markerRows D base q
  let cuts := T.markerCuts p X u
  ∀ (right : Fin rows.length → Bool) (a : Fin rows.length → ℤ) (b : Fin cuts.length → ℤ),
    (∀ i, (true != right i) = (rows.get i).1) →
    (∀ i, |(n : ℝ)⁻¹ * a i - (rows.get i).2| ≤ η) →
    (∀ i, |(n : ℝ)⁻¹ * b i - cuts.get i| ≤ η) →
    ds = List.ofFn (latticeCuts M (SplitHistories.axes rows.length cuts.length)
      (Fin.append (fun _ ↦ true) (fun _ ↦ true)) (Fin.append right (fun _ ↦ false))
      (Fin.append a b)) →
    (∀ i, |a i| ≤ K) ∧ (∀ i, |b i| ≤ K) ∧ T.ReadsVector ⟨(q, u), job⟩ probe n gap a b

/-- One embedding gives all selected centers, time and tag bounds, and
the readout for any admissible set of protected levels. The last hypothesis
of the readout is the physical interpretation of the ordered exterior. -/
theorem GridHistories.readout (H : T.GridHistories D base anchor p X ε solid q u δ γ)
    (ht : (T.rows D base).Realizes s) (job : (q, u, none) ∈ T.plan.jobs)
    (near : CloseRows (T.rows D base) (T.rows D base).seam n η c)
    (f : Follows n η (T.terminal D base p X q u) cs)
    (orig : Bool ≃ frame.ι) (he : Even M) (x : frame.ι → ℤ × ℤ)
    (hcenter : ∀ i, frame.boxes.center i = Diagram.Seam.lift M (x i))
    (hB : ∀ i v, |normal v (x i)| ≤ B) (hn : 0 < n) (hg : 0 < gap)
    (hx : ∀ i, |(scaledCenter (n : ℝ)⁻¹ (x (orig i))).1 - (p i).1| ≤ η)
    (hy : ∀ i, |(scaledCenter (n : ℝ)⁻¹ (x (orig i))).2 - (p i).2| ≤ η) :
    let rows := T.markerRows D base q
    let cuts := T.markerCuts p X u
    let ds := branchCuts (rowSeams M c) q ++ cs
    let probe := fun i ↦ scaledCenter (n : ℝ)⁻¹ (x (orig i))
    let err := (2 + 2 * ((rows.length : ℝ) + cuts.length)) * η
    (1 + 2 * (rows.length : ℝ)) * η ≤ δ →
    (1 + 2 * (cuts.length : ℝ)) * η ≤ γ →
    B + (rows.length + cuts.length) * (2 * K + 1) < M / 8 →
    T.PathTests D base p X q u job n K η gap probe ds →
    ∃ (L : frame.Copies ds → ℤ × ℤ) (e : ↥(T.grid p X u) ↪ frame.Copies ds),
      (∀ i, destination i = Diagram.Seam.lift M (L i)) ∧
      (∀ i v, |normal v (L i)| ≤
        ((B + (rows.length + cuts.length) * (2 * K + 1) : ℕ) : ℤ)) ∧
      (∀ z, orig.symm (e z).val.1 = z.val.2) ∧
      (∀ z, List.ofFn (e z).val.2 =
        List.ofFn (H.history z).row ++ List.ofFn (H.history z).column) ∧
      (∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|) ∧
      (∀ z, |intercept n (L (e z)) -
        ((H.history z).center.2 - (H.history z).center.1)| ≤ err) ∧
      ∀ (guards : Set ℝ) (realizes : ℕ → Comb M → Projected → Prop),
        (∀ z, ∀ y ∈ guards, 2 * gap < |intercept n (L (e z)) - y|) →
        Readout.Physical orig.symm e L guards (frame.follow ds) n T.plan.fixed.d gap realizes →
        Nonempty (frame.Readout orig.symm ds (frame.follow ds) n T.plan.fixed.d gap realizes
          (T.grid p X u)) := by
  intro rows cuts ds probe err hr hc room tests
  obtain ⟨right, a, b, hf, ha, hb, path⟩ := T.integerPaths ht job near f
  obtain ⟨hA, hC, v, sep, coords⟩ := tests right a b hf ha hb path
  obtain ⟨L, e, center, kind, bits, words, error, _⟩ :=
    H.latticeHistories orig he x hcenter hB (by positivity) hx hy
      (fun _ ↦ true) right a b hf ha hb hr hc hA hC (room.trans_le (by omega : M / 8 ≤ M / 2)) ds path
  have hp (i : frame.ι) : probe (orig.symm i) = scaledCenter (n : ℝ)⁻¹ (x i) := by
    simp only [probe, Equiv.apply_symm_apply]
  have apart := sep.intercept_split ⟨(q, u), job⟩ orig.symm.injective hp a b coords L bits
  have bounded (i : frame.Copies ds) (v : Bool) : |normal v (L i)| ≤
      ((B + (rows.length + cuts.length) * (2 * K + 1) : ℕ) : ℤ) := by
    obtain ⟨r, s, _, eq⟩ := bits i
    rw [eq]
    have le : ∀ j, |Fin.append a b j| ≤ (K : ℤ) := by
      intro j
      cases j using Fin.addCases with
      | left l => rw [Fin.append_left]; exact hA l
      | right l => rw [Fin.append_right]; exact hC l
    exact normal_axisTiles_le v (SplitHistories.axes rows.length cuts.length)
      (Fin.append r s) (Fin.append a b) (x i.val.1) (hB _ _) le
  refine ⟨L, e, center, bounded, kind, words, apart, fun z ↦ (time_error _ _ _).trans (error z), ?_⟩
  intro guards realizes vacant physical
  have inst : Nonempty (ℕ × Fin (abscissas (p (T.winner u)).1 cuts).length) :=
    ⟨0, ⟨0, by rw [length_abscissas]; positivity⟩⟩
  exact ⟨Readout.ofEmbedding (α := ℕ × Fin (abscissas (p (T.winner u)).1 cuts).length) e L guards center kind hg apart vacant physical⟩

end StatMech.Tiles.TorusStencil.Pattern
