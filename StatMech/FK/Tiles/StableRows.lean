module

public import StatMech.FK.Tiles.RowHistory
import Mathlib.Tactic.Linarith

/-!
# Marker rows after rounding the horizontal cuts

A displacement of a cut contributes at most twice its size to the final ordinate.
The incoming side is tested before reflecting. Its strict margin absorbs the errors
of the preceding reflections and the current cut, for either choice of retained side.
On a row plan every prefix has this margin, so rounding cannot create extra histories.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

open Diagram.BoxFrame Diagram.Seam

namespace RowHistory

variable {d : ℕ} {cs cs' : Fin d → Bool × ℝ} {r : Fin d → Bool}
  {δ g ε y y' t t' μ : ℝ}

/-- The position obtained by following a specified sequence of row bits. -/
abbrev ordinate (cs : Fin d → Bool × ℝ) (y : ℝ) (r : Fin d → Bool) : ℝ :=
  applyMirrors r (fun i ↦ mirror (cs i)) y

/-- The incoming tests in a row history, without prescribing its final position. -/
abbrev Accepted (δ : ℝ) (cs : Fin d → Bool × ℝ) (y : ℝ) (r : Fin d → Bool) : Prop :=
  Survives (fun i ↦ keep δ (cs i)) (fun i ↦ mirror (cs i)) r y

private theorem accepted_succ {cs : Fin (d + 1) → Bool × ℝ} {r : Fin (d + 1) → Bool} :
    Accepted δ cs y r ↔ Accepted δ (Fin.init cs) y (Fin.init r) ∧
      keep δ (cs (Fin.last d)) (ordinate (Fin.init cs) y (Fin.init r)) :=
  Iff.rfl

theorem Reaches.displacement (h : Reaches δ cs y t r) (h' : Reaches g cs' y' t' r)
    (hc : ∀ i, |(cs' i).2 - (cs i).2| ≤ ε) :
    |t' - t| ≤ |y' - y| + 2 * d * ε := by
  have he := AxisHistory.position_perturb (fun _ ↦ false) r (c := fun i ↦ (cs' i).2)
    (e := fun i ↦ (cs i).2) hc (0, y') (0, y)
  rw [h'.position, h.position] at he
  simpa only [AxisHistory.pointError, sub_self, abs_zero, zero_add] using he

private theorem keep_perturb {c c' : Bool × ℝ} {E : ℝ} (h : keep δ c t)
    (hf : c'.1 = c.1) (hc : |c'.2 - c.2| ≤ ε) (ht : |t' - t| ≤ E) (hg : E + ε + g ≤ δ) :
    keep g c' t' := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  cases hb : c.1 <;> simp [keep, hf, hb] at h ⊢ <;> linarith

/-- Keep the same bits, allowing separate initial and cut errors. -/
theorem Accepted.perturb (h : Accepted δ cs y r) (hf : ∀ i, (cs' i).1 = (cs i).1)
    (hc : ∀ i, |(cs' i).2 - (cs i).2| ≤ ε) (hg : |y' - y| + 2 * d * ε + g ≤ δ) :
    Accepted g cs' y' r := by
  induction d with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨hs, hl⟩ := accepted_succ.mp h
    have hε := (abs_nonneg _).trans (hc (Fin.last n))
    rw [Nat.cast_succ] at hg
    have hc' : ∀ i, |(Fin.init cs' i).2 - (Fin.init cs i).2| ≤ ε := fun i ↦ hc i.castSucc
    have hs' := ih (cs' := Fin.init cs') hs (fun i ↦ hf i.castSucc) hc' (by linarith)
    have hp : Reaches δ (Fin.init cs) y (ordinate (Fin.init cs) y (Fin.init r)) (Fin.init r) :=
      ⟨hs, rfl⟩
    refine accepted_succ.mpr ⟨hs', keep_perturb (E := |y' - y| + 2 * n * ε)
      hl (hf _) (hc _) ?_ ?_⟩
    · exact hp.displacement (cs' := Fin.init cs') (g := g) (y' := y') ⟨hs', rfl⟩ hc'
    · linarith

/-- Uniform error in both the marker and the cuts preserves the strict tests with
the remaining margin, and bounds the displacement of the final copy. -/
theorem Reaches.perturb (h : Reaches δ cs y t r) (hf : ∀ i, (cs' i).1 = (cs i).1)
    (hc : ∀ i, |(cs' i).2 - (cs i).2| ≤ ε) (hy : |y' - y| ≤ ε)
    (hg : (1 + 2 * (d : ℝ)) * ε + g ≤ δ) :
    Reaches g cs' y' (ordinate cs' y' r) r ∧
      |ordinate cs' y' r - t| ≤ (1 + 2 * (d : ℝ)) * ε := by
  have hs : Reaches g cs' y' (ordinate cs' y' r) r :=
    ⟨Accepted.perturb h.1 hf hc (by linarith), rfl⟩
  exact ⟨hs, (h.displacement hs hc).trans (by linarith)⟩

variable {lower right : Fin d → Bool} {k : Fin d → ℤ} {p : ℤ × ℤ}

/-- In the real chart the selected half is lower exactly when the order flag
and the child bit differ. -/
def scaledRows (μ : ℝ) (lower right : Fin d → Bool) (k : Fin d → ℤ) (i : Fin d) : Bool × ℝ :=
  (lower i != right i, μ * k i)

/-- The ordinate uses the half-mesh shift of the tile center. The abscissa is unchanged. -/
theorem Reaches.scaled (h : Reaches δ (scaledRows μ lower right k) (scaledCenter μ p).2 t r) :
    scaledCenter μ (applyMirrors r (fun i ↦ reflectTile true (k i)) p) =
      ((scaledCenter μ p).1, t) := by
  change scaledCenter μ (axisTiles (fun _ ↦ false) r k p) = _
  rw [scaledCenter_axisTiles]
  exact h.position _

private theorem side_iff (hμ : 0 < μ) (b : Bool) (k : ℤ) (q : ℤ × ℤ) :
    (if b then q.2 < k else k ≤ q.2) ↔ keep 0 (b, μ * k) (scaledCenter μ q).2 := by
  cases b <;> simp only [keep, scaledCenter, center, Bool.false_eq_true, ↓reduceIte,
    add_zero, mul_lt_mul_iff_right₀ hμ]
  · constructor
    · intro h
      have : (k : ℝ) ≤ q.2 := by exact_mod_cast h
      linarith
    intro h
    by_contra! hn
    have : (q.2 : ℝ) + 1 ≤ k := by exact_mod_cast (show q.2 + 1 ≤ k by omega)
    linarith
  constructor
  · intro h
    have : (q.2 : ℝ) + 1 ≤ k := by exact_mod_cast (show q.2 + 1 ≤ k by omega)
    linarith
  intro h
  exact_mod_cast (show (q.2 : ℝ) < k by linarith)

/-- Both integer side conventions agree exactly with strict tests on scaled centers.
A corner on the seam belongs to the upper half. -/
theorem integer_iff (hμ : 0 < μ) :
    Survives (orderedSide (fun _ ↦ false) lower right k) (fun i ↦ reflectTile true (k i)) r p ↔
      Accepted 0 (scaledRows μ lower right k) (scaledCenter μ p).2 r := by
  induction d with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Survives, accepted_succ]
    have hp := ih (lower := Fin.init lower) (right := Fin.init right) (k := Fin.init k)
      (r := Fin.init r)
    refine (and_congr hp Iff.rfl).trans (and_congr_right ?_)
    intro hs
    have ha : Reaches 0 (scaledRows μ (Fin.init lower) (Fin.init right) (Fin.init k))
        (scaledCenter μ p).2 _ (Fin.init r) := ⟨hs, rfl⟩
    have he := side_iff hμ (lower (Fin.last n) != right (Fin.last n)) (k (Fin.last n))
      (applyMirrors (Fin.init r) (fun i ↦ reflectTile true (Fin.init k i)) p)
    rw [ha.scaled] at he
    exact he

/-- A surviving ideal row gives an actual integer history with the same reflection bits.
The estimate is uniform in the mesh and the positions of all the cuts. -/
theorem Reaches.stableInteger (h : Reaches δ cs y t r) (hμ : 0 < μ)
    (hf : ∀ i, (lower i != right i) = (cs i).1)
    (hc : ∀ i, |μ * k i - (cs i).2| ≤ ε) (hy : |(scaledCenter μ p).2 - y| ≤ ε)
    (hg : (1 + 2 * (d : ℝ)) * ε ≤ δ) :
    Survives (orderedSide (fun _ ↦ false) lower right k) (fun i ↦ reflectTile true (k i)) r p ∧
      |(scaledCenter μ (applyMirrors r (fun i ↦ reflectTile true (k i)) p)).2 - t| ≤
        (1 + 2 * (d : ℝ)) * ε := by
  obtain ⟨hs, he⟩ := h.perturb (cs' := scaledRows μ lower right k) (g := 0) hf hc hy
    (by rwa [add_zero])
  exact ⟨(integer_iff hμ).mpr hs.1, by rw [hs.scaled]; exact he⟩

/-- Every prefix projects all its surviving copies away from the next cut.
This also controls the histories discarded on that cut. -/
inductive Cleared (δ y : ℝ) : List (Bool × ℝ) → Prop
  | nil : Cleared δ y []
  | snoc {rows : List (Bool × ℝ)} {c : Bool × ℝ} (h : Cleared δ y rows)
      (away : ∀ u, axisProjection rows u = y → u + δ < c.2 ∨ c.2 + δ < u) :
      Cleared δ y (rows ++ [c])

private theorem keep_of_away {c c' : Bool × ℝ} {E : ℝ} (h : keep 0 c' t')
    (ha : t + δ < c.2 ∨ c.2 + δ < t) (hf : c'.1 = c.1)
    (hc : |c'.2 - c.2| ≤ ε) (ht : |t' - t| ≤ E) (hg : E + ε ≤ δ) :
    keep δ c t := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  cases hb : c.1 <;> simp [keep, hf, hb] at h ⊢ <;> rcases ha with ha | ha <;> linarith

variable {rows : List (Bool × ℝ)}

/-- No new bit vector can pass the perturbed side tests. A final inventory alone
would not give the separation needed at earlier discards. -/
theorem Cleared.recover (h : Cleared δ y rows) (hδ : 0 ≤ δ) (he : List.ofFn cs = rows)
    (hf : ∀ i, (cs' i).1 = (cs i).1) (hc : ∀ i, |(cs' i).2 - (cs i).2| ≤ ε)
    (hg : |y' - y| + 2 * d * ε ≤ δ) (hs : Accepted 0 cs' y' r) :
    Accepted δ cs y r := by
  induction h generalizing d with
  | nil =>
    have : d = 0 := by simpa using congrArg List.length he
    subst d
    exact True.intro
  | @snoc rows c h ha ih =>
    cases d with
    | zero => simp at he
    | succ n =>
      rw [List.ofFn_succ', List.concat_eq_append] at he
      obtain ⟨hep, hel⟩ := List.append_inj' he rfl
      change List.ofFn (Fin.init cs) = rows at hep
      have ec : cs (Fin.last n) = c := List.singleton_inj.mp hel
      have hε := (abs_nonneg _).trans (hc (Fin.last n))
      rw [Nat.cast_succ] at hg
      obtain ⟨hp', hl'⟩ := accepted_succ.mp hs
      have hc' : ∀ i, |(Fin.init cs' i).2 - (Fin.init cs i).2| ≤ ε := fun i ↦ hc i.castSucc
      have hp := ih (cs := Fin.init cs) (cs' := Fin.init cs') (r := Fin.init r)
        hep (fun i ↦ hf i.castSucc) hc' (by linarith) hp'
      have hr : Reaches δ (Fin.init cs) y (ordinate (Fin.init cs) y (Fin.init r)) (Fin.init r) :=
        ⟨hp, rfl⟩
      have hproj := hr.projects hδ
      rw [hep] at hproj
      refine accepted_succ.mpr ⟨hp, keep_of_away (E := |y' - y| + 2 * n * ε)
        hl' ?_ (hf _) (hc _) ?_ (by linarith)⟩
      · rw [ec]
        exact ha _ hproj
      exact hr.displacement (cs' := Fin.init cs') (g := 0) (y' := y') ⟨hp', rfl⟩ hc'

/-- With clearance at every prefix, the actual integer bits are precisely the ideal ones. -/
theorem Cleared.integer_iff (h : Cleared δ y rows) (hδ : 0 ≤ δ) (hμ : 0 < μ)
    {lower right : Fin rows.length → Bool} {k : Fin rows.length → ℤ}
    (hf : ∀ i, (lower i != right i) = (rows.get i).1)
    (hc : ∀ i, |μ * k i - (rows.get i).2| ≤ ε) (hy : |(scaledCenter μ p).2 - y| ≤ ε)
    (hg : (1 + 2 * (rows.length : ℝ)) * ε ≤ δ) (r : Fin rows.length → Bool) :
    Survives (orderedSide (fun _ ↦ false) lower right k) (fun i ↦ reflectTile true (k i)) r p ↔
      Accepted δ rows.get y r := by
  rw [RowHistory.integer_iff hμ]
  exact ⟨h.recover hδ (List.ofFn_get rows) hf hc (by linarith),
    fun hs ↦ hs.perturb hf hc (by linarith)⟩

end RowHistory

open RowHistory

variable {α : Type*} {D : CellChart α} {a y δ : ℝ} {x : α}
  {v : List (α × Bool)} {rows : List (Bool × ℝ)}

private theorem cleared_endRows (h : D.RowInventory x δ y a v rows) (hc : Cleared δ y rows)
    (d : ℕ) : Cleared δ y (rows ++ D.endRows a d v) := by
  induction d generalizing v rows with
  | zero => simpa [CellChart.endRows] using hc
  | succ d ih =>
    have h' : D.RowInventory x δ y a (v ++ reflectWord v)
        (rows ++ [(true, D.seam a v v.length)]) := by
      simpa [CellChart.start, orientedFold] using h.fold false v.length
    simpa [CellChart.endRows] using ih h' (hc.snoc (fun _ ht ↦ h.away ht v.length))

/-- Prefix clearance holds on every path of a row plan, including whole-word end folds. -/
theorem RowPlan.cleared (T : RowPlan α) (h : T.chart.Partition T.origin T.initial)
    (hx : x ∈ T.initial) (hδ : 0 ≤ δ)
    (hy : y ∈ Set.Ioo (T.chart.low x + δ) (T.chart.low x + T.chart.height x - δ))
    (q : List Bool) (d : ℕ) :
    Cleared δ y (T.rows q ++ T.chart.endRows (T.base q) d (T.cells q)) := by
  have inv (q : List Bool) :
      T.chart.RowInventory x δ y (T.base q) (T.cells q) (T.rows q) := by
    simpa [endCells, CellChart.endRows] using T.rowInventory h hx hδ hy q 0
  refine cleared_endRows (inv q) ?_ d
  induction q with
  | nil => exact .nil
  | cons b q ih =>
    rw [T.rows_cons]
    exact ih.snoc (fun _ ht ↦ (inv q).away ht (T.index q))

/-- Choose the correspondence before rounding. For every sufficiently close integer
realization each marked row retains its bits, and the rounded center stays strictly
in that very cell of the original chart. -/
theorem CellChart.RowInventory.stableIntegerRows (h : D.RowInventory x δ y a v rows) :
    ∃ e : {i : ℕ // (v.map Prod.fst)[i]? = some x} ≃ Bits δ y rows,
      ∀ (μ ε : ℝ) (p : ℤ × ℤ) (lower right : Fin rows.length → Bool) (k : Fin rows.length → ℤ),
        0 < μ → (∀ j, (lower j != right j) = (rows.get j).1) →
        (∀ j, |μ * k j - (rows.get j).2| ≤ ε) → |(scaledCenter μ p).2 - y| ≤ ε →
        (1 + 2 * (rows.length : ℝ)) * ε ≤ δ → ∀ i,
        let r := (e i).val
        let t := ordinate rows.get y r
        let q := applyMirrors r (fun j ↦ reflectTile true (k j)) p
        Survives (orderedSide (fun _ ↦ false) lower right k) (fun j ↦ reflectTile true (k j)) r p ∧
          |(scaledCenter μ q).2 - t| ≤ (1 + 2 * (rows.length : ℝ)) * ε ∧
          (scaledCenter μ q).2 ∈ Set.Ioo (D.seam a v i.val) (D.seam a v (i.val + 1)) := by
  obtain ⟨e, he⟩ := h.histories
  refine ⟨e, ?_⟩
  intro μ ε p lower right k hμ hf hc hy hg i
  have hr : Reaches δ rows.get y (ordinate rows.get y (e i).val) (e i).val :=
    ⟨(e i).property, rfl⟩
  obtain ⟨hs, ht⟩ := hr.stableInteger hμ hf hc hy hg
  refine ⟨hs, ht, ?_⟩
  have hp := hr.projects h.nonneg
  rw [List.ofFn_get] at hp
  have hi : ordinate rows.get y (e i).val ∈
      Set.Ioo (D.seam a v i.val) (D.seam a v (i.val + 1)) := he i
  obtain ⟨hl, hu⟩ := abs_le.mp (ht.trans hg)
  constructor
  · rcases h.away hp i.val with ha | ha <;> linarith only [ha, hl, hi.1, h.nonneg]
  rcases h.away hp (i.val + 1) with ha | ha <;> linarith only [ha, hu, hi.2, h.nonneg]

end StatMech.Tiles.Fold

namespace StatMech.Tiles.MarkerChart

open Fold Fold.RowHistory Diagram.BoxFrame Diagram.Seam

/-- In the five-cell chart the exact rounded inventory follows from the numerical
error bounds and the prescribed sides alone. The same margin works for either
marker, every menu path and every number of end folds. -/
theorem Window.integerRows {K : Set ProbePair} {levels walls : Finset ℝ}
    {X G : ℝ} {P : ProbeBands K levels walls X G} (W : Window P)
    {a p : ProbePair} (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4)
    (jobs : List (Request ℕ)) (i : Bool) (q : List Bool) (d : ℕ) :
    let D := W.chart ha hp
    let T := RowPlan.mk D (-W.R) word jobs
    let rows := T.rows q ++ D.endRows (T.base q) d (T.cells q)
    let v := endCells d (T.cells q)
    ∀ (μ ε : ℝ) (u : ℤ × ℤ) (lower right : Fin rows.length → Bool) (k : Fin rows.length → ℤ),
      0 < μ → (∀ j, (lower j != right j) = (rows.get j).1) →
      (∀ j, |μ * k j - (rows.get j).2| ≤ ε) → |(scaledCenter μ u).2 - (p i).2| ≤ ε →
      (1 + 2 * (rows.length : ℝ)) * ε ≤ P.H / 4 →
      ∃ e : {j : ℕ // (v.map Prod.fst)[j]? = some (index (order a) i)} ≃
        {r // Survives (orderedSide (fun _ ↦ false) lower right k)
          (fun j ↦ reflectTile true (k j)) r u}, ∀ j,
        let r := (e j).val
        let t := ordinate rows.get (p i).2 r
        let b := (scaledCenter μ (applyMirrors r (fun m ↦ reflectTile true (k m)) u)).2
        Reaches (P.H / 4) rows.get (p i).2 t r ∧
          |b - t| ≤ (1 + 2 * (rows.length : ℝ)) * ε ∧
          b ∈ Set.Ioo (D.seam (T.base q) v j.val) (D.seam (T.base q) v (j.val + 1)) := by
  intro D T rows v μ ε u lower right k hμ hf hc hy hg
  have h := W.rowInventory ha hp jobs i q d
  have hi : (p i).2 ∈ Set.Ioo (D.low (index (order a) i) + P.H / 4)
      (D.low (index (order a) i) + D.height (index (order a) i) - P.H / 4) := h.interior
  have hsep := T.cleared (W.partition ha hp) (index_mem _ _) h.nonneg hi q d
  obtain ⟨e, he⟩ := h.stableIntegerRows
  refine ⟨e.trans (Equiv.subtypeEquivRight fun r ↦
    (hsep.integer_iff h.nonneg hμ hf hc hy hg r).symm), ?_⟩
  intro j
  exact ⟨⟨(e j).property, rfl⟩, (he μ ε u lower right k hμ hf hc hy hg j).2⟩

end StatMech.Tiles.MarkerChart
