module

public import StatMech.FK.Tiles.DirectPlane
public import StatMech.FK.Tiles.FoldIntervals
public import StatMech.FK.Tiles.ProbeBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two orders of the marker cells

A fixed padded interval admits a five-cell partition throughout every probe box. The
endpoints inside the interval move with the probes. Only the identity of the lower
marker matters for the word and its slab plan, so two plans suffice before rounding.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.MarkerChart

open Filter Fold Real

/-- The three even labels fill the space around and between the two marker cells. -/
def word : List ℕ := [0, 1, 2, 3, 4]

/-- The lower marker is determined by the anchor alone. -/
def order (a : ProbePair) : Bool := decide ((a true).2 < (a false).2)

/-- Position of marker `i` when the lower marker is `o`. -/
def index (o i : Bool) : ℕ := if i = o then 1 else 3

/-- The two predicates for the slab plan are `mark o true` and `mark o false`. -/
def mark (o i : Bool) (j : ℕ) : Bool := decide (j = index o i)

theorem index_mem (o i : Bool) : index o i ∈ word := by
  cases o <;> cases i <;> decide

theorem mark_iff (o i : Bool) (j : ℕ) : mark o i j = true ↔ j = index o i := by
  simp [mark]

theorem marked_once (o i : Bool) : marked (mark o i) word = 1 := by
  cases o <;> cases i <;> simp [marked, mark, index, word]

theorem disjoint (o : Bool) (j : ℕ) (h : mark o true j = true) : mark o false j = false := by
  rw [(mark_iff ..).mp h]
  cases o <;> decide

variable {K : Set ProbePair} {levels walls : Finset ℝ} {X G B g lam c₀ : ℝ}
  (P : ProbeBands K levels walls X G) {a p : ProbePair}

/-- One vertical interval `[-R, R]` with room for all protected levels and both bands
of every center. -/
structure Window where
  R : ℝ
  pos : 0 < R
  pad : ∀ y ∈ P.anchors ∪ levels, |y| + 2 * P.H < R

/-- A common interval can also include any prescribed bounded data in `[-A, A]`. -/
theorem exists_window (A : ℝ) : ∃ W : Window P, A + 2 * P.H < W.R := by
  have h : ∀ᶠ R in atTop, ∀ y ∈ P.anchors ∪ levels, |y| + 2 * P.H < R :=
    (P.anchors ∪ levels).eventually_all.mpr fun _ _ ↦ eventually_gt_atTop _
  obtain ⟨R, hR, hA, hpad⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop (A + 2 * P.H)).and h)).exists
  exact ⟨⟨R, hR, hpad⟩, hA⟩

/-- The middle filler has more than two cell heights of clearance. -/
theorem separated (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) :
    P.lower a p (order a) + P.H + 2 * P.H < P.lower a p (!order a) := by
  have h := P.apart a ha
  have hf := (P.interior hp false).2
  have ht := (P.interior hp true).2
  by_cases hlt : (a true).2 < (a false).2
  · rw [abs_of_pos (sub_pos.mpr hlt)] at h
    simp only [order, decide_eq_true hlt, Bool.not_true]
    linarith only [h, hf.2, ht.1, P.pos]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hlt))] at h
    simp only [order, decide_eq_false hlt, Bool.not_false]
    linarith only [h, ht.2, hf.1, P.pos]

namespace Window

variable {P} (W : Window P)

theorem bounds (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) (i : Bool) :
    -W.R + P.H < P.lower a p i ∧ P.lower a p i + P.H < W.R - P.H := by
  have h := W.pad _ (Finset.mem_union_left _ (P.mem_anchors ha i))
  have hi := (P.interior hp i).2
  constructor
  · linarith only [neg_le_abs (a i).2, h, hi.2, P.pos]
  · linarith only [le_abs_self (a i).2, h, hi.1, P.pos]

/-- All remaining solid heights lie strictly inside the same window. -/
theorem contains {x y : ℝ} (h : P.Remaining g x y) :
    y ∈ Set.Ioo (-W.R + 2 * P.H) (W.R - 2 * P.H) := by
  have hl : ∀ z ∈ levels, z ∈ Set.Ioo (-W.R + 2 * P.H) (W.R - 2 * P.H) := by
    intro z hz
    have hpad := W.pad _ (Finset.mem_union_right _ hz)
    exact ⟨by linarith only [neg_le_abs z, hpad], by linarith only [le_abs_self z, hpad]⟩
  rcases h with hy | ⟨_, u, hu, v, hv, ⟨huy, hyv⟩, _⟩
  · exact hl y hy
  exact ⟨(hl u hu).1.trans_le huy, hyv.trans_lt (hl v hv).2⟩

/-- The two prescribed cells and the three intervening or exterior intervals.
Labels outside the initial word are unused. -/
def chart (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) : CellChart ℕ :=
  let b := P.lower a p (order a)
  let c := P.lower a p (!order a)
  { low := fun
      | 0 => -W.R
      | 1 => b
      | 2 => b + P.H
      | 3 => c
      | _ => c + P.H
    height := fun
      | 0 => b - -W.R
      | 1 => P.H
      | 2 => c - (b + P.H)
      | 3 => P.H
      | _ => W.R - (c + P.H)
    pos := by
      intro j
      match j with
      | 0 => exact sub_pos.mpr ((lt_add_of_pos_right _ P.pos).trans (W.bounds ha hp _).1)
      | 1 => exact P.pos
      | 2 => exact sub_pos.mpr ((lt_add_of_pos_right _ (by linarith [P.pos] : 0 < 2 * P.H)).trans
          (separated P ha hp))
      | 3 => exact P.pos
      | _ + 4 => exact sub_pos.mpr ((W.bounds ha hp _).2.trans (sub_lt_self _ P.pos)) }

theorem partition (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) :
    (W.chart ha hp).Partition (-W.R) word := by
  simp [word, CellChart.Partition, chart]

theorem endpoint (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) :
    -W.R + (W.chart ha hp).span (word.map fun j ↦ (j, true)) = W.R := by
  simp [word, CellChart.span, chart]
  ring

theorem marker (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) (i : Bool) :
    let D := W.chart ha hp
    let j := index (order a) i
    D.low j = P.lower a p i ∧ D.height j = P.H := by
  cases e : order a <;> cases i <;> simp [chart, index, e]

/-- The three fillers have a uniform lower bound even when the probes move. -/
theorem fillers (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) :
    let D := W.chart ha hp
    P.H < D.height 0 ∧ 2 * P.H < D.height 2 ∧ P.H < D.height 4 := by
  simp only [chart]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [(W.bounds ha hp (order a)).1]
  · linarith only [separated P ha hp]
  · linarith only [(W.bounds ha hp (!order a)).2]

end Window

/-- The two slab plans depend on the bands, support allowance and gap radius.
Neither a center nor a mesh is used to choose them. -/
def atlas (hB : 0 ≤ B) (hg : 0 < g) (hρ : |lam / π| ≤ 1) (hc₀ : 0 < c₀)
    (o : Bool) : TorusStencil.Pattern lam c₀ :=
  let h := exists_slab_plan (disjoint o) (marked_once o true) (marked_once o false) hρ hc₀
  { f := mark o true
    g := mark o false
    word := word
    η := h.choose
    cells := fun _ ↦ P.cell hB hg
    plan := Classical.choice (h.choose_spec.2 _) }

theorem atlas_eta_pos (hB : 0 ≤ B) (hg : 0 < g) (hρ : |lam / π| ≤ 1) (hc₀ : 0 < c₀)
    (o : Bool) : 0 < (atlas P hB hg hρ hc₀ o).η :=
  (exists_slab_plan (disjoint o) (marked_once o true) (marked_once o false) hρ hc₀).choose_spec.1

theorem atlas_injective (hB : 0 ≤ B) (hg : 0 < g) (hρ : |lam / π| ≤ 1) (hc₀ : 0 < c₀) :
    Function.Injective (atlas P hB hg hρ hc₀) := by
  intro o o' h
  have he := congrArg (fun T ↦ T.f 1) h
  change mark o true 1 = mark o' true 1 at he
  cases o <;> cases o' <;> first | rfl | contradiction

namespace Window

variable {P} (W : Window P) (hB : 0 ≤ B) (hg : 0 < g)

/-- The real partition, its marker labels and the slab schedules refer to the same
probes and opening centers. The margin applies to the marker and the opening center. -/
structure Fits (a p : ProbePair) (T : TorusStencil.Pattern lam c₀) (D : CellChart ℕ) :
    Prop where
  anchor : a ∈ P.centers
  near : dist p a ≤ P.H / 4
  partition : D.Partition (-W.R) T.word
  endpoint : -W.R + D.span (T.word.map fun j ↦ (j, true)) = W.R
  disjoint : ∀ j, T.f j = true → T.g j = false
  once : ∀ i : Bool, marked (if i then T.f else T.g) T.word = 1
  mem : ∀ i, index (order a) i ∈ T.word
  label : ∀ (i : Bool) j, (if i then T.f else T.g) j = true ↔ j = index (order a) i
  cells : ∀ i, T.cells i = P.cell hB hg
  low : ∀ i, D.low (index (order a) i) = P.lower a p i
  height : ∀ i, D.height (index (order a) i) = (T.cells i).H
  interior : ∀ i, let j := index (order a) i
    let I := Set.Ioo (D.low j + P.H / 4) (D.low j + D.height j - P.H / 4)
    (p i).2 ∈ I ∧ (a i).2 ∈ I
  clear : ∀ i, ClearSlabs (p i).1 X P.H B (g / 2) g (T.plan.schedule i).δ
    ((T.plan.schedule i).cuts (p i).1 X) T.plan.k (walls : Set ℝ)

variable (hρ : |lam / π| ≤ 1) (hc₀ : 0 < c₀)

/-- A single atlas entry works on the whole enlarged box about its anchor. -/
theorem fits (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) :
    W.Fits hB hg a p (atlas P hB hg hρ hc₀ (order a)) (W.chart ha hp) where
  anchor := ha
  near := hp
  partition := W.partition ha hp
  endpoint := W.endpoint ha hp
  disjoint := MarkerChart.disjoint (order a)
  once i := by cases i <;> exact marked_once (order a) _
  mem := index_mem (order a)
  label i := by cases i <;> exact mark_iff (order a) _
  cells _ := rfl
  low i := (W.marker ha hp i).1
  height i := (W.marker ha hp i).2
  interior i := by
    dsimp only
    rw [(W.marker ha hp i).1, (W.marker ha hp i).2]
    exact P.interior hp i
  clear := P.clear hB hg (atlas P hB hg hρ hc₀ (order a)).plan ha hp

/-- **Two fixed patterns cover all probe boxes.** For each pair in the set, its anchor
chooses the pattern before any further movement of size at most `H / 8`. Only the real
partition and cut positions need to follow the probes. -/
theorem cover (hp : p ∈ K) :
    ∃ a ∈ P.centers, ∀ q, dist q p ≤ P.H / 8 →
      ∃ D, W.Fits hB hg a q (atlas P hB hg hρ hc₀ (order a)) D := by
  obtain ⟨a, ha, h⟩ := P.cover_with_slack hp
  exact ⟨a, ha, fun q hq ↦ ⟨_, W.fits hB hg hρ hc₀ ha (h q hq)⟩⟩

end Window
end StatMech.Tiles.MarkerChart
