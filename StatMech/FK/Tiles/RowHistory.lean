module

public import StatMech.FK.Tiles.CenterTrace
public import StatMech.FK.Tiles.MarkerChart
public import StatMech.FK.Tiles.MenuSlabs
import Mathlib.Tactic.Linarith

/-!
# Reflection histories of marker rows

A marker lies strictly inside one cell of the initial partition. Its distance from both
ends gives a margin for every ideal row cut, including the end folds. The preimages under
the inverse projection are exactly the surviving forward histories. Each has one bit per
cut on its own path.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles

open Diagram.BoxFrame Diagram.Seam
namespace Fold

namespace RowHistory

variable {n : ℕ} {cs : Fin n → Bool × ℝ} {r : Fin n → Bool} {δ y t : ℝ}
  {rows : List (Bool × ℝ)}

/-- Incoming side test with margin `δ`. A true projection flag keeps the lower part. -/
def keep (δ : ℝ) (c : Bool × ℝ) (u : ℝ) : Prop :=
  if c.1 then u + δ < c.2 else c.2 + δ < u

/-- Reflection of the ordinate across the horizontal cut. -/
def mirror (c : Bool × ℝ) (u : ℝ) : ℝ := 2 * c.2 - u

/-- A history starts at `y`, survives every incoming side test and ends at `t`. -/
def Reaches (δ : ℝ) (cs : Fin n → Bool × ℝ) (y t : ℝ) (r : Fin n → Bool) : Prop :=
  Survives (fun i ↦ keep δ (cs i)) (fun i ↦ mirror (cs i)) r y ∧
    applyMirrors r (fun i ↦ mirror (cs i)) y = t

/-- All histories of one marker on a path, with no bits for off-path cuts. -/
abbrev Bits (δ y : ℝ) (rows : List (Bool × ℝ)) :=
  {r : Fin rows.length → Bool // Survives (fun i ↦ keep δ (rows.get i))
    (fun i ↦ mirror (rows.get i)) r y}

/-- The same bits give the two-dimensional position without changing the abscissa. -/
theorem Reaches.position (h : Reaches δ cs y t r) (x : ℝ) :
    AxisHistory.position (fun _ ↦ false) r (fun i ↦ (cs i).2) (x, y) = (x, t) := by
  rw [← h.2]
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AxisHistory.position, applyMirrors]
    have hp : AxisHistory.position (Fin.init fun _ : Fin (n + 1) ↦ false) (Fin.init r)
        (Fin.init fun i ↦ (cs i).2) (x, y) =
        (x, applyMirrors (Fin.init r) (Fin.init fun i ↦ mirror (cs i)) y) :=
      ih (cs := Fin.init cs) (r := Fin.init r)
    rw [hp]
    cases r (Fin.last n) <;> simp [AxisHistory.step, mirror]

private def parent (c : Bool × ℝ) (t : ℝ) : ℝ :=
  if c.1 then min t (2 * c.2 - t) else max t (2 * c.2 - t)

private def bit (c : Bool × ℝ) (t : ℝ) : Bool :=
  if c.1 then decide (c.2 < t) else decide (t < c.2)

private def child (c : Bool × ℝ) (r : Bool) (u : ℝ) : ℝ :=
  if r then mirror c u else u

private theorem snoc_projection (rows : List (Bool × ℝ)) (c : Bool × ℝ) (t : ℝ) :
    axisProjection (rows ++ [c]) t = axisProjection rows (parent c t) := by
  simp [axisProjection, List.foldr_append, parent]

private theorem decode (c : Bool × ℝ) (t : ℝ) :
    child c (bit c t) (parent c t) = t := by
  obtain ⟨b, a⟩ := c
  cases b <;> simp [bit, parent, child, mirror, max_def, min_def] <;>
    split_ifs <;> linarith

private theorem encode {c : Bool × ℝ} {u : ℝ} (hδ : 0 ≤ δ) (h : keep δ c u) (b : Bool) :
    parent c (child c b u) = u ∧ bit c (child c b u) = b := by
  obtain ⟨s, a⟩ := c
  cases s <;> cases b <;>
    simp only [keep, bit, parent, child, mirror, max_def, min_def, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢ <;>
    constructor <;> (try split_ifs) <;> linarith

private theorem reaches_succ {cs : Fin (n + 1) → Bool × ℝ} {r : Fin (n + 1) → Bool} :
    Reaches δ cs y t r ↔
      ∃ u, Reaches δ (Fin.init cs) y u (Fin.init r) ∧ keep δ (cs (Fin.last n)) u ∧
        child (cs (Fin.last n)) (r (Fin.last n)) u = t := by
  simp only [Reaches, Survives, applyMirrors, child, Fin.init]
  constructor
  · exact fun h ↦ ⟨_, ⟨h.1.1, rfl⟩, h.1.2, h.2⟩
  · rintro ⟨u, ⟨hs, rfl⟩, hk, he⟩
    exact ⟨⟨hs, hk⟩, he⟩

/-- Any surviving forward history inverts the projection. -/
theorem Reaches.projects (h : Reaches δ cs y t r) (hδ : 0 ≤ δ) :
    axisProjection (List.ofFn cs) t = y := by
  induction n generalizing t with
  | zero => simpa [axisProjection, applyMirrors] using h.2.symm
  | succ n ih =>
    obtain ⟨u, hu, hk, rfl⟩ := reaches_succ.mp h
    rw [List.ofFn_succ', List.concat_eq_append, snoc_projection, (encode hδ hk _).1]
    exact ih hu

/-- Unique decoding on the entire fiber over `y`, with all incoming margins strict. -/
def Generated (δ y : ℝ) (rows : List (Bool × ℝ)) : Prop :=
  ∀ {n : ℕ} {cs : Fin n → Bool × ℝ}, List.ofFn cs = rows →
    ∀ t, axisProjection rows t = y → ∃! r, Reaches δ cs y t r

theorem Generated.nil (δ y : ℝ) : Generated δ y [] := by
  intro n cs he t ht
  cases n with
  | zero => exact ⟨Fin.elim0, ⟨trivial, ht.symm⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  | succ n => simp [List.ofFn_succ] at he

/-- Extend exactly by the bit recording the side of the new image. Only preimages of
the given marker need to avoid the new cut. -/
theorem Generated.snoc {c : Bool × ℝ} (h : Generated δ y rows) (hδ : 0 ≤ δ)
    (away : ∀ u, axisProjection rows u = y → u + δ < c.2 ∨ c.2 + δ < u) :
    Generated δ y (rows ++ [c]) := by
  intro n cs he t ht
  cases n with
  | zero => simp at he
  | succ n =>
    rw [List.ofFn_succ', List.concat_eq_append] at he
    obtain ⟨he₁, he₂⟩ := List.append_inj' he rfl
    have ec : cs (Fin.last n) = c := by simpa using he₂
    rw [snoc_projection] at ht
    have hk : keep δ c (parent c t) := by
      have ha := away _ ht
      obtain ⟨s, a⟩ := c
      cases s <;> simp [keep, parent, min_def, max_def] at ha ⊢ <;>
        split_ifs at ha ⊢ <;> rcases ha with ha | ha <;> linarith
    obtain ⟨r, hr, hu⟩ := h (cs := Fin.init cs) he₁ _ ht
    refine ⟨Fin.snoc r (bit c t), reaches_succ.mpr ?_, ?_⟩
    · rw [Fin.init_snoc, Fin.snoc_last, ec]
      exact ⟨_, hr, hk, decode c t⟩
    intro s hs
    obtain ⟨u, hrs, hks, hes⟩ := reaches_succ.mp hs
    rw [ec] at hks hes
    obtain ⟨hp, hb⟩ := encode hδ hks (s (Fin.last n))
    rw [hes] at hp hb
    subst u
    rw [← Fin.snoc_init_self s, hu _ hrs, hb]

end RowHistory

namespace CellChart

variable {α : Type*} {D : CellChart α} {a y δ t : ℝ} {w : List α} {v : List (α × Bool)}
  {x z : α} {P : ℝ → ℝ} {i j : ℕ}

private theorem Partition.bounds (h : D.Partition a w) (hx : x ∈ w) :
    a ≤ D.low x ∧ D.low x + D.height x ≤ a + D.span (w.map fun u ↦ (u, true)) := by
  induction w generalizing a with
  | nil => simp at hx
  | cons z w ih =>
    rw [Partition] at h
    rw [List.map_cons, span_cons]
    dsimp only
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h.1]
      exact ⟨le_rfl, by linarith only [D.span_nonneg (w.map fun u ↦ (u, true))]⟩
    obtain ⟨hl, hr⟩ := ih h.2 hx
    exact ⟨(le_add_of_nonneg_right (D.pos z).le).trans hl, by linarith only [hr]⟩

private theorem Partition.isolated (h : D.Partition a w) (hx : x ∈ w)
    (hy : y ∈ Set.Ioo (D.low x) (D.low x + D.height x)) (hz : z ∈ w)
    (hyz : y ∈ Set.Icc (D.low z) (D.low z + D.height z)) : z = x := by
  induction w generalizing a with
  | nil => simp at hx
  | cons u w ih =>
    rw [Partition] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · linarith only [h.1, hy.2, hyz.1, (h.2.bounds hz').1]
    · linarith only [h.1, hy.1, hyz.2, (h.2.bounds hx').1]
    exact ih h.2 hx' hz'

/-- Physical seams are ordered even if indices beyond the word length are allowed. -/
theorem seam_mono (D : CellChart α) (a : ℝ) (v : List (α × Bool)) :
    Monotone (D.seam a v) := by
  intro i j hij
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  have eq (l r : List (α × Bool)) : D.span (l ++ r) = D.span l + D.span r := by simp [span]
  rw [seam, seam, List.take_add, eq]
  exact add_le_add_right (le_add_of_nonneg_right (D.span_nonneg _)) _

theorem seam_succ (D : CellChart α) (a : ℝ) (hi : (v.map Prod.fst)[i]? = some x) :
    D.seam a v (i + 1) = D.seam a v i + D.height x := by
  rw [List.getElem?_map] at hi
  cases he : v[i]? with
  | none => simp [he] at hi
  | some u =>
    have hx : u.1 = x := by simpa [he] using hi
    simp [seam, List.take_add_one, he, span, hx, add_assoc]

private theorem Tracks.locate (h : D.Tracks P a v)
    (hi : ∀ z ∈ v.map Prod.fst, y ∈ Set.Icc (D.low z) (D.low z + D.height z) → z = x)
    (hy : y ∈ Set.Ioo (D.low x + δ) (D.low x + D.height x - δ))
    (ht : t ∈ Set.Ioo a (a + D.span v)) (he : P t = y) :
    ∃ i : ℕ, (v.map Prod.fst)[i]? = some x ∧ D.seam a v i + δ < t ∧
      t + δ < D.seam a v (i + 1) := by
  induction v generalizing a with
  | nil => simp at ht
  | cons u v ih =>
    obtain ⟨z, o⟩ := u
    rw [Tracks] at h
    by_cases hle : t ≤ a + D.height z
    · have eq := h.1 (t - a) ⟨sub_nonneg.mpr ht.1.le, by dsimp; linarith only [hle]⟩
      rw [add_sub_cancel, he] at eq
      have hz : z = x := by
        apply hi z (by simp)
        cases o <;> simp [value] at eq <;> constructor <;> linarith only [eq, ht.1, hle]
      subst z
      refine ⟨0, by simp, ?_⟩
      simp only [seam, List.take_zero, List.take_succ_cons, span_nil, span_cons]
      cases o <;> simp [value] at eq <;> constructor <;> linarith only [eq, hy.1, hy.2]
    have ht' : t ∈ Set.Ioo (a + D.height z) (a + D.height z + D.span v) := by
      rw [span_cons] at ht
      exact ⟨lt_of_not_ge hle, by simpa [add_assoc] using ht.2⟩
    obtain ⟨i, hx, hl, hr⟩ := ih h.2 (fun u hu ↦ hi u (by simp [hu])) ht'
    exact ⟨i + 1, by simpa using hx, by simpa [seam, add_assoc] using hl,
      by simpa [seam, add_assoc] using hr⟩

private theorem Tracks.cell_inj (h : D.Tracks P a v) (hi : (v.map Prod.fst)[i]? = some x) :
    Set.InjOn P (Set.Ioo (D.seam a v i) (D.seam a v (i + 1))) := by
  have hs := (h.cut i).2
  rw [D.seam_succ a hi]
  rw [List.getElem?_map, ← Nat.add_zero i, ← List.getElem?_drop] at hi
  cases he : v.drop i with
  | nil => simp [he] at hi
  | cons z w =>
    have hz : z.1 = x := by simpa [he] using hi
    subst x
    rw [he, Tracks] at hs
    intro s hu t hv hst
    have eq (u : ℝ) (h : u ∈ Set.Ioo (D.seam a v i) (D.seam a v i + D.height z.1)) :
        P u = D.value z (u - D.seam a v i) := by
      simpa using hs.1 (u - D.seam a v i) ⟨sub_nonneg.mpr h.1.le, by linarith only [h.2]⟩
    rw [eq s hu, eq t hv] at hst
    cases ho : z.2 <;> simpa [value, ho] using hst

/-- The geometric invariant at a node, with no restriction on its depth. -/
structure RowInventory (D : CellChart α) (x : α) (δ y a : ℝ) (v : List (α × Bool))
    (rows : List (Bool × ℝ)) : Prop where
  nonneg : 0 ≤ δ
  interior : y ∈ Set.Ioo (D.low x + δ) (D.low x + D.height x - δ)
  isolated : ∀ z ∈ v.map Prod.fst, y ∈ Set.Icc (D.low z) (D.low z + D.height z) → z = x
  tracks : D.Tracks (axisProjection rows) a v
  bounded : ∀ t, axisProjection rows t = y → t ∈ Set.Ioo a (a + D.span v)
  generated : RowHistory.Generated δ y rows

theorem Partition.rowInventory (h : D.Partition a w) (hx : x ∈ w) (hδ : 0 ≤ δ)
    (hy : y ∈ Set.Ioo (D.low x + δ) (D.low x + D.height x - δ)) :
    D.RowInventory x δ y a (w.map fun u ↦ (u, true)) [] := by
  have hi : y ∈ Set.Ioo (D.low x) (D.low x + D.height x) := by
    constructor <;> linarith only [hy.1, hy.2, hδ]
  refine ⟨hδ, hy, ?_, h.tracks, ?_, RowHistory.Generated.nil δ y⟩
  · intro z hz
    exact h.isolated hx hi (by simpa [Function.comp_def] using hz)
  intro t ht
  change t = y at ht
  subst t
  exact ⟨(h.bounds hx).1.trans_lt hi.1, hi.2.trans_le (h.bounds hx).2⟩

namespace RowInventory

variable {rows : List (Bool × ℝ)}

/-- All preimages are interior marker copies, including those outside the deep runs. -/
theorem locate (h : D.RowInventory x δ y a v rows) (ht : axisProjection rows t = y) :
    ∃ i : ℕ, (v.map Prod.fst)[i]? = some x ∧ D.seam a v i + δ < t ∧
      t + δ < D.seam a v (i + 1) :=
  h.tracks.locate h.isolated h.interior (h.bounded t ht) ht

/-- Every possible cut between rows misses all incoming copies by the same margin. -/
theorem away (h : D.RowInventory x δ y a v rows) (ht : axisProjection rows t = y) (j : ℕ) :
    t + δ < D.seam a v j ∨ D.seam a v j + δ < t := by
  obtain ⟨i, _, hl, hr⟩ := h.locate ht
  rcases le_or_gt j i with hj | hj
  · exact Or.inr ((add_le_add_left (D.seam_mono a v hj) δ).trans_lt hl)
  exact Or.inl (hr.trans_le (D.seam_mono a v hj))

/-- Each fold keeps exactly its strict side. The cut can be internal or at either end. -/
theorem fold (h : D.RowInventory x δ y a v rows) (b : Bool) (j : ℕ) :
    D.RowInventory x δ y (D.start a v (b, j)) (orientedFold v (b, j))
      (rows ++ [(!b, D.seam a v j)]) := by
  refine ⟨h.nonneg, h.interior, ?_, h.tracks.fold (b, j), ?_,
    RowHistory.Generated.snoc h.generated h.nonneg (fun _ ht ↦ h.away ht j)⟩
  · intro z hz
    apply h.isolated z
    rw [orientedFold_labels] at hz
    cases b
    · exact (List.take_sublist j _).subset (by simpa [foldLeft] using hz)
    · exact (List.drop_sublist j _).subset (by simpa [foldRight] using hz)
  intro t ht
  rw [RowHistory.snoc_projection] at ht
  have hu := h.bounded _ ht
  have sum (l r : List (α × Bool)) : D.span (l ++ r) = D.span l + D.span r := by simp [span]
  have hs : D.seam a v j + D.span (v.drop j) = a + D.span v := by
    rw [seam, add_assoc, ← sum, List.take_append_drop]
  cases b
  · have hl : a < min t (2 * D.seam a v j - t) := hu.1
    obtain ⟨hl₁, hl₂⟩ := lt_min_iff.mp hl
    simp only [start, orientedFold, Bool.false_eq_true, ↓reduceIte, sum, span_reflect]
    exact ⟨hl₁, by unfold seam at hl₂; linarith only [hl₂]⟩
  · have hr : max t (2 * D.seam a v j - t) < a + D.span v := hu.2
    obtain ⟨hr₁, hr₂⟩ := max_lt_iff.mp hr
    simp only [start, orientedFold, ↓reduceIte, sum, span_reflect]
    constructor <;> linarith only [hs, hr₁, hr₂]

/-- Repeated upper-end folds append one bit each and never decrease the margin. -/
theorem endRows (h : D.RowInventory x δ y a v rows) (d : ℕ) :
    D.RowInventory x δ y a (endCells d v) (rows ++ D.endRows a d v) := by
  induction d generalizing v rows with
  | zero => simpa [endCells, CellChart.endRows]
  | succ d ih =>
    have h' : D.RowInventory x δ y a (v ++ reflectWord v)
        (rows ++ [(true, D.seam a v v.length)]) := by
      simpa [start, orientedFold] using h.fold false v.length
    simpa [endCells, CellChart.endRows] using ih h'

/-- Every preimage has a unique strict forward history using the given chronological
list of cuts. The margin is the same at every step. -/
theorem preimage (h : D.RowInventory x δ y a v rows) (ht : axisProjection rows t = y) :
    ∃! r, RowHistory.Reaches δ rows.get y t r :=
  h.generated (List.ofFn_get rows) t ht

/-- An occurrence of the marker label gives exactly one surviving bit vector ending
in that oriented cell. This includes all the deep row indices. -/
theorem marked (h : D.RowInventory x δ y a v rows) (hi : (v.map Prod.fst)[i]? = some x) :
    ∃! r, ∃ t ∈ Set.Ioo (D.seam a v i) (D.seam a v (i + 1)),
      RowHistory.Reaches δ rows.get y t r := by
  have hy : y ∈ Set.Ioo (D.low x) (D.low x + D.height x) := by
    constructor <;> linarith only [h.interior.1, h.interior.2, h.nonneg]
  obtain ⟨t, ht, hp⟩ := h.tracks.marker hi hy
  rw [← D.seam_succ a hi] at ht
  obtain ⟨r, hr, hur⟩ := h.preimage hp
  refine ⟨r, ⟨t, ht, hr⟩, ?_⟩
  rintro s ⟨u, hu, hs⟩
  have he := hs.projects h.nonneg
  rw [List.ofFn_get] at he
  have : u = t := h.tracks.cell_inj hi hu ht (he.trans hp.symm)
  exact hur s (this ▸ hs)

/-- Counting marked indices counts precisely the surviving bit vectors, with their
forward positions in the corresponding cells. No distinctness of abscissas is needed. -/
theorem histories (h : D.RowInventory x δ y a v rows) :
    ∃ e : {i : ℕ // (v.map Prod.fst)[i]? = some x} ≃ RowHistory.Bits δ y rows,
      ∀ i, applyMirrors (e i).val (fun j ↦ RowHistory.mirror (rows.get j)) y ∈
        Set.Ioo (D.seam a v i.val) (D.seam a v (i.val + 1)) := by
  let I := {i : ℕ // (v.map Prod.fst)[i]? = some x}
  let pos := fun b : RowHistory.Bits δ y rows ↦
    applyMirrors b.val (fun j ↦ RowHistory.mirror (rows.get j)) y
  have hex (i : I) : ∃ b : RowHistory.Bits δ y rows,
      pos b ∈ Set.Ioo (D.seam a v i.val) (D.seam a v (i.val + 1)) := by
    obtain ⟨r, t, ht, hr⟩ := (h.marked i.property).exists
    rw [← hr.2] at ht
    exact ⟨⟨r, hr.1⟩, ht⟩
  let f := fun i ↦ (hex i).choose
  have hf (i : I) : pos (f i) ∈ Set.Ioo (D.seam a v i.val) (D.seam a v (i.val + 1)) :=
    (hex i).choose_spec
  have mono {i j : I} (hij : i.val < j.val) : pos (f i) < pos (f j) :=
    (hf i).2.trans ((D.seam_mono a v hij).trans_lt (hf j).1)
  have hinj : Function.Injective f := by
    intro i j he
    have hp := congrArg pos he
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact ((mono hij).ne hp).elim
    · exact Subtype.ext hij
    · exact ((mono hij).ne hp.symm).elim
  have hsur : Function.Surjective f := by
    intro b
    have hr : RowHistory.Reaches δ rows.get y (pos b) b.val := ⟨b.property, rfl⟩
    have hp := hr.projects h.nonneg
    rw [List.ofFn_get] at hp
    obtain ⟨i, hi, hl, hu⟩ := h.locate hp
    let j : I := ⟨i, hi⟩
    refine ⟨j, Subtype.ext ((h.marked hi).unique ?_ ?_)⟩
    · exact ⟨_, hf j, (f j).property, rfl⟩
    · exact ⟨_, ⟨by linarith only [hl, h.nonneg], by linarith only [hu, h.nonneg]⟩, hr⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hf⟩

end RowInventory
end CellChart

variable {α : Type*}

/-- On any menu path, all marked rows after any number of whole-word end folds
correspond to strict histories at exactly the seams recorded in the plan. -/
theorem RowPlan.rowInventory (T : RowPlan α) (h : T.chart.Partition T.origin T.initial)
    {x : α} (hx : x ∈ T.initial) {δ y : ℝ} (hδ : 0 ≤ δ)
    (hy : y ∈ Set.Ioo (T.chart.low x + δ) (T.chart.low x + T.chart.height x - δ))
    (q : List Bool) (d : ℕ) :
    T.chart.RowInventory x δ y (T.base q) (endCells d (T.cells q))
      (T.rows q ++ T.chart.endRows (T.base q) d (T.cells q)) := by
  apply CellChart.RowInventory.endRows
  induction q with
  | nil => exact h.rowInventory hx hδ hy
  | cons b q ih =>
    rw [T.base_cons, T.cells_cons, T.rows_cons]
    exact ih.fold b (T.index q)

end Fold

open Fold

/-- The five-cell chart has one margin `H/4` for both markers, throughout every enlarged
probe box, independently of the menu, the path and the number of end folds. -/
theorem MarkerChart.Window.rowInventory {K : Set ProbePair} {levels walls : Finset ℝ}
    {X G : ℝ} {P : ProbeBands K levels walls X G} (W : MarkerChart.Window P)
    {a p : ProbePair} (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4)
    (jobs : List (Request ℕ)) (i : Bool) (q : List Bool) (d : ℕ) :
    let D := W.chart ha hp
    let T := RowPlan.mk D (-W.R) MarkerChart.word jobs
    D.RowInventory (MarkerChart.index (MarkerChart.order a) i) (P.H / 4) (p i).2 (T.base q)
      (endCells d (T.cells q)) (T.rows q ++ D.endRows (T.base q) d (T.cells q)) := by
  let T := RowPlan.mk (W.chart ha hp) (-W.R) MarkerChart.word jobs
  apply T.rowInventory (W.partition ha hp) (MarkerChart.index_mem _ _)
    (div_nonneg P.pos.le (by norm_num))
  obtain ⟨hl, hh⟩ := W.marker ha hp i
  dsimp only [T]
  rw [hl, hh]
  exact (P.interior hp i).1

end StatMech.Tiles
