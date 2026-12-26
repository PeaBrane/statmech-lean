module

public import StatMech.FK.Tiles.FoldIntervals
public import StatMech.FK.Tiles.Menu

/-!
# Shared row cuts of a finite menu

A menu lists histories with the most recent decision first. Each history occurs only once.
Reading its requested index determines one physical seam for both children. The lists of
cuts used in the projections run in chronological order, from the root to the given node.
These are ideal real cuts, before any perturbation or rounding.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

variable {α : Type*} {f g : α → Bool} {p : List Bool} {w : List α} {x : ℝ} {s : ℕ}
  {jobs : List (Request α)}

namespace Menu

/-- Every history extends the subtree root by at most the depth of the subtree. -/
theorem history (h : Menu f g p w x s jobs) {q : List Bool} (hq : q ∈ jobs.map Prod.fst) :
    ∃ d, q.reverse = p.reverse ++ d ∧ d.length ≤ s := by
  induction h with
  | stop p w =>
    simp only [List.map_singleton, List.mem_singleton] at hq
    exact ⟨[], by simp [hq], le_rfl⟩
  | @split p w j x y s t us vs _ _ _ _ ih₁ ih₂ =>
    rw [List.cons_append, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hl | hr
    · exact ⟨[], by simp, Nat.zero_le _⟩
    · obtain ⟨d, hd, hlen⟩ := ih₁ hl
      exact ⟨false :: d, by simp [hd], by simp only [List.length_cons]; omega⟩
    · obtain ⟨d, hd, hlen⟩ := ih₂ hr
      exact ⟨true :: d, by simp [hd], by simp only [List.length_cons]; omega⟩

/-- Distinct entries cannot assign different cuts, or a cut and a stop, to one history. -/
theorem histories_nodup (h : Menu f g p w x s jobs) : (jobs.map Prod.fst).Nodup := by
  induction h with
  | stop => simp
  | @split p w j x y s t us vs _ _ hl hr ih₁ ih₂ =>
    rw [List.cons_append, List.map_cons, List.map_append, List.nodup_cons]
    refine ⟨?_, ih₁.append ih₂ ?_⟩
    · intro hm
      rcases List.mem_append.mp hm with hu | hv
      · obtain ⟨d, hd, _⟩ := hl.history hu
        simpa using congrArg List.length hd
      · obtain ⟨d, hd, _⟩ := hr.history hv
        simpa using congrArg List.length hd
    · intro q hu hv
      obtain ⟨d, hd, _⟩ := hl.history hu
      obtain ⟨e, he, _⟩ := hr.history hv
      simpa using hd.symm.trans he

/-- Propagate an invariant along all requests of a single menu. -/
theorem propagate (h : Menu f g p w x s jobs) (P : List Bool → List α → Prop)
    (h₀ : P p w) (step : ∀ q u j, (q, u, some j) ∈ jobs → P q u →
      P (false :: q) (foldLeft u j) ∧ P (true :: q) (foldRight u j)) :
    ∀ z ∈ jobs, P z.1 z.2.1 := by
  induction h with
  | stop => simpa
  | @split p w j x y s t us vs _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hl, hr⟩ := step p w j (List.mem_cons_self ..) h₀
    intro z hz
    rw [List.cons_append, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hu | hv
    · exact h₀
    · exact ih₁ hl (fun q u k hk ↦ step q u k (by simp [hk])) z hu
    · exact ih₂ hr (fun q u k hk ↦ step q u k (by simp [hk])) z hv

theorem root_mem (h : Menu f g p w x s jobs) : ∃ i, (p, w, i) ∈ jobs := by
  cases h <;> exact ⟨_, List.mem_cons_self ..⟩

/-- Both immediate children occur in the same menu at each internal node. -/
theorem children (h : Menu f g p w x s jobs) {q : List Bool} {u : List α} {k : ℕ}
    (hk : (q, u, some k) ∈ jobs) :
    0 < k ∧ k < u.length ∧ (∃ i, (false :: q, foldLeft u k, i) ∈ jobs) ∧
      ∃ i, (true :: q, foldRight u k, i) ∈ jobs := by
  induction h with
  | stop => simp at hk
  | @split p w j x y s t us vs hj hj' hl hr ih₁ ih₂ =>
    rw [List.cons_append, List.mem_cons, List.mem_append] at hk
    rcases hk with he | hu | hv
    · simp only [Prod.mk.injEq, Option.some.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨i, hi⟩ := hl.root_mem
      obtain ⟨l, hl⟩ := hr.root_mem
      exact ⟨hj, hj', ⟨i, by simp [hi]⟩, l, by simp [hl]⟩
    · obtain ⟨h₁, h₂, ⟨i, hi⟩, l, hl⟩ := ih₁ hu
      exact ⟨h₁, h₂, ⟨i, by simp [hi]⟩, l, by simp [hl]⟩
    · obtain ⟨h₁, h₂, ⟨i, hi⟩, l, hl⟩ := ih₂ hv
      exact ⟨h₁, h₂, ⟨i, by simp [hi]⟩, l, by simp [hl]⟩

end Menu

/-- Positive heights force the labels of the initial partition to be distinct. -/
theorem CellChart.Partition.nodup {C : CellChart α} {a : ℝ} (h : C.Partition a w) : w.Nodup := by
  suffices w.Nodup ∧ ∀ z ∈ w, a ≤ C.low z from this.1
  induction w generalizing a with
  | nil => simp
  | cons z v ih =>
    rw [CellChart.Partition] at h
    obtain ⟨hv, hlo⟩ := ih h.2
    have hlt : a < a + C.height z := lt_add_of_pos_right _ (C.pos z)
    refine ⟨List.nodup_cons.mpr ⟨?_, hv⟩, ?_⟩
    · intro hz
      exact hlt.not_ge ((hlo z hz).trans_eq h.1)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1.ge
      · exact hlt.le.trans (hlo y hy)

/-- The data determining all ideal horizontal cuts. -/
structure RowPlan (α : Type*) where
  chart : CellChart α
  origin : ℝ
  initial : List α
  jobs : List (Request α)

namespace RowPlan

/-- Parent histories in chronological order, paired with the side taken at each parent. -/
def steps : List Bool → List (Bool × List Bool)
  | [] => []
  | b :: q => steps q ++ [(b, q)]

@[simp] theorem steps_length (q : List Bool) : (steps q).length = q.length := by
  induction q <;> simp [steps, *]

theorem steps_prefix (q d : List Bool) : List.IsPrefix (steps q) (steps (d ++ q)) := by
  induction d with
  | nil => exact ⟨[], by simp⟩
  | cons b d ih =>
    obtain ⟨tail, htail⟩ := ih
    exact ⟨tail ++ [(b, d ++ q)], by rw [← List.append_assoc, htail]; rfl⟩

/-- Look up the cut index in the request list, using zero off the interior nodes. -/
def readIndex (q : List Bool) : List (Request α) → ℕ
  | [] => 0
  | z :: zs => if q = z.1 then z.2.2.getD 0 else readIndex q zs

private theorem readIndex_eq {q : List Bool} {u : List α} {k : ℕ}
    (hn : (jobs.map Prod.fst).Nodup) (h : (q, u, some k) ∈ jobs) : readIndex q jobs = k := by
  induction jobs with
  | nil => simp at h
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [readIndex]
    · have hne : q ≠ z.1 := fun he ↦ hn.1 (List.mem_map.mpr ⟨_, h, he⟩)
      rw [readIndex, ite_eq_right hne]
      exact ih hn.2 h

variable (T : RowPlan α)

/-- The unique requested index at each interior history. Unused indices default to zero. -/
def index (q : List Bool) : ℕ := readIndex q T.jobs

/-- Chronological word cuts, with true denoting the suffix. -/
def cuts (q : List Bool) : List (Bool × ℕ) := (steps q).map fun e ↦ (e.1, T.index e.2)

/-- Retain every orientation, including the mirrored copies. -/
def cells (q : List Bool) : List (α × Bool) :=
  (T.cuts q).foldl orientedFold (T.initial.map fun x ↦ (x, true))

/-- Lower endpoint of the folded interval. -/
def base : List Bool → ℝ
  | [] => T.origin
  | b :: q => T.chart.start (base q) (T.cells q) (b, T.index q)

/-- Seam shared by the two branches at this history. -/
def seam (q : List Bool) : ℝ := T.chart.seam (T.base q) (T.cells q) (T.index q)

/-- Chronological physical cuts, with true denoting the lower half for inverse projection. -/
def rows (q : List Bool) : List (Bool × ℝ) := (steps q).map fun e ↦ (!e.1, T.seam e.2)

theorem cuts_cons (b : Bool) (q : List Bool) :
    T.cuts (b :: q) = T.cuts q ++ [(b, T.index q)] := by simp [cuts, steps]

theorem cells_cons (b : Bool) (q : List Bool) :
    T.cells (b :: q) = orientedFold (T.cells q) (b, T.index q) := by
  simp [cells, cuts_cons, List.foldl_append]

theorem base_cons (b : Bool) (q : List Bool) :
    T.base (b :: q) = T.chart.start (T.base q) (T.cells q) (b, T.index q) := rfl

theorem rows_cons (b : Bool) (q : List Bool) :
    T.rows (b :: q) = T.rows q ++ [(!b, T.seam q)] := by simp [rows, steps]

theorem cuts_flags (q : List Bool) : (T.cuts q).map Prod.fst = q.reverse := by
  induction q with
  | nil => rfl
  | cons b q ih => simp [cuts_cons, ih]

theorem rows_flags (q : List Bool) : (T.rows q).map Prod.fst = q.reverse.map Bool.not := by
  induction q with
  | nil => rfl
  | cons b q ih => simp [rows_cons, ih]

theorem cuts_prefix (q d : List Bool) : List.IsPrefix (T.cuts q) (T.cuts (d ++ q)) := by
  obtain ⟨tail, htail⟩ := steps_prefix q d
  exact ⟨tail.map fun e ↦ (e.1, T.index e.2), by rw [cuts, cuts, ← List.map_append, htail]⟩

theorem rows_prefix (q d : List Bool) : List.IsPrefix (T.rows q) (T.rows (d ++ q)) := by
  obtain ⟨tail, htail⟩ := steps_prefix q d
  exact ⟨tail.map fun e ↦ (!e.1, T.seam e.2), by rw [rows, rows, ← List.map_append, htail]⟩

@[simp] theorem rows_length (q : List Bool) : (T.rows q).length = q.length := by simp [rows]

/-- At every depth the same sequence of word cuts gives the underlying label word. -/
theorem labels (q : List Bool) :
    (T.cells q).map Prod.fst = CellChart.branch T.initial (T.cuts q) := by
  induction q with
  | nil => simp [cells, cuts, steps, CellChart.branch, Function.comp_def]
  | cons b q ih =>
    rw [cells_cons, orientedFold_labels, ih, cuts_cons]
    simp only [CellChart.branch, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Each new cut extends the same projection and tracks the exact oriented child. -/
theorem tracks (h : T.chart.Partition T.origin T.initial) (q : List Bool) :
    T.chart.Tracks (axisProjection (T.rows q)) (T.base q) (T.cells q) := by
  induction q with
  | nil => exact h.tracks
  | cons b q ih =>
    rw [rows_cons, base_cons, cells_cons]
    exact ih.fold (b, T.index q)

/-- The same row plan works for every internal request and every leaf. In particular
every step of a realized path uses an interior request in the menu. -/
structure Realizes (T : RowPlan α) (s : ℕ) : Prop where
  root : ∃ i, ([], T.initial, i) ∈ T.jobs
  nodup : (T.jobs.map Prod.fst).Nodup
  depth : ∀ z ∈ T.jobs, (T.rows z.1).length ≤ s
  ancestors : ∀ z ∈ T.jobs, ∀ e ∈ steps z.1, ∃ u j, (e.2, u, some j) ∈ T.jobs
  word : ∀ z ∈ T.jobs, (T.cells z.1).map Prod.fst = z.2.1
  alternates : ∀ z ∈ T.jobs, Alternates (T.cells z.1)
  projection : ∀ z ∈ T.jobs, T.chart.Tracks (axisProjection (T.rows z.1))
    (T.base z.1) (T.cells z.1)
  split : ∀ {q u j}, (q, u, some j) ∈ T.jobs →
    T.index q = j ∧ 0 < j ∧ j < u.length ∧
      ∀ b, ∃ i, (b :: q, (T.cells (b :: q)).map Prod.fst, i) ∈ T.jobs

variable {T}

/-- The two physical cuts appended at a split differ only in the projection flag. -/
theorem Realizes.siblings (h : T.Realizes s) {q : List Bool} {u : List α} {j : ℕ}
    (hj : (q, u, some j) ∈ T.jobs) :
    let r := T.chart.seam (T.base q) (T.cells q) j
    T.rows (false :: q) = T.rows q ++ [(true, r)] ∧
      T.rows (true :: q) = T.rows q ++ [(false, r)] ∧
      T.base (false :: q) = T.base q ∧
      T.base (true :: q) = r - T.chart.span ((T.cells q).drop j) := by
  simp [rows_cons, base_cons, CellChart.start, seam, (h.split hj).1]

/-- Both symbolic and physical paths realize the word at any request. -/
theorem Realizes.branch (h : T.Realizes s) {q : List Bool} {u : List α} {i : Option ℕ}
    (hi : (q, u, i) ∈ T.jobs) : CellChart.branch T.initial (T.cuts q) = u := by
  rw [← labels]
  exact h.word _ hi

theorem realizes (h : T.chart.Partition T.origin T.initial)
    (m : Menu f g [] T.initial x s T.jobs) : T.Realizes s := by
  have idx : ∀ {q u j}, (q, u, some j) ∈ T.jobs → T.index q = j :=
    fun hj ↦ readIndex_eq m.histories_nodup hj
  have words : ∀ z ∈ T.jobs, (T.cells z.1).map Prod.fst = z.2.1 := by
    apply m.propagate (fun q v ↦ (T.cells q).map Prod.fst = v)
    · simp [cells, cuts, steps, Function.comp_def]
    · intro q u j hj hu
      simp [cells_cons, orientedFold_labels, hu, idx hj]
  refine ⟨m.root_mem, m.histories_nodup, ?_, ?_, words, ?_, fun z _ ↦ T.tracks h z.1, ?_⟩
  · intro z hz
    obtain ⟨d, hd, hlen⟩ := m.history (List.mem_map.mpr ⟨z, hz, rfl⟩)
    rw [rows_length, ← List.length_reverse, hd]
    simpa using hlen
  · apply m.propagate (fun q _ ↦ ∀ e ∈ steps q, ∃ u j, (e.2, u, some j) ∈ T.jobs)
    · simp [steps]
    · intro q u j hj hq
      have next (b : Bool) : ∀ e ∈ steps (b :: q), ∃ v k, (e.2, v, some k) ∈ T.jobs := by
        intro e he
        rw [steps, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hq _ he
        · exact ⟨u, j, hj⟩
      exact ⟨next false, next true⟩
  · intro z _
    apply alternates_folds
    simpa [Function.comp_def] using h.nodup
  · intro q u j hj
    obtain ⟨h₁, h₂, hl, hr⟩ := m.children hj
    have hu : (T.cells q).map Prod.fst = u := words _ hj
    refine ⟨idx hj, h₁, h₂, fun b ↦ ?_⟩
    cases b
    · simpa [cells_cons, orientedFold_labels, hu, idx hj] using hl
    · simpa [cells_cons, orientedFold_labels, hu, idx hj] using hr

end RowPlan

/-- One history-indexed choice of word cuts and physical seams realizes the entire menu.
The row and cell lists are determined by the initial partition and the finite request list. -/
theorem CellChart.Partition.menu_paths {C : CellChart α} {a : ℝ}
    (h : C.Partition a w) (m : Menu f g [] w x s jobs) :
    (RowPlan.mk C a w jobs).Realizes s :=
  RowPlan.realizes h m

end StatMech.Tiles.Fold
