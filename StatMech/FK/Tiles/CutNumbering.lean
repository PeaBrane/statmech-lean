module

public import StatMech.FK.Tiles.BranchCuts
public import StatMech.FK.Tiles.CandidateLabels
public import StatMech.FK.Tiles.MenuPaths
public import StatMech.FK.Tiles.SlabSchedule
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Shared cut coordinates for a finite menu

Order the actual requests by depth and then by their original histories. Each internal
node has a single row coordinate shared by both children. A leaf contributes just the
end folds and the column schedule of its selected marker. Neither the real locations
nor any mesh parameter enter the numbering.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.SlabPlan
open Fold

variable {α : Type*} {f g : α → Bool} {w : List α} {ρ c₀ η : ℝ} {C : Bool → SlabCell}
  (p : SlabPlan f g w ρ c₀ η C) {q r : List Bool} {u : List α} {j k : ℕ}

/-- Length of the retained terminal path, using the low schedule for an unmarked word. -/
def terminalLength (u : List α) : ℕ :=
  p.d + (p.schedule ((selectedMarker f g u).getD false)).n

/-- Offset zero denotes a row split. Offset `j + 1` denotes step `j` at a terminal word. -/
def RequestsCut (q : List Bool) : ℕ → Prop
  | 0 => ∃ u j, (q, u, some j) ∈ p.jobs
  | j + 1 => ∃ u, (q, u, none) ∈ p.jobs ∧ j < p.terminalLength u

/-- The depth plus offset gives the order along a branch. The history breaks ties. -/
def cutKey (q : List Bool) (k : ℕ) : ℕ ×ₗ List Bool := toLex (q.length + k, q)

/-- Recover the original history and the local offset from a cut key. -/
def cutAddress (key : ℕ ×ₗ List Bool) : List Bool × ℕ :=
  ((ofLex key).2, (ofLex key).1 - (ofLex key).2.length)

@[simp] theorem cutAddress_key (q : List Bool) (k : ℕ) :
    cutAddress (cutKey q k) = (q, k) := by simp [cutAddress, cutKey]

/-- The finite support of all cut coordinates in the menu. -/
def cutKeys : Finset (ℕ ×ₗ List Bool) :=
  (p.jobs.flatMap fun z ↦ match z.2.2 with
    | some _ => [cutKey z.1 0]
    | none => (List.range (p.terminalLength z.2.1)).map fun j ↦ cutKey z.1 (j + 1)).toFinset

theorem mem_cutKeys {key : ℕ ×ₗ List Bool} :
    key ∈ p.cutKeys ↔ ∃ q k, p.RequestsCut q k ∧ cutKey q k = key := by
  rw [cutKeys, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨⟨q, u, i⟩, hz, h⟩
    cases i with
    | some j => exact ⟨q, 0, ⟨u, j, hz⟩, (List.mem_singleton.mp h).symm⟩
    | none =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact ⟨q, j + 1, ⟨u, hz, List.mem_range.mp hj⟩, rfl⟩
  · rintro ⟨q, _ | j, h, rfl⟩
    · obtain ⟨u, j, hj⟩ := h
      exact ⟨_, hj, List.mem_singleton_self _⟩
    · obtain ⟨u, hu, hj⟩ := h
      exact ⟨_, hu, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

private theorem hasMenu : ∃ x s, Menu f g [] w x s p.jobs := by
  obtain ⟨a, _, h⟩ := p.design 0 0
  exact ⟨a.x, a.s, h ▸ a.menu⟩

theorem cutKeys_pos : 0 < p.cutKeys.card := by
  obtain ⟨x, s, m⟩ := p.hasMenu
  obtain ⟨_ | j, hj⟩ := m.root_mem
  · have h : p.RequestsCut [] 1 := ⟨w, hj, Nat.add_pos_right _ (p.schedule _).n_pos⟩
    exact Finset.card_pos.mpr ⟨_, p.mem_cutKeys.mpr ⟨_, _, h, rfl⟩⟩
  exact Finset.card_pos.mpr ⟨_, p.mem_cutKeys.mpr ⟨[], 0, ⟨w, j, hj⟩, rfl⟩⟩

/-- A single coordinate for each requested address. Unrequested inputs default to zero. -/
def cutId (q : List Bool) (k : ℕ) : Fin p.cutKeys.card :=
  if h : cutKey q k ∈ p.cutKeys then (p.cutKeys.orderIsoOfFin rfl).symm ⟨_, h⟩
  else ⟨0, p.cutKeys_pos⟩

/-- Inverse selector on all coordinates, including paths of unequal length. -/
def originOfCut (i : Fin p.cutKeys.card) : List Bool × ℕ :=
  cutAddress (p.cutKeys.orderIsoOfFin rfl i).val

variable {p}

private theorem key_cutId (h : p.RequestsCut q k) :
    (p.cutKeys.orderIsoOfFin rfl (p.cutId q k)).val = cutKey q k := by
  rw [cutId, dite_eq_left (p.mem_cutKeys.mpr ⟨q, k, h, rfl⟩), OrderIso.apply_symm_apply]

theorem originOfCut_cutId (h : p.RequestsCut q k) :
    p.originOfCut (p.cutId q k) = (q, k) := by rw [originOfCut, key_cutId h, cutAddress_key]

/-- Every coordinate comes from a request. There are no unused variables. -/
theorem originOfCut_spec (i : Fin p.cutKeys.card) :
    p.RequestsCut (p.originOfCut i).1 (p.originOfCut i).2 ∧
      p.cutId (p.originOfCut i).1 (p.originOfCut i).2 = i := by
  obtain ⟨q, k, h, he⟩ := p.mem_cutKeys.mp (p.cutKeys.orderIsoOfFin rfl i).property
  have e : p.originOfCut i = (q, k) := by rw [originOfCut, ← he, cutAddress_key]
  rw [e]
  exact ⟨h, (p.cutKeys.orderIsoOfFin rfl).injective (Subtype.ext ((key_cutId h).trans he))⟩

/-- Two requests share a coordinate exactly when both history and offset agree. -/
theorem cutId_eq_iff (hq : p.RequestsCut q j) (hr : p.RequestsCut r k) :
    p.cutId q j = p.cutId r k ↔ q = r ∧ j = k := by
  constructor
  · intro e
    simpa only [originOfCut_cutId hq, originOfCut_cutId hr, Prod.mk.injEq] using
      congrArg p.originOfCut e
  rintro ⟨rfl, rfl⟩
  rfl

theorem cutId_lt (hq : p.RequestsCut q j) (hr : p.RequestsCut r k)
    (hlt : q.length + j < r.length + k) : p.cutId q j < p.cutId r k := by
  apply (p.cutKeys.orderIsoOfFin rfl).lt_iff_lt.mp
  change (p.cutKeys.orderIsoOfFin rfl (p.cutId q j)).val <
    (p.cutKeys.orderIsoOfFin rfl (p.cutId r k)).val
  rw [key_cutId hq, key_cutId hr]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl hlt)

variable (p)

/-- The parent is the address of a row cut. The flag records retention of the lower side. -/
def rowIds (q : List Bool) : List (Bool × Fin p.cutKeys.card) :=
  (RowPlan.steps q).map fun e ↦ (!e.1, p.cutId e.2 0)

theorem rowIds_cons (b : Bool) (q : List Bool) :
    p.rowIds (b :: q) = p.rowIds q ++ [(!b, p.cutId q 0)] := by
  simp [rowIds, RowPlan.steps]

/-- The row path followed by the retained end and abscissa folds at that leaf. -/
def cutPath (q : List Bool) (u : List α) : List (Bool × Fin p.cutKeys.card) :=
  p.rowIds q ++ (List.range (p.terminalLength u)).map fun j ↦ (true, p.cutId q (j + 1))

@[simp] theorem cutPath_length (q : List Bool) (u : List α) :
    (p.cutPath q u).length = q.length + p.terminalLength u := by simp [cutPath, rowIds]

/-- A common prefix in chronological order gives literally the same initial coordinates. -/
theorem rowIds_prefix (q d : List Bool) (u : List α) :
    List.IsPrefix (p.rowIds q) (p.cutPath (d ++ q) u) := by
  obtain ⟨tail, ht⟩ := RowPlan.steps_prefix q d
  unfold cutPath rowIds
  rw [← ht, List.map_append, List.append_assoc]
  exact ⟨_, rfl⟩

variable {p}

/-- All row addresses are requested strictly before the depth of the current node. -/
theorem rowIds_spec {i : Option ℕ} (h : (q, u, i) ∈ p.jobs) :
    (p.rowIds q).Pairwise (fun a b ↦ a.2 < b.2) ∧
      ∀ e ∈ RowPlan.steps q, p.RequestsCut e.2 0 ∧ e.2.length < q.length := by
  obtain ⟨x, s, m⟩ := p.hasMenu
  let P := fun q (_ : List α) ↦ (p.rowIds q).Pairwise (fun a b ↦ a.2 < b.2) ∧
    ∀ e ∈ RowPlan.steps q, p.RequestsCut e.2 0 ∧ e.2.length < q.length
  refine m.propagate P (by simp [P, rowIds, RowPlan.steps]) ?_ _ h
  intro r v k hk hr
  have req : p.RequestsCut r 0 := ⟨v, k, hk⟩
  have next (b : Bool) (v' : List α) : P (b :: r) v' := by
    refine ⟨?_, ?_⟩
    · rw [rowIds_cons, List.pairwise_append]
      refine ⟨hr.1, by simp, ?_⟩
      intro a ha c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain rfl := List.mem_singleton.mp hc
      exact cutId_lt (hr.2 e he).1 req (hr.2 e he).2
    intro e he
    rw [RowPlan.steps, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ⟨(hr.2 e he).1, Nat.lt_succ_of_lt (hr.2 e he).2⟩
    exact ⟨req, Nat.lt_succ_self _⟩
  exact ⟨next false (foldLeft v k), next true (foldRight v k)⟩

/-- The global numbering strictly increases on every terminal path. -/
theorem cutPath_pairwise (h : (q, u, none) ∈ p.jobs) :
    (p.cutPath q u).Pairwise (fun a b ↦ a.2 < b.2) := by
  obtain ⟨rows, valid⟩ := rowIds_spec h
  have req (i) (hi : i ∈ List.range (p.terminalLength u)) : p.RequestsCut q (i + 1) :=
    ⟨u, h, List.mem_range.mp hi⟩
  rw [cutPath, List.pairwise_append]
  refine ⟨rows, ?_, ?_⟩
  · rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj hij
    exact cutId_lt (req i hi) (req j hj) (Nat.add_lt_add_left (Nat.succ_lt_succ hij) _)
  intro a ha b hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact cutId_lt (valid e he).1 (req i hi) ((valid e he).2.trans_le (Nat.le_add_right ..))

theorem cutPath_strictMono (h : (q, u, none) ∈ p.jobs) :
    StrictMono fun i ↦ ((p.cutPath q u).get i).2 :=
  fun _ _ hij ↦ (cutPath_pairwise h).rel_get_of_lt hij

variable (p)

/-- One shared vector of row and terminal choices, with local terminal indices starting at zero. -/
def cutValues {β : Type*} (row : List Bool → β) (tail : List Bool → ℕ → β)
    (i : Fin p.cutKeys.card) : β :=
  match p.originOfCut i with
  | (r, 0) => row r
  | (r, j + 1) => tail r j

variable {p} {β : Type*}

theorem cutValues_row (row : List Bool → β) (tail : List Bool → ℕ → β)
    (h : (q, u, some k) ∈ p.jobs) : p.cutValues row tail (p.cutId q 0) = row q := by
  rw [cutValues, originOfCut_cutId (show p.RequestsCut q 0 from ⟨u, k, h⟩)]

theorem cutValues_terminal (row : List Bool → β) (tail : List Bool → ℕ → β)
    (h : (q, u, none) ∈ p.jobs) (hj : j < p.terminalLength u) :
    p.cutValues row tail (p.cutId q (j + 1)) = tail q j := by
  rw [cutValues, originOfCut_cutId (show p.RequestsCut q (j + 1) from ⟨u, h, hj⟩)]

/-- With the nominal row seams, reading the shared vector recovers the original row list. -/
theorem rowIds_read (T : RowPlan α) (tail : List Bool → ℕ → ℝ) {i : Option ℕ}
    (h : (q, u, i) ∈ p.jobs) :
    (p.rowIds q).map (fun e ↦ (e.1, p.cutValues T.seam tail e.2)) = T.rows q := by
  rw [rowIds, List.map_map, RowPlan.rows]
  apply List.map_congr_left
  intro e he
  obtain ⟨v, k, hk⟩ := ((rowIds_spec h).2 e he).1
  exact congrArg (fun x ↦ (!e.1, x)) (cutValues_row _ _ hk)

variable (p)

/-- A terminal history and its actual word, including words with no selected marker. -/
abbrev CutLeaf := {z : List Bool × List α // (z.1, z.2, none) ∈ p.jobs}

instance : Finite p.CutLeaf := by
  let s := {z : List Bool × List α | (z.1, z.2, none) ∈ p.jobs}
  have hs : s ⊆ {z | z ∈ p.jobs.map (fun a ↦ (a.1, a.2.1))} :=
    fun z hz ↦ List.mem_map.mpr ⟨_, hz, rfl⟩
  exact ((List.finite_toSet _).subset hs).to_subtype

/-- Look up the retained side of an active cut. Nodes off the path are inactive. -/
def sideOfCut (l : p.CutLeaf) (i : Fin p.cutKeys.card) : Option Bool :=
  ((p.cutPath l.val.1 l.val.2).find? fun e ↦ e.2 == i).map Prod.fst

/-- One original marker with reflection bits indexed only by the cuts on this path. -/
abbrev CutCopy (l : p.CutLeaf) :=
  Bool × ({i : Fin p.cutKeys.card // (p.sideOfCut l i).isSome} → Bool)

/-- Shared cuts for all leaves. Exactly the steps after the end folds test abscissas. -/
def branchCuts : BranchCuts p.cutKeys.card p.CutCopy where
  vertical i := decide (p.d < (p.originOfCut i).2)
  side := p.sideOfCut
  reflected l a i := if h : (p.sideOfCut l i).isSome then a.2 ⟨i, h⟩ else false

variable {p}

theorem branchCuts_vertical (h : p.RequestsCut q j) :
    p.branchCuts.vertical (p.cutId q j) = decide (p.d < j) := by
  simp only [branchCuts, originOfCut_cutId h]

private theorem side_lookup {n : ℕ} {xs : List (Bool × Fin n)}
    (hx : xs.Pairwise (fun a b ↦ a.2 < b.2)) (i : Fin n) (b : Bool) :
    (xs.find? fun e ↦ e.2 == i).map Prod.fst = some b ↔ (b, i) ∈ xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at hx
    by_cases he : a.2 = i
    · have hn : (b, i) ∉ xs := fun hm ↦ (hx.1 _ hm).ne he
      simp [he, hn, Prod.ext_iff, eq_comm]
    simp [he, ih hx.2, Prod.ext_iff, Ne.symm he]

/-- The active coordinates and all side flags agree exactly with the chronological path. -/
theorem branchCuts_side (l : p.CutLeaf) (i : Fin p.cutKeys.card) (b : Bool) :
    p.branchCuts.side l i = some b ↔ (b, i) ∈ p.cutPath l.val.1 l.val.2 :=
  side_lookup (cutPath_pairwise l.property) i b

/-- Projecting a cut uses precisely the earlier parallel cuts on that branch, in order. -/
theorem branchCuts_ancestors (l : p.CutLeaf) (i : Fin p.cutKeys.card) :
    p.branchCuts.ancestors l i = (p.cutPath l.val.1 l.val.2).filter fun e ↦
      decide (e.2 < i ∧ p.branchCuts.vertical e.2 = p.branchCuts.vertical i) := by
  let R := fun a b : Bool × Fin p.cutKeys.card ↦ a.2 < b.2
  have : Std.Antisymm R := ⟨fun _ _ h h' ↦ (lt_asymm h h').elim⟩
  have : Std.Irrefl R := ⟨fun _ ↦ lt_irrefl _⟩
  refine List.Pairwise.eq_of_mem_iff (r := R) ?_ ((cutPath_pairwise l.property).filter _) ?_
  · unfold BranchCuts.ancestors
    apply (List.pairwise_lt_finRange _).filterMap
    intro a b hab c hc e he
    split at hc <;> try contradiction
    split at he <;> try contradiction
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
    exact hab
  rintro ⟨b, j⟩
  simp only [BranchCuts.ancestors, List.mem_filterMap, List.mem_finRange, true_and,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    split at hk
    next h =>
      obtain ⟨b', hb, he⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨(branchCuts_side l _ _).mp hb, h⟩
    contradiction
  rintro ⟨hm, hj⟩
  exact ⟨j, by rw [ite_eq_left hj, (branchCuts_side l _ _).mpr hm]; rfl⟩

/-- Extending by inactive steps neither identifies two distinct local histories nor
creates spurious choices on another branch. -/
theorem branchCuts_history_eq_iff (l : p.CutLeaf) (a b : p.CutCopy l) :
    p.branchCuts.history l a = p.branchCuts.history l b ↔ a.2 = b.2 := by
  constructor
  · intro h
    funext i
    simpa [BranchCuts.history, branchCuts, i.property] using congrFun h i.val
  intro h
  funext i
  simp only [BranchCuts.history, branchCuts, h]

/-- Identical histories among distinct copies only require separation of original markers. -/
theorem branchCuts_apart (z : Bool → ℝ × ℝ)
    (hz : ∀ i j, i ≠ j → AxisHistory.Apart (z i) (z j)) (l : p.CutLeaf)
    (a b : p.CutCopy l) (hab : a ≠ b)
    (he : p.branchCuts.history l a = p.branchCuts.history l b) :
    AxisHistory.Apart (z a.1) (z b.1) :=
  hz _ _ fun h ↦ hab (Prod.ext h ((branchCuts_history_eq_iff l a b).mp he))

end StatMech.Tiles.SlabPlan
