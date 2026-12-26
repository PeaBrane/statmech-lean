module

public import StatMech.FK.Tiles.DeepRuns
public import StatMech.FK.Tiles.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical intervals of a folded word

A labelled cell has a fixed original interval. Each copy occupies an interval of the same
height, projected back with either orientation. The inverse projection through horizontal
cuts agrees on closed cells, including seams. Word cuts retain the suffix for a true flag,
whereas the projection retains the lower coordinates for a true flag.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

/-- Original lower endpoint and positive height of each labelled interval. -/
structure CellChart (α : Type*) where
  low : α → ℝ
  height : α → ℝ
  pos : ∀ x, 0 < height x

namespace CellChart

variable {α : Type*} (C : CellChart α)

/-- Total physical height, counting each copy with its multiplicity. -/
def span (w : List (α × Bool)) : ℝ := (w.map fun x ↦ C.height x.1).sum

@[simp] theorem span_nil : C.span [] = 0 := rfl

@[simp] theorem span_cons (x : α × Bool) (w : List (α × Bool)) :
    C.span (x :: w) = C.height x.1 + C.span w := by simp [span]

theorem span_nonneg (w : List (α × Bool)) : 0 ≤ C.span w := by
  induction w with
  | nil => exact le_rfl
  | cons x w ih => rw [span_cons]; exact add_nonneg (C.pos _).le ih

@[simp] theorem span_reflect (w : List (α × Bool)) : C.span (reflectWord w) = C.span w := by
  simp [span, reflectWord, Function.comp_def]

/-- The original intervals tile a word in increasing order, starting at coordinate `a`. -/
def Partition : ℝ → List α → Prop
  | _, [] => True
  | a, x :: w => C.low x = a ∧ Partition (a + C.height x) w

/-- Projection of the offset `u` in an oriented copy. A true orientation is increasing. -/
def value (x : α × Bool) (u : ℝ) : ℝ :=
  if x.2 then C.low x.1 + u else C.low x.1 + C.height x.1 - u

/-- On each closed physical interval in the word starting at `a`, the projection `P`
agrees with the oriented isometry onto the original cell. -/
def Tracks (P : ℝ → ℝ) : ℝ → List (α × Bool) → Prop
  | _, [] => True
  | a, x :: w =>
    (∀ u ∈ Set.Icc 0 (C.height x.1), P (a + u) = C.value x u) ∧
      Tracks P (a + C.height x.1) w

variable {C} {a q : ℝ} {P Q : ℝ → ℝ} {w v : List (α × Bool)}

/-- Before any folds, the identity tracks the given partition. -/
theorem Partition.tracks {u : List α} (h : C.Partition a u) :
    C.Tracks (axisProjection []) a (u.map fun x ↦ (x, true)) := by
  induction u generalizing a with
  | nil => trivial
  | cons x u ih =>
    rw [Partition] at h
    rw [List.map_cons, Tracks]
    exact ⟨fun t _ ↦ by simp [axisProjection, value, h.1], ih h.2⟩

theorem tracks_append :
    C.Tracks P a (w ++ v) ↔ C.Tracks P a w ∧ C.Tracks P (a + C.span w) v := by
  induction w generalizing a with
  | nil => simp [Tracks]
  | cons x w ih =>
    rw [List.cons_append, Tracks, Tracks, ih, span_cons, add_assoc]
    exact and_assoc.symm

theorem Tracks.congr (h : C.Tracks P a w)
    (he : ∀ t ∈ Set.Icc a (a + C.span w), Q t = P t) : C.Tracks Q a w := by
  induction w generalizing a with
  | nil => trivial
  | cons x w ih =>
    rw [Tracks] at h ⊢
    rw [span_cons] at he
    constructor
    · intro u hu
      rw [he (a + u) ⟨by linarith [hu.1], by linarith [hu.2, C.span_nonneg w]⟩]
      exact h.1 u hu
    · exact ih h.2 fun t ht ↦ he t ⟨by linarith [ht.1, C.pos x.1], by linarith [ht.2]⟩

/-- Mirror the whole word in a line at height `q`, reversing order and orientation. -/
theorem Tracks.mirror (h : C.Tracks P a w) (q : ℝ) :
    C.Tracks (fun t ↦ P (2 * q - t)) (2 * q - (a + C.span w)) (reflectWord w) := by
  induction w generalizing a with
  | nil => trivial
  | cons x w ih =>
    rw [Tracks] at h
    rw [reflectWord, List.reverse_cons, List.map_append, tracks_append]
    change C.Tracks _ _ (reflectWord w) ∧ C.Tracks _ (_ + C.span (reflectWord w)) [(_, _)]
    rw [span_cons, ← add_assoc a, span_reflect]
    refine ⟨ih h.2, ?_⟩
    rw [Tracks]
    refine ⟨fun u hu ↦ ?_, trivial⟩
    have ht := h.1 (C.height x.1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
    rw [show 2 * q - (2 * q - (a + C.height x.1 + C.span w) + C.span w + u) =
      a + (C.height x.1 - u) by ring, ht]
    cases hx : x.2 <;> simp [value, hx] <;> ring

/-- Physical seam at a word boundary. Cuts at either end include an empty child. -/
def seam (C : CellChart α) (a : ℝ) (w : List (α × Bool)) (j : ℕ) : ℝ :=
  a + C.span (w.take j)

/-- Lower endpoint of the child that retains the specified side of the seam. -/
def start (C : CellChart α) (a : ℝ) (w : List (α × Bool)) (cut : Bool × ℕ) : ℝ :=
  if cut.1 then C.seam a w cut.2 - C.span (w.drop cut.2) else a

/-- Append the physical cut to the existing list in chronological order. -/
theorem Tracks.fold {rows : List (Bool × ℝ)} (h : C.Tracks (axisProjection rows) a w)
    (cut : Bool × ℕ) :
    C.Tracks (axisProjection (rows ++ [(!cut.1, C.seam a w cut.2)]))
      (C.start a w cut) (orientedFold w cut) := by
  obtain ⟨side, j⟩ := cut
  have hw := (tracks_append (w := w.take j) (v := w.drop j)).mp
    (show C.Tracks (axisProjection rows) a (w.take j ++ w.drop j) by simpa)
  let q := C.seam a w j
  let s := C.span (w.drop j)
  have hr : C.Tracks (axisProjection rows) q (w.drop j) := hw.2
  cases side
  · simp only [orientedFold, start, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [tracks_append]
    constructor
    · apply hw.1.congr
      intro t ht
      have ht' : t ≤ q := ht.2
      simp only [axisProjection, List.foldr_append, List.foldr_cons, List.foldr_nil, ↓reduceIte]
      rw [min_eq_left (by change t ≤ 2 * q - t; linarith)]
    · have hm := hw.1.mirror q
      rw [show 2 * q - (a + C.span (w.take j)) = q by unfold q seam; ring] at hm
      apply hm.congr
      intro t ht
      have ht' : q ≤ t := ht.1
      simp only [axisProjection, List.foldr_append, List.foldr_cons, List.foldr_nil, ↓reduceIte]
      rw [min_eq_right (by change 2 * q - t ≤ t; linarith)]
  · simp only [orientedFold, start, Bool.not_true, ↓reduceIte]
    rw [tracks_append, span_reflect, sub_add_cancel]
    constructor
    · have hm := hr.mirror q
      rw [show 2 * q - (q + C.span (w.drop j)) = q - s by unfold s; ring] at hm
      apply hm.congr
      intro t ht
      rw [span_reflect] at ht
      have ht' : t ≤ q := ht.2.trans_eq (sub_add_cancel q s)
      simp only [axisProjection, List.foldr_append, List.foldr_cons, List.foldr_nil,
        Bool.false_eq_true, ↓reduceIte]
      rw [max_eq_right (by change t ≤ 2 * q - t; linarith)]
    · apply hr.congr
      intro t ht
      have ht' : q ≤ t := ht.1
      simp only [axisProjection, List.foldr_append, List.foldr_cons, List.foldr_nil,
        Bool.false_eq_true, ↓reduceIte]
      rw [max_eq_left (by change 2 * q - t ≤ t; linarith)]

/-- Both word children are realized using precisely the same geometric seam. -/
theorem Tracks.split {rows : List (Bool × ℝ)} (h : C.Tracks (axisProjection rows) a w)
    (j : ℕ) :
    let q := C.seam a w j
    ∃ u v : List (α × Bool),
      C.Tracks (axisProjection (rows ++ [(true, q)])) a u ∧
      C.Tracks (axisProjection (rows ++ [(false, q)])) (q - C.span (w.drop j)) v ∧
      u.map Prod.fst = foldLeft (w.map Prod.fst) j ∧
      v.map Prod.fst = foldRight (w.map Prod.fst) j :=
  ⟨_, _, h.fold (false, j), h.fold (true, j), orientedFold_labels w (false, j),
    orientedFold_labels w (true, j)⟩

/-- A finite branch can be realized with one real cut per word cut. -/
theorem Tracks.folds {rows : List (Bool × ℝ)} (h : C.Tracks (axisProjection rows) a w)
    (cuts : List (Bool × ℕ)) :
    ∃ (extra : List (Bool × ℝ)) (b : ℝ), extra.length = cuts.length ∧
      C.Tracks (axisProjection (rows ++ extra)) b (cuts.foldl orientedFold w) := by
  induction cuts generalizing a w rows with
  | nil => exact ⟨[], a, rfl, by simpa⟩
  | cons cut cuts ih =>
    obtain ⟨extra, b, hlen, htrack⟩ := ih (h.fold cut)
    refine ⟨(!cut.1, C.seam a w cut.2) :: extra, b, by simp [hlen], ?_⟩
    simpa using htrack

/-- Retaining the whole prefix at each end fold realizes the very word used for counting
deep centers. The lower endpoint stays fixed. -/
theorem Tracks.outer {rows : List (Bool × ℝ)} (h : C.Tracks (axisProjection rows) a w)
    (d : ℕ) :
    ∃ (extra : List (Bool × ℝ)) (u : List (α × Bool)), extra.length = d ∧
      C.Tracks (axisProjection (rows ++ extra)) a u ∧
      u.map Prod.fst = outerFolds d (w.map Prod.fst) := by
  induction d generalizing w rows with
  | zero => exact ⟨[], w, rfl, by simpa, rfl⟩
  | succ d ih =>
    obtain ⟨u, _, hu, _, hl, _⟩ := h.split w.length
    obtain ⟨extra, v, hlen, hv, hv'⟩ := ih hu
    refine ⟨(true, C.seam a w w.length) :: extra, v, by simp [hlen], by simpa using hv, ?_⟩
    rw [hl, foldLeft, List.take_of_length_le (by simp)] at hv'
    exact hv'

private theorem wave_cell {l H c : ℝ} (hH : 0 < H) (o : Bool)
    (h : markerWave l H c a = if o then l else l + H)
    {u : ℝ} (hu : u ∈ Set.Icc 0 H) :
    markerWave l H c (a + u) = if o then l + u else l + H - u := by
  have hl := markerWave_lipschitz l H c (a + u) a
  have hr := markerWave_lipschitz l H c (a + u) (a + H)
  rw [add_sub_cancel_left, abs_of_nonneg hu.1, abs_le] at hl
  rw [add_sub_add_left_eq_sub, abs_of_nonpos (sub_nonpos.mpr hu.2), abs_le] at hr
  have hh := markerWave_half hH l c a
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

/-- Matching the projection at the lower endpoint suffices on a whole run. At a seam
the two closed-cell equations force the same endpoint value. -/
private theorem run_wave {x : α} {c : ℝ} (h : C.Tracks P a w)
    (hp : ∀ z ∈ w, z.1 = x) (hc : markerWave (C.low x) (C.height x) c a = P a) :
    ∀ t ∈ Set.Icc a (a + C.span w), P t = markerWave (C.low x) (C.height x) c t := by
  induction w generalizing a with
  | nil =>
    intro t ht
    have he : t = a := le_antisymm (by simpa using ht.2) ht.1
    exact he ▸ hc.symm
  | cons z w ih =>
    obtain ⟨z, o⟩ := z
    have hz : z = x := hp (z, o) (by simp)
    subst z
    rw [Tracks] at h
    have h₀ := h.1 0 ⟨le_rfl, (C.pos x).le⟩
    have hs : markerWave (C.low x) (C.height x) c a =
        if o then C.low x else C.low x + C.height x := by simpa [hc, value] using h₀
    have head (u : ℝ) (hu : u ∈ Set.Icc 0 (C.height x)) :
        P (a + u) = markerWave (C.low x) (C.height x) c (a + u) :=
      (h.1 u hu).trans (wave_cell (C.pos x) o hs hu).symm
    intro t ht
    rcases le_total t (a + C.height x) with ht' | ht'
    · simpa using head (t - a) ⟨sub_nonneg.mpr ht.1, by linarith⟩
    apply ih h.2 (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))
      (head _ ⟨(C.pos x).le, le_rfl⟩).symm t
    exact ⟨ht', by simpa [add_assoc] using ht.2⟩

private theorem exists_phase {x : α} (h : C.Tracks P a w) (hne : w ≠ [])
    (hp : ∀ z ∈ w, z.1 = x) :
    ∃ c, ∀ t ∈ Set.Icc a (a + C.span w), P t = markerWave (C.low x) (C.height x) c t := by
  cases w with
  | nil => contradiction
  | cons z w =>
    obtain ⟨z, o⟩ := z
    have hz : z = x := hp (z, o) (by simp)
    subst z
    have h' := h
    rw [Tracks] at h'
    have h₀ := h'.1 0 ⟨le_rfl, (C.pos x).le⟩
    have hpos := C.pos x
    cases o
    · refine ⟨a - C.height x, run_wave h hp ?_⟩
      have e := markerWave_cell hpos (C.low x) (a - C.height x)
        (show |C.height x| ≤ C.height x by rw [abs_of_pos hpos])
      rw [sub_add_cancel, abs_of_pos hpos] at e
      simpa [value, e] using h₀.symm
    · refine ⟨a, run_wave h hp ?_⟩
      have e := markerWave_cell hpos (C.low x) a (show |(0 : ℝ)| ≤ C.height x by
        rw [abs_zero]; exact hpos.le)
      rw [add_zero, abs_zero, add_zero] at e
      simpa [value, e] using h₀.symm

private theorem span_pure {x : α} (hp : ∀ z ∈ w, z.1 = x) :
    C.span w = w.length * C.height x := by
  induction w with
  | nil => simp
  | cons z w ih =>
    rw [span_cons, hp z (by simp), ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem Tracks.cut (h : C.Tracks P a w) (j : ℕ) :
    C.Tracks P a (w.take j) ∧ C.Tracks P (C.seam a w j) (w.drop j) :=
  tracks_append.mp (by simpa)

/-- The copy of an interior marker lies strictly inside its indexed physical cell. -/
theorem Tracks.marker {x : α} {y : ℝ} {i : ℕ} (h : C.Tracks P a w)
    (hi : (w.map Prod.fst)[i]? = some x) (hy : y ∈ Set.Ioo (C.low x) (C.low x + C.height x)) :
    ∃ b ∈ Set.Ioo (C.seam a w i) (C.seam a w i + C.height x), P b = y := by
  have hm := (h.cut i).2
  rw [List.getElem?_map, ← Nat.add_zero i, ← List.getElem?_drop] at hi
  cases he : w.drop i with
  | nil => simp [he] at hi
  | cons z u =>
    obtain ⟨z, o⟩ := z
    have hz : z = x := by simpa [he] using hi
    subst z
    rw [he, Tracks] at hm
    obtain ⟨hl, hr⟩ := hy
    cases o
    · let t := C.low x + C.height x - y
      have ht : t ∈ Set.Ioo 0 (C.height x) := by unfold t; constructor <;> linarith
      refine ⟨_, ⟨lt_add_of_pos_right _ ht.1, add_lt_add_right ht.2 _⟩,
        (hm.1 t ⟨ht.1.le, ht.2.le⟩).trans ?_⟩
      simp [value, t]
    · let t := y - C.low x
      have ht : t ∈ Set.Ioo 0 (C.height x) := by unfold t; constructor <;> linarith
      refine ⟨_, ⟨lt_add_of_pos_right _ ht.1, add_lt_add_right ht.2 _⟩,
        (hm.1 t ⟨ht.1.le, ht.2.le⟩).trans ?_⟩
      simp [value, t]

/-- A deep center for a single marker label gives the projection identity needed in
`ClearSlabs.avoids`. The center belongs to the specified indexed copy. The identity holds
even on the closed radius-`k * height` interval, including the case `k = 0`. -/
theorem Tracks.deep_wave {x : α} {y : ℝ} {i k : ℕ} {f : α → Bool}
    (h : C.Tracks P a w) (hf : ∀ z ∈ w.map Prod.fst, f z = true → z = x)
    (hy : y ∈ Set.Ioo (C.low x) (C.low x + C.height x)) (hd : Deep f k (w.map Prod.fst) i) :
    ∃ b c, b ∈ Set.Ioo (C.seam a w i) (C.seam a w i + C.height x) ∧
      P b = y ∧ markerWave (C.low x) (C.height x) c b = y ∧
      ∀ t, |t - b| ≤ k * C.height x → P t = markerWave (C.low x) (C.height x) c t := by
  obtain ⟨hl, hr, hd⟩ := hd
  rw [List.length_map] at hr
  have label (j : ℕ) (hj : i ≤ j + k) (hj' : j ≤ i + k) :
      (w.map Prod.fst)[j]? = some x := by
    have he := hd j hj hj'
    rw [List.getElem?_map] at he
    have jt : j < (w.map Prod.fst).length := by rw [List.length_map]; omega
    rw [List.getElem?_eq_getElem jt] at he ⊢
    exact congrArg some (hf _ (List.getElem_mem jt) (Option.some.inj he))
  obtain ⟨b, hb, hby⟩ := h.marker (label i (by omega) (by omega)) hy
  let u := w.drop (i - k)
  let v := u.take (k + k + 1)
  have hv : v.length = k + k + 1 := by simp only [v, u, List.length_take, List.length_drop]; omega
  have pure : ∀ z ∈ v, z.1 = x := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    have hlt : j < k + k + 1 := hj.trans_eq hv
    have he := label (i - k + j) (by omega) (by omega)
    rw [List.getElem?_map, ← List.getElem?_drop, ← List.getElem?_take_of_lt hlt,
      List.getElem?_eq_getElem hj] at he
    exact Option.some.inj he
  have ht : C.Tracks P (C.seam a w (i - k)) v := ((h.cut (i - k)).2.cut _).1
  obtain ⟨c, hc⟩ := exists_phase ht (by intro e; simp [e] at hv) pure
  have step : C.seam a w i = C.seam a w (i - k) + k * C.height x := by
    have hp : ∀ z ∈ u.take k, z.1 = x := by
      intro z hz
      apply pure
      have he : u.take k = v.take k := by
        unfold v
        rw [List.take_take, min_eq_left (show k ≤ k + k + 1 by omega)]
      rw [he] at hz
      exact List.mem_of_mem_take hz
    have hk : (u.take k).length = k := by simp only [List.length_take, u, List.length_drop]; omega
    have hs := span_pure (C := C) hp
    rw [hk] at hs
    have e : w.take i = w.take (i - k) ++ u.take k := by
      unfold u
      rw [← List.take_add, Nat.sub_add_cancel hl]
    unfold seam
    rw [e, ← hs, add_assoc]
    simp [span]
  have hs := span_pure (C := C) pure
  rw [hv, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hs
  have agree (t : ℝ) (ht' : |t - b| ≤ k * C.height x) :
      P t = markerWave (C.low x) (C.height x) c t := by
    apply hc
    rw [hs]
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht'
    constructor <;> linarith [hb.1, hb.2]
  refine ⟨b, c, hb, hby, ?_, agree⟩
  rw [← agree b (by rw [sub_self, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (C.pos x).le)]
  exact hby

/-- Original word after a sequence of left or right cuts, without orientation data. -/
def branch (u : List α) (cuts : List (Bool × ℕ)) : List α :=
  cuts.foldl (fun v cut ↦ if cut.1 then foldRight v cut.2 else foldLeft v cut.2) u

private theorem branch_labels (cuts : List (Bool × ℕ)) :
    (cuts.foldl orientedFold w).map Prod.fst = branch (w.map Prod.fst) cuts := by
  induction cuts generalizing w with
  | nil => rfl
  | cons cut cuts ih =>
    rw [List.foldl_cons, ih, orientedFold_labels]
    rfl

private theorem branch_subset (u : List α) (cuts : List (Bool × ℕ)) (d : ℕ) :
    outerFolds d (branch u cuts) ⊆ u := by
  have ho (v : List α) : outerFolds d v ⊆ v := by
    induction d generalizing v with
    | zero => exact List.Subset.refl _
    | succ d ih =>
      refine List.Subset.trans (ih (v ++ v.reverse)) ?_
      intro x hx
      simpa using hx
  refine List.Subset.trans (ho _) ?_
  induction cuts generalizing u with
  | nil => exact List.Subset.refl _
  | cons cut cuts ih =>
    unfold branch
    rw [List.foldl_cons]
    refine List.Subset.trans (ih _) ?_
    intro x hx
    split at hx
    · exact List.mem_of_mem_drop (by simpa [foldRight] using hx)
    · exact List.mem_of_mem_take (by simpa [foldLeft] using hx)

private theorem single_marker {u : List α} {f : α → Bool} {x : α}
    (hm : marked f u = 1) (hx : x ∈ u) (hfx : f x = true) :
    ∀ z ∈ u, f z = true → z = x := by
  have hc : (u.map f).count true = 1 := by unfold marked at hm; exact_mod_cast hm
  clear hm
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    by_cases ha : f a = true
    · have hnone : true ∉ u.map f := List.count_eq_zero.mp (by simpa [ha] using hc)
      have he : x = a := (List.mem_cons.mp hx).resolve_right
        (fun h ↦ hnone (List.mem_map.mpr ⟨x, h, hfx⟩))
      intro z hz hfz
      exact ((List.mem_cons.mp hz).resolve_right
        (fun h ↦ hnone (List.mem_map.mpr ⟨z, h, hfz⟩))).trans he.symm
    have hx' := (List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction)
    intro z hz hfz
    exact ih hx' (by simpa [ha] using hc) z
      ((List.mem_cons.mp hz).resolve_left (by rintro rfl; contradiction)) hfz

/-- One schedule per branch works simultaneously for every deep center of either unique
original marker. The projection one cell above the marker is the chosen gap height. -/
theorem Partition.branch_wave {u : List α} (h : C.Partition a u) (cuts : List (Bool × ℕ)) (d : ℕ) :
    ∃ (rows : List (Bool × ℝ)) (s : ℝ) (v : List (α × Bool)),
      rows.length = cuts.length + d ∧ v.map Prod.fst = outerFolds d (branch u cuts) ∧
      C.Tracks (axisProjection rows) s v ∧
      ∀ (f : α → Bool) (x : α), marked f u = 1 → x ∈ u → f x = true →
      ∀ y Y : ℝ, y ∈ Set.Ioo (C.low x) (C.low x + C.height x) →
      C.low x = (y + Y - C.height x) / 2 →
      ∀ k i : ℕ, 0 < k → Deep f k (outerFolds d (branch u cuts)) i →
      ∃ b c, b ∈ Set.Ioo (C.seam s v i) (C.seam s v i + C.height x) ∧
        axisProjection rows b = y ∧ axisProjection rows (b + C.height x) = Y ∧
        markerWave (C.low x) (C.height x) c b = y ∧
        ∀ t, |t - b| < k * C.height x →
          axisProjection rows t = markerWave (C.low x) (C.height x) c t := by
  obtain ⟨rows, s, hlen, hs⟩ := h.tracks.folds cuts
  obtain ⟨extra, v, hlen', hv, he⟩ := hs.outer d
  rw [branch_labels, List.map_map, show Prod.fst ∘ (fun x : α ↦ (x, true)) = id from rfl,
    List.map_id] at he
  refine ⟨_, s, v, by simp [hlen, hlen'], he, hv, ?_⟩
  intro f x hm hx hfx y Y hy hY k i hk hd
  have hf : ∀ z ∈ v.map Prod.fst, f z = true → z = x := by
    rw [he]
    exact fun z hz ↦ single_marker hm hx hfx z (branch_subset u cuts d hz)
  rw [← he] at hd
  obtain ⟨b, c, hb, hby, hm', hw⟩ := hv.deep_wave hf hy hd
  refine ⟨b, c, hb, hby, ?_, hm', fun t ht ↦ hw t ht.le⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hH := C.pos x
  rw [hw _ (by rw [add_sub_cancel_left, abs_of_pos hH]; exact le_mul_of_one_le_left hH.le hk')]
  linarith only [markerWave_half hH (C.low x) c b, hY, hm']

end CellChart
end StatMech.Tiles.Fold
