module

public import StatMech.FK.Tiles.CandidateSlabs
public import StatMech.FK.Tiles.MenuPaths
public import StatMech.FK.Tiles.ProbeBands
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Protected slabs on one menu of horizontal cuts

The horizontal projection uses exactly the seams of the shared row plan, followed by
whole-word folds at the upper end of the interval. Each successful grid entry has its
own physical location. Distinct diagonal intercepts require a further perturbation.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles

open Fold

/-- Strictly rightward cuts separate the reflected columns from all retained columns. -/
theorem RightCuts.nodup_abscissas {x H ρ m : ℝ} {cuts : List ℝ}
    (h : RightCuts x H ρ cuts m) : (abscissas x cuts).Nodup := by
  induction h with
  | nil => simp [abscissas]
  | @step cuts m c h hr _ _ ih =>
    rw [abscissas_snoc]
    have inj : Function.Injective (fun t : ℝ ↦ 2 * c - t) := by
      intro a b he
      exact sub_right_inj.mp he
    refine ih.append (ih.map inj) ?_
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
    have ha' : 2 * c - b ≤ m := h.extrema.2.2 ha
    have hb' : b ≤ m := h.extrema.2.2 hb
    linarith

namespace Fold

variable {α : Type*}

/-- Oriented cells after retaining and mirroring the full prefix at every end fold. -/
def endCells : ℕ → List (α × Bool) → List (α × Bool)
  | 0, v => v
  | d + 1, v => endCells d (v ++ reflectWord v)

theorem endCells_labels (d : ℕ) (v : List (α × Bool)) :
    (endCells d v).map Prod.fst = outerFolds d (v.map Prod.fst) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [endCells, ih, outerFolds]
    simp [reflectWord, Function.comp_def]

namespace CellChart

/-- The extra horizontal rows, in chronological order. The lower end stays at `a`. -/
def endRows (D : CellChart α) (a : ℝ) : ℕ → List (α × Bool) → List (Bool × ℝ)
  | 0, _ => []
  | d + 1, v => (true, D.seam a v v.length) :: endRows D a d (v ++ reflectWord v)

variable {D : CellChart α} {a : ℝ} {v : List (α × Bool)} {P : ℝ → ℝ}

theorem endRows_spec (D : CellChart α) (a : ℝ) (d : ℕ) (v : List (α × Bool)) :
    (D.endRows a d v).length = d ∧ ∀ e ∈ D.endRows a d v, e.1 = true := by
  induction d generalizing v with
  | zero => simp [endRows]
  | succ d ih =>
    obtain ⟨hl, ht⟩ := ih (v ++ reflectWord v)
    rw [endRows]
    refine ⟨by simp [hl], fun e he ↦ ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    exact ht _ he

/-- End folds extend the given projection without changing any earlier row. -/
theorem Tracks.endRows {rows : List (Bool × ℝ)} (h : D.Tracks (axisProjection rows) a v)
    (d : ℕ) :
    D.Tracks (axisProjection (rows ++ D.endRows a d v)) a (endCells d v) := by
  induction d generalizing rows v with
  | zero => simpa [CellChart.endRows, endCells]
  | succ d ih =>
    have hs : D.Tracks (axisProjection (rows ++ [(true, D.seam a v v.length)]))
        a (v ++ reflectWord v) := by
      simpa [orientedFold, start] using h.fold (false, v.length)
    simpa [CellChart.endRows, endCells] using ih hs

private theorem Tracks.indexed {x : α} {i : ℕ} (h : D.Tracks P a v)
    (hi : (v.map Prod.fst)[i]? = some x) :
    Set.InjOn P (Set.Ioo (D.seam a v i) (D.seam a v i + D.height x)) ∧
    ∀ j, i < j → D.seam a v i + D.height x ≤ D.seam a v j := by
  have hm := (h.cut i).2
  rw [List.getElem?_map, ← Nat.add_zero i, ← List.getElem?_drop] at hi
  cases he : v.drop i with
  | nil => simp [he] at hi
  | cons z u =>
    obtain ⟨z, o⟩ := z
    have hz : z = x := by simpa [he] using hi
    subst z
    rw [he, Tracks] at hm
    constructor
    · have proj (t : ℝ) (ht : t ∈ Set.Ioo (D.seam a v i) (D.seam a v i + D.height x)) :
          P t = D.value (x, o) (t - D.seam a v i) := by
        have hu : t - D.seam a v i ∈ Set.Icc 0 (D.height x) :=
          ⟨sub_nonneg.mpr ht.1.le, by linarith only [ht.2]⟩
        simpa using hm.1 _ hu
      intro s hs t ht eq
      rw [proj s hs, proj t ht] at eq
      cases o <;> simp [value] at eq <;> exact eq
    · intro j hj
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
      rw [show j = i + (n + 1) by omega, seam, seam, List.take_add, he, List.take_succ_cons]
      have hspan (l r : List (α × Bool)) : D.span (l ++ r) = D.span l + D.span r := by
        simp [span]
      rw [hspan, span_cons]
      dsimp only
      linarith only [D.span_nonneg (u.take n)]

/-- Every deep row has a unique marker ordinate in its cell. The ordinates increase
strictly with the row index. One cell higher, the image is the anchor height. -/
theorem Tracks.deep_copies {x : α} {y Y : ℝ} {k : ℕ} {f : α → Bool}
    (h : D.Tracks P a v) (hf : ∀ z ∈ v.map Prod.fst, f z = true → z = x)
    (hy : y ∈ Set.Ioo (D.low x) (D.low x + D.height x))
    (hY : D.low x = (y + Y - D.height x) / 2) (hk : 0 < k) :
    ∃ b : ℕ → ℝ, StrictMonoOn b {r | Deep f k (v.map Prod.fst) r} ∧
      ∀ r, Deep f k (v.map Prod.fst) r →
        let I := Set.Ioo (D.seam a v r) (D.seam a v r + D.height x)
        b r ∈ I ∧ P (b r) = y ∧ (∀ t ∈ I, P t = y → t = b r) ∧
        P (b r + D.height x) = Y ∧
        ∃ c, markerWave (D.low x) (D.height x) c (b r) = y ∧
          ∀ t, |t - b r| < k * D.height x → P t = markerWave (D.low x) (D.height x) c t := by
  have label (r : ℕ) (hr : Deep f k (v.map Prod.fst) r) :
      (v.map Prod.fst)[r]? = some x := by
    have he := hr.2.2 r (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hlt : r < (v.map Prod.fst).length := (Nat.le_add_right r k).trans_lt hr.2.1
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at he
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (hf _ (List.getElem_mem hlt) (Option.some.inj he))
  choose! b c hw using fun r (hr : Deep f k (v.map Prod.fst) r) ↦ h.deep_wave hf hy hr
  refine ⟨b, ?_, ?_⟩
  · intro i hi j hj hij
    exact (hw i hi).1.2.trans ((h.indexed (label i hi)).2 j hij |>.trans_lt (hw j hj).1.1)
  intro r hr
  obtain ⟨hb, hby, hm, hagree⟩ := hw r hr
  refine ⟨hb, hby, fun t ht ht' ↦ (h.indexed (label r hr)).1 ht hb (ht'.trans hby.symm),
    ?_, c r, hm, fun t ht ↦ hagree t ht.le⟩
  have hH := D.pos x
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [hagree _ (by rw [add_sub_cancel_left, abs_of_pos hH]; exact le_mul_of_one_le_left hH.le hk')]
  linarith only [markerWave_half hH (D.low x) (c r) (b r), hY, hm]

end CellChart
end Fold

/-- A smaller cut and solid error allowance preserves slab protection. -/
theorem ProtectedSlab.mono {cuts : List ℝ} {rows : List (Bool × ℝ)} {a b δ ε ε' : ℝ}
    {solid : ℝ → ℝ → Prop} (h : ProtectedSlab cuts rows a b δ ε solid) (he : ε' ≤ ε) :
    ProtectedSlab cuts rows a b δ ε' solid := by
  intro cs rs hc hr a' b' s t ha hb hst x z hx hz
  exact h cs rs (hc.imp fun _ _ e ↦ e.trans he)
    (hr.imp fun _ _ e ↦ ⟨e.1, e.2.trans he⟩) a' b' s t ha hb hst x z (hx.trans he) (hz.trans he)

namespace SlabPlan

variable {α : Type*} {f g : α → Bool} {w : List α} {ρ c₀ η : ℝ} {C : Bool → SlabCell}
  (S : SlabPlan f g w ρ c₀ η C)

/-- One tolerance for all histories of depth at most `s`, including both terminal schedules. -/
def menuTolerance (s : ℕ) : ℝ :=
  let tol := fun i ↦ slabTolerance (S.schedule i).δ (S.schedule i).n (s + S.d)
  min (tol true) (tol false)

theorem menuTolerance_pos (s : ℕ) : 0 < S.menuTolerance s :=
  lt_min (slabTolerance_pos (S.schedule true).radius_pos _ _)
    (slabTolerance_pos (S.schedule false).radius_pos _ _)

theorem menuTolerance_le (i : Bool) {r s : ℕ} (h : r ≤ s) :
    S.menuTolerance s ≤ slabTolerance (S.schedule i).δ (S.schedule i).n (r + S.d) := by
  apply le_trans (b := slabTolerance (S.schedule i).δ (S.schedule i).n (s + S.d))
  · cases i
    · exact min_le_right _ _
    exact min_le_left _ _
  unfold slabTolerance
  refine div_le_div_of_nonneg_left (S.schedule i).radius_pos.le (by positivity) ?_
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add_right h S.d))
      (by norm_num : (0 : ℝ) ≤ 2)) _) _

/-- The geometric conclusions for an entire terminal grid. Its index word is the one in
the menu. A branch selecting no marker uses the false schedule with an empty grid. -/
def TerminalSlabs (D : CellChart α) (base : ℝ) (a p : ProbePair) (X ε : ℝ)
    (solid : ℝ → ℝ → Prop) (q : List Bool) (u : List α) : Prop :=
  let T := RowPlan.mk D base w S.jobs
  let extra := D.endRows (T.base q) S.d (T.cells q)
  let rows := T.rows q ++ extra
  let v := endCells S.d (T.cells q)
  let i := (selectedMarker f g u).getD false
  let H := (C i).H
  let cuts := (S.schedule i).cuts (p i).1 X
  let xs := abscissas (p i).1 cuts
  extra.length = S.d ∧ (∀ e ∈ extra, e.1 = true) ∧
  v.map Prod.fst = outerFolds S.d u ∧ D.Tracks (axisProjection rows) (T.base q) v ∧
  Function.Injective xs.get ∧
  ∃ b : ℕ → ℝ, StrictMonoOn b {r | Deep (if i then f else g) S.k (outerFolds S.d u) r} ∧
    ∀ (r : ℕ) (j : Fin xs.length) (m : Bool),
      ((r, j), m) ∈ candidateGrid f g (X - H) H (C i).width (p i).1 cuts S.k S.d u →
      let I := Set.Ioo (D.seam (T.base q) v r) (D.seam (T.base q) v r + H)
      m = i ∧ b r ∈ I ∧ abscissaProjection cuts (xs.get j) = (p i).1 ∧
      axisProjection rows (b r) = (p i).2 ∧
      (∀ t ∈ I, axisProjection rows t = (p i).2 → t = b r) ∧
      axisProjection rows (b r + H) = (a i).2 ∧
      ProtectedSlab cuts rows (xs.get j) (b r) (S.schedule i).δ ε solid

variable {K : Set ProbePair} {levels walls : Finset ℝ} {X G B gap : ℝ}
  {P : ProbeBands K levels walls X G} {hB : 0 ≤ B} {hg : 0 < gap}

/-- On each terminal history of a realized plan, the exact prefix extends to the
end folds and the abscissa schedule with the common tolerance. -/
theorem terminalSlabs (hcell : ∀ i, C i = P.cell hB hg)
    {D : CellChart α} {base : ℝ} {s : ℕ} (hT : (RowPlan.mk D base w S.jobs).Realizes s)
    {a p : ProbePair} (ha : a ∈ P.centers) (hp : dist p a ≤ P.H / 4) {label : Bool → α}
    (hlabel : ∀ (i : Bool) z, (if i then f else g) z = true ↔ z = label i)
    (hlow : ∀ i, D.low (label i) = P.lower a p i)
    (hH : ∀ i, D.height (label i) = (C i).H)
    {L : ℝ} (hL : ∀ i, (p i).1 - B ≤ L) {solid : ℝ → ℝ → Prop}
    (hs : ∀ x z, solid x z → L ≤ x ∧ P.Remaining gap x z)
    {q : List Bool} {u : List α} (hq : (q, u, none) ∈ S.jobs) :
    S.TerminalSlabs D base a p X (S.menuTolerance s) solid q u := by
  have hC : C = fun _ ↦ P.cell hB hg := funext hcell
  subst C
  let T := RowPlan.mk D base w S.jobs
  let i := (selectedMarker f g u).getD false
  let cuts := (S.schedule i).cuts (p i).1 X
  let v := endCells S.d (T.cells q)
  have hv : v.map Prod.fst = outerFolds S.d u := by
    rw [show v = endCells S.d (T.cells q) by rfl, endCells_labels]
    exact congrArg _ (hT.word _ hq)
  have tracked := (hT.projection _ hq).endRows S.d
  have hheight : D.height (label i) = P.H := hH i
  have hy : (p i).2 ∈ Set.Ioo (D.low (label i)) (D.low (label i) + D.height (label i)) := by
    rw [hlow, hheight]
    have hi := (P.interior hp i).1
    constructor <;> linarith only [hi.1, hi.2, P.pos]
  have hY : D.low (label i) = ((p i).2 + (a i).2 - D.height (label i)) / 2 := by
    rw [hlow, hheight]
    rfl
  have hk := (S.schedule i).depth_pos.trans_le (S.depth_le i)
  have wave := tracked.deep_copies (f := if i then f else g)
    (fun z _ ↦ (hlabel i z).mp) hy hY hk
  change (endCells S.d (T.cells q)).map Prod.fst = _ at hv
  rw [hv, hheight] at wave
  obtain ⟨b, hmono, hb⟩ := wave
  obtain ⟨_, hc, _⟩ := (S.schedule i).tail (p i).1 X
  obtain ⟨hlen, flags⟩ := D.endRows_spec (T.base q) S.d (T.cells q)
  refine ⟨hlen, flags, hv, tracked, hc.nodup_abscissas.injective_get, b, hmono, ?_⟩
  intro r j m hentry
  obtain ⟨hsel, hd, hgood⟩ := mem_candidateGrid.mp hentry
  have he : m = i := by simp [i, hsel]
  subst m
  obtain ⟨hr, hproj, hunique, hanchor, c, hm, hagree⟩ := hb r hd
  have hj : (abscissas (p i).1 cuts).get j ∈ abscissas (p i).1 cuts := List.getElem_mem j.isLt
  refine ⟨rfl, hr, hc.projects_copy hj, hproj, hunique, hanchor, ?_⟩
  rw [hlow] at hm hagree
  have hsolid := P.solid_condition ha hp i (S.schedule i).radius_le (hL i) hs
  have prot := (P.clear hB hg S ha hp i).protects (S.schedule i).radius_pos hj hgood
    hm rfl hagree hsolid
  apply prot.mono
  rw [(S.schedule i).length, List.length_append, hlen]
  exact S.menuTolerance_le i (hT.depth _ hq)

/-- One menu and one positive tolerance work for every matching partition and every
probe in the enlarged boxes. All branches use the same history-indexed seams. The
geometric conclusion concerns real projected solids before placement on a lattice. -/
theorem menuSlabs (hcell : ∀ i, C i = P.cell hB hg) :
    ∃ x s, Menu f g [] w x s S.jobs ∧ 0 < S.menuTolerance s ∧
      ∀ {D : CellChart α} {base : ℝ}, D.Partition base w →
        (RowPlan.mk D base w S.jobs).Realizes s ∧
        ∀ {a p : ProbePair}, a ∈ P.centers → dist p a ≤ P.H / 4 →
        ∀ {label : Bool → α}, (∀ (i : Bool) z, (if i then f else g) z = true ↔ z = label i) →
        (∀ i, D.low (label i) = P.lower a p i) → (∀ i, D.height (label i) = (C i).H) →
        ∀ {L : ℝ}, (∀ i, (p i).1 - B ≤ L) → ∀ {solid : ℝ → ℝ → Prop},
        (∀ x z, solid x z → L ≤ x ∧ P.Remaining gap x z) →
        ∀ {q u}, (q, u, none) ∈ S.jobs →
          S.TerminalSlabs D base a p X (S.menuTolerance s) solid q u := by
  obtain ⟨plan, _, hj⟩ := S.design 0 0
  have hm : Menu f g [] w plan.x plan.s S.jobs := hj ▸ plan.menu
  refine ⟨plan.x, plan.s, hm, S.menuTolerance_pos _, ?_⟩
  intro D base hd
  have hT := hd.menu_paths hm
  refine ⟨hT, ?_⟩
  intro a p ha hp label hlabel hlow hH L hL solid hs q u hq
  exact S.terminalSlabs hcell hT ha hp hlabel hlow hH hL hs hq

end SlabPlan
end StatMech.Tiles
