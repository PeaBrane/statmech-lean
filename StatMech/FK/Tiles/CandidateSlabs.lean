module

public import StatMech.FK.Tiles.CandidateLabels
public import StatMech.FK.Tiles.FoldIntervals
public import StatMech.FK.Tiles.SlabSchedule
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Protected diagonal slabs for the candidate grid of one branch

The selected marker determines the abscissa schedule. The partition gives a single
horizontal fold sequence and a common ordinate for all copies in each deep row.
Every indexed candidate projects to the original marker and has a clear diagonal slab.
The perturbation budget includes displacements of the original solids.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles

open Fold

/-- Both a retained column and its reflection project to the initial abscissa. -/
theorem RightCuts.projects_copy {x₀ H ρ m a : ℝ} {cuts : List ℝ}
    (h : RightCuts x₀ H ρ cuts m) (ha : a ∈ abscissas x₀ cuts) :
    abscissaProjection cuts a = x₀ := by
  induction h generalizing a with
  | nil => simpa [abscissas, abscissaProjection] using ha
  | @step cuts m c h hr _ _ ih =>
    rw [abscissas_snoc] at ha
    simp only [abscissaProjection, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rcases List.mem_append.mp ha with ha | ha
    · have hle : a ≤ m := h.extrema.2.2 ha
      rw [min_eq_left (by linarith : a ≤ 2 * c - a)]
      exact ih ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hle : u ≤ m := h.extrema.2.2 hu
    rw [sub_sub_cancel, min_eq_right (by linarith : u ≤ 2 * c - u)]
    exact ih hu

/-- Allocate one displacement for the original solid and two per perturbed fold. -/
def slabTolerance (δ : ℝ) (n m : ℕ) : ℝ := δ / (2 * (n : ℝ) + 2 * m + 1)

theorem slabTolerance_pos {δ : ℝ} (hδ : 0 < δ) (n m : ℕ) : 0 < slabTolerance δ n m := by
  unfold slabTolerance
  positivity

/-- The slab of intercept radius `δ` remains clear when the center moves by at most
`δ` in each coordinate. Allow errors of `ε` in every cut and in each coordinate of
the projected point at which a solid could occur. -/
def ProtectedSlab (cuts : List ℝ) (rows : List (Bool × ℝ)) (a b δ ε : ℝ)
    (solid : ℝ → ℝ → Prop) : Prop :=
  ∀ (cuts' : List ℝ) (rows' : List (Bool × ℝ)),
    List.Forall₂ (fun c e ↦ |c - e| ≤ ε) cuts cuts' →
    List.Forall₂ (fun c e ↦ c.1 = e.1 ∧ |c.2 - e.2| ≤ ε) rows rows' →
    ∀ a' b' s t : ℝ, |a' - a| ≤ δ → |b' - b| ≤ δ → |(t - b') - (s - a')| ≤ δ →
    ∀ x z : ℝ, |abscissaProjection cuts' s - x| ≤ ε → |axisProjection rows' t - z| ≤ ε →
      ¬solid x z

/-- The projection errors and the possible displacement of a solid together fit
within the original slab allowance. The wall test is applied at the original solid. -/
theorem ClearSlabs.protects {x₀ X H B w g δ a b l c y Y : ℝ} {cuts : List ℝ} {d : ℕ}
    {walls : Set ℝ} {rows : List (Bool × ℝ)} {solid : ℝ → ℝ → Prop}
    (h : ClearSlabs x₀ X H B w g δ cuts d walls) (hδ : 0 < δ)
    (ha : a ∈ abscissas x₀ cuts) (hi : ∃ j : ℤ, |a - (X - H + j * (2 * H))| < w)
    (hb : markerWave l H c b = y) (hl : l = (y + Y - H) / 2)
    (hp : ∀ t, |t - b| < d * H → axisProjection rows t = markerWave l H c t)
    (hs : ∀ x z, solid x z → x₀ - B ≤ x ∧
      (z ∈ Set.Icc (l - δ) (l + H + δ) → x ∈ walls ∧ g ≤ |z - Y|)) :
    ProtectedSlab cuts rows a b δ (slabTolerance δ cuts.length rows.length) solid := by
  let ε := slabTolerance δ cuts.length rows.length
  have hε : 0 < ε := slabTolerance_pos hδ _ _
  have he : (2 * (cuts.length : ℝ) + 2 * rows.length + 1) * ε = δ :=
    mul_div_cancel₀ _ (by positivity)
  intro cuts' rows' hc hr a' b' s t ha' hb' hst x z hx hz hit
  obtain ⟨hleft, hwall⟩ := hs x z hit
  have hdx := abscissaProjection_perturb hc s s
  have hdy := axisProjection_perturb hr t t
  simp only [sub_self, abs_zero, zero_add] at hdx hdy
  have hx' : |abscissaProjection cuts s - x| ≤ δ := by
    refine (abs_sub_le _ (abscissaProjection cuts' s) _).trans ?_
    linarith only [hdx, hx, he, mul_nonneg (Nat.cast_nonneg rows.length) hε.le]
  obtain ⟨ht, hband⟩ := h a ha hi l c b y Y hb hl a' b' s t ha' hb' hst x hx' hleft
  have hz' : |z - markerWave l H c t| ≤ δ := by
    rw [← hp t ht, abs_sub_comm]
    refine (abs_sub_le _ (axisProjection rows' t) _).trans ?_
    linarith only [hdy, hz, he, mul_nonneg (Nat.cast_nonneg cuts.length) hε.le]
  obtain ⟨hmem, hgap⟩ := hband z hz'
  exact (hwall hmem).2.not_gt (hgap (hwall hmem).1)

/-- On a branch starting from an actual partition, choose the rows and their marker
ordinates once. Every entry of the selected schedule's grid is a preimage of the
original marker, one cell below a preimage of its gap height. The same positive
perturbation tolerance protects all these diagonal slabs at once. -/
theorem SlabPlan.candidateSlabs {α : Type*} {f g : α → Bool} {w : List α} {ρ c₀ η : ℝ}
    {C : Bool → SlabCell} (p : SlabPlan f g w ρ c₀ η C)
    {D : CellChart α} {base : ℝ} (h : D.Partition base w) (path : List (Bool × ℕ))
    {i : Bool} (hsel : selectedMarker f g (CellChart.branch w path) = some i)
    {u : α} (hm : marked (if i then f else g) w = 1)
    (hu : u ∈ w) (hmark : (if i then f else g) u = true) (hH : D.height u = (C i).H)
    {x₀ X y Y : ℝ} (hy : y ∈ Set.Ioo (D.low u) (D.low u + D.height u))
    (hY : D.low u = (y + Y - D.height u) / 2) {walls : Set ℝ}
    (hw : ∀ x ∈ walls, ∃ j : ℤ, x = X + j * (2 * (C i).H))
    (hc : ∀ x ∈ walls, x ∉ Set.Icc (x₀ - (C i).H - (C i).slack)
      (x₀ + (C i).right + (C i).slack)) {solid : ℝ → ℝ → Prop}
    (hs : ∀ x z, solid x z → x₀ - (C i).B ≤ x ∧
      (z ∈ Set.Icc (D.low u - (p.schedule i).δ) (D.low u + (C i).H + (p.schedule i).δ) →
        x ∈ walls ∧ (C i).gap ≤ |z - Y|)) :
    let cuts := (p.schedule i).cuts x₀ X
    let δ := (p.schedule i).δ
    let ε := slabTolerance δ (p.schedule i).n (path.length + p.d)
    0 < ε ∧ ∃ (rows : List (Bool × ℝ)) (s : ℝ) (v : List (α × Bool)) (b : ℕ → ℝ),
      rows.length = path.length + p.d ∧ v.map Prod.fst = outerFolds p.d (CellChart.branch w path) ∧
      D.Tracks (axisProjection rows) s v ∧
      ∀ (r : ℕ) (j : Fin (abscissas x₀ cuts).length) (m : Bool),
        ((r, j), m) ∈ candidateGrid f g (X - (C i).H) (C i).H (C i).width x₀ cuts p.k p.d
          (CellChart.branch w path) →
        m = i ∧ b r ∈ Set.Ioo (D.seam s v r) (D.seam s v r + (C i).H) ∧
        abscissaProjection cuts ((abscissas x₀ cuts).get j) = x₀ ∧
        axisProjection rows (b r) = y ∧ axisProjection rows (b r + (C i).H) = Y ∧
        ProtectedSlab cuts rows ((abscissas x₀ cuts).get j) (b r) δ ε solid := by
  obtain ⟨rows, s, v, hlen, labels, tracked, wave⟩ := h.branch_wave path p.d
  have hk := (p.schedule i).depth_pos.trans_le (p.depth_le i)
  have row := fun r ↦ wave (if i then f else g) u hm hu hmark y Y hy hY p.k r hk
  rw [hH] at row hY
  choose! b c hrow using row
  refine ⟨slabTolerance_pos (p.schedule i).radius_pos _ _, rows, s, v, b, hlen, labels,
    tracked, ?_⟩
  intro r j m hentry
  obtain ⟨hselected, hdeep, hgood⟩ := mem_candidateGrid.mp hentry
  have heq := Option.some.inj (hselected.symm.trans hsel)
  subst m
  obtain ⟨hb, hby, hbY, hwave, hagree⟩ := hrow r hdeep
  obtain ⟨_, hcuts, _⟩ := (p.schedule i).tail x₀ X
  have hj : (abscissas x₀ ((p.schedule i).cuts x₀ X)).get j ∈
      abscissas x₀ ((p.schedule i).cuts x₀ X) := List.getElem_mem j.isLt
  refine ⟨rfl, hb, hcuts.projects_copy hj, hby, hbY, ?_⟩
  have hprot := (p.clear i x₀ X walls hw hc).protects (p.schedule i).radius_pos hj hgood
    hwave hY hagree hs
  rw [(p.schedule i).length x₀ X, hlen] at hprot
  exact hprot

end StatMech.Tiles
