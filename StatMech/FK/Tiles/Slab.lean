module

public import StatMech.FK.Tiles.Abscissa
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slabs through successful marker copies

In a run of alternating copies of one cell, the vertical projection is a triangular wave.
A horizontal half-period at each potential vertical wall encounter sends a marker to the
gap center. We allow errors both in the marker position and in the two projections.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles

variable {H x₀ ρ m X w δ : ℝ} {cuts : List ℝ}

/-- Projection from alternating copies of the cell `[l, l + H]`. The lower end of one
positively oriented copy lies at `c`. -/
def markerWave (l H c t : ℝ) : ℝ :=
  l + ‖((t - c : ℝ) : AddCircle (2 * H))‖

theorem markerWave_mem (hH : 0 < H) (l c t : ℝ) :
    markerWave l H c t ∈ Set.Icc l (l + H) := by
  have hpos : 0 < 2 * H := by positivity
  refine ⟨le_add_of_nonneg_right (norm_nonneg _), add_le_add_right ?_ _⟩
  refine (AddCircle.norm_le_half_period _ hpos.ne').trans ?_
  rw [abs_of_pos hpos]
  linarith

theorem markerWave_lipschitz (l H c t u : ℝ) :
    |markerWave l H c t - markerWave l H c u| ≤ |t - u| := by
  unfold markerWave
  rw [add_sub_add_left_eq_sub]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, sub_sub_sub_cancel_right, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem markerWave_period (l H c t : ℝ) (k : ℤ) :
    markerWave l H c (t + k * (2 * H)) = markerWave l H c t := by
  unfold markerWave
  rw [add_sub_right_comm, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

/-- The two orientations on either side of a lower end. -/
theorem markerWave_cell (hH : 0 < H) (l c : ℝ) {u : ℝ} (hu : |u| ≤ H) :
    markerWave l H c (c + u) = l + |u| := by
  have hpos : 0 < 2 * H := by positivity
  unfold markerWave
  rw [add_sub_cancel_left, (AddCircle.norm_coe_eq_abs_iff _ hpos.ne').mpr]
  rw [abs_of_pos hpos]
  linarith

/-- Translating either orientation by one cell interchanges complementary heights. -/
theorem markerWave_half (hH : 0 < H) (l c t : ℝ) :
    markerWave l H c (t + H) + markerWave l H c t = 2 * l + H := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2 * H by positivity) (t - c) (-H)
  rw [Set.mem_Ioc, zsmul_eq_mul] at hk
  let u := t - c + k * (2 * H)
  have hu : |u| ≤ H := abs_le.mpr ⟨hk.1.le, by unfold u; linarith [hk.2]⟩
  have h₀ : markerWave l H c t = l + |u| := by
    rw [← markerWave_period l H c t k, show t + k * (2 * H) = c + u by unfold u; ring]
    exact markerWave_cell hH l c hu
  rw [h₀]
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  rcases le_total u 0 with h | h
  · rw [← markerWave_period l H c (t + H) k,
      show t + H + k * (2 * H) = c + (u + H) by unfold u; ring,
      markerWave_cell hH _ _ (abs_le.mpr ⟨by linarith, by linarith⟩),
      abs_of_nonneg (show 0 ≤ u + H by linarith), abs_of_nonpos h]
    ring
  rw [← markerWave_period l H c (t + H) (k - 1),
    show t + H + ↑(k - 1) * (2 * H) = c + (u - H) by unfold u; push_cast; ring,
    markerWave_cell hH _ _ (abs_le.mpr ⟨by linarith, by linarith⟩),
    abs_of_nonpos (show u - H ≤ 0 by linarith), abs_of_nonneg h]
  ring

/-- A marker in either orientation of any cell projects to its original height `y`.
The choice of lower endpoint in the marker-cell formula sends its translate to `Y`. -/
theorem markerWave_copy (hH : 0 < H) {l c b y Y : ℝ} (hy : y ∈ Set.Icc l (l + H))
    (hl : l = (y + Y - H) / 2) (hb : ∃ k : ℤ, |b - (c + k * (2 * H))| = y - l) :
    markerWave l H c b = y ∧ markerWave l H c (b + H) = Y := by
  obtain ⟨k, hk⟩ := hb
  have h : markerWave l H c b = y := by
    let u := b - (c + k * (2 * H))
    have hu : |u| ≤ H := by unfold u; rw [hk]; linarith [hy.2]
    rw [show b = c + u + k * (2 * H) by unfold u; ring, markerWave_period,
      markerWave_cell hH l c hu]
    unfold u
    rw [hk]
    ring
  exact ⟨h, by linarith [markerWave_half hH l c b]⟩

/-- The projected abscissa can approach the wall `u` only on a tail, at an offset of
one half-period from a successful marker `a` up to the residue and projection errors. -/
theorem RightCuts.wall_offset (h : RightCuts x₀ H ρ cuts m) (hH : 0 < H) (hρ : 0 < ρ)
    (htail : ∃ k : ℤ, m + x₀ = 2 * (X - H) + k * (2 * H))
    {a s u : ℝ} (ha : ∃ i : ℤ, |a - (X - H + i * (2 * H))| < w)
    (hwall : ∃ j : ℤ, u = X + j * (2 * H))
    (hclear : u ∉ Set.Icc (x₀ - H - δ) (x₀ + ρ + δ))
    (hit : |abscissaProjection cuts s - u| ≤ δ) :
    ∃ k : ℤ, |s - a - (H + k * (2 * H))| < w + δ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hwall
  obtain ⟨hl, hr, hc⟩ := h.projection hH hρ s
  by_cases he : abscissaProjection cuts s = s
  · rw [he] at hit
    refine ⟨j - i, ?_⟩
    rw [Int.cast_sub, show s - a - (H + ((j : ℝ) - i) * (2 * H)) =
      (s - u) - (a - (X - H + i * (2 * H))) by rw [hj]; ring]
    exact (abs_sub _ _).trans_lt ((add_lt_add_of_le_of_lt hit hi).trans_eq (add_comm _ _))
  have hn : cuts ≠ [] := by rintro rfl; exact he rfl
  have hm : m ≤ s := by
    by_contra! hs
    have hp := hc (le_of_not_ge (mt hl he)) hs.le
    apply hclear
    exact ⟨by linarith [hp.1, (abs_le.mp hit).2], by linarith [hp.2, (abs_le.mp hit).1]⟩
  obtain ⟨r, hr'⟩ := htail
  rw [hr hn hm] at hit
  refine ⟨r - j - i - 1, ?_⟩
  have eq : s - a - (H + ↑(r - j - i - 1) * (2 * H)) =
      -((m + x₀ - s - u) + (a - (X - H + i * (2 * H)))) := by
    rw [hr', hj]
    push_cast
    ring
  rw [eq, abs_neg]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hit hi).trans_eq (add_comm _ _))

private theorem reflect_dist {a b c d r ε : ℝ} (hc : |c - d| ≤ ε) (ha : |a - b| ≤ r) :
    |(2 * c - a) - (2 * d - b)| ≤ r + 2 * ε := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hc
  obtain ⟨h₃, h₄⟩ := abs_le.mp ha
  rw [abs_le]
  constructor <;> linarith

/-- Project through folds on either side. A true flag retains the lower coordinates,
and a false flag retains the upper coordinates. -/
def axisProjection (cuts : List (Bool × ℝ)) (s : ℝ) : ℝ :=
  cuts.foldr (fun p t ↦ if p.1 then min t (2 * p.2 - t) else max t (2 * p.2 - t)) s

/-- Moving each cut by at most `ε` changes the projection by at most twice the sum of
the allowances, uniformly over the whole line. -/
theorem axisProjection_perturb {cuts cuts' : List (Bool × ℝ)} {ε : ℝ}
    (hc : List.Forall₂ (fun c d ↦ c.1 = d.1 ∧ |c.2 - d.2| ≤ ε) cuts cuts') (s t : ℝ) :
    |axisProjection cuts s - axisProjection cuts' t| ≤
      |s - t| + 2 * cuts.length * ε := by
  induction hc with
  | nil => simp [axisProjection]
  | @cons c d cs ds h _ ih =>
    have hm : max |axisProjection cs s - axisProjection ds t|
        |(2 * c.2 - axisProjection cs s) - (2 * d.2 - axisProjection ds t)| ≤
        |s - t| + 2 * (↑cs.length + 1) * ε := by
      exact max_le (by linarith [h.2, abs_nonneg (c.2 - d.2)]) (by linarith [reflect_dist h.2 ih])
    simp only [axisProjection, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one, h.1]
    split
    · exact (abs_min_sub_min_le_max _ _ _ _).trans hm
    · exact (abs_max_sub_max_le_max _ _ _ _).trans hm

theorem abscissaProjection_perturb {cuts' : List ℝ} {ε : ℝ}
    (hc : List.Forall₂ (fun c d ↦ |c - d| ≤ ε) cuts cuts') (s t : ℝ) :
    |abscissaProjection cuts s - abscissaProjection cuts' t| ≤
      |s - t| + 2 * cuts.length * ε := by
  let tag := fun c : ℝ ↦ (true, c)
  have hr : List.Forall₂ (fun c d ↦ c.1 = d.1 ∧ |c.2 - d.2| ≤ ε)
      (cuts.map tag) (cuts'.map tag) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hc.imp fun _ _ h ↦ ⟨rfl, h⟩
  simpa [axisProjection, abscissaProjection, List.foldr_map, tag] using
    axisProjection_perturb hr s t

/-- The corresponding physical copies move by the same cumulative allowance. The list
relation matches copies by reflection history even if several have the same residue. -/
theorem abscissas_perturb {cuts' : List ℝ} {ε : ℝ}
    (hc : List.Forall₂ (fun c d ↦ |c - d| ≤ ε) cuts cuts') (x y : ℝ) :
    List.Forall₂ (fun a b ↦ |a - b| ≤ |x - y| + 2 * cuts.length * ε)
      (abscissas x cuts) (abscissas y cuts') := by
  let step := fun (xs : List ℝ) (c : ℝ) ↦ xs ++ xs.map (fun a ↦ 2 * c - a)
  suffices ∀ (r : ℝ) (xs ys : List ℝ), List.Forall₂ (fun a b ↦ |a - b| ≤ r) xs ys →
      List.Forall₂ (fun a b ↦ |a - b| ≤ r + 2 * cuts.length * ε)
        (cuts.foldl step xs) (cuts'.foldl step ys) from
    this |x - y| [x] [y] (.cons le_rfl .nil)
  induction hc with
  | nil => simp
  | @cons c d cs ds h _ ih =>
    intro r xs ys hxy
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show r + 2 * (cs.length + 1) * ε = r + 2 * ε + 2 * cs.length * ε by ring]
    apply ih
    apply List.rel_append
    · exact hxy.imp fun _ _ ha ↦ by linarith [abs_nonneg (c - d)]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hxy.imp fun _ _ ha ↦ reflect_dist h ha

/-- The support bound depends on the number of vertical cuts, independently of the
number of horizontal folds. Only an original left endpoint bound is needed. -/
theorem RightCuts.support (h : RightCuts x₀ H ρ cuts m) (hH : 0 < H) (hρ : 0 < ρ)
    (hne : cuts ≠ []) {a s B : ℝ} (ha : a ∈ abscissas x₀ cuts) (hB : 0 ≤ B)
    (hs : x₀ - B ≤ abscissaProjection cuts s) :
    |s - a| ≤ 2 ^ cuts.length * (2 * H) + B := by
  have span : m - x₀ + 2 * H ≤ 2 ^ cuts.length * (2 * H) := by
    clear hne ha hs
    induction h with
    | nil => simp
    | step _ _ hn _ ih =>
      rw [List.length_append, List.length_singleton, pow_succ]
      linarith
  obtain ⟨hl, hr, -⟩ := h.projection hH hρ s
  have h₁ : x₀ - B ≤ s := by
    rcases le_total s x₀ with hx | hx
    · rwa [hl hx] at hs
    linarith
  have h₂ : s ≤ m + B := by
    rcases le_total s m with hm | hm
    · linarith
    rw [hr hne hm] at hs
    linarith
  have h₃ : x₀ ≤ a := h.extrema.1.2 ha
  have h₄ : a ≤ m := h.extrema.2.2 ha
  rw [abs_le]
  constructor <;> linarith

/-- On a slab about the perturbed diagonal through a successful marker, the ordinate
stays within the prescribed run depth. Thus a vertical projection agreeing with the
triangular wave up to `δ` on that run stays in the enlarged clear band and, at every
vertical wall level, strictly inside the primary gap of radius `g`. The projections may
each err by `δ`, independently of the two marker-coordinate errors and slab width. -/
def ClearSlabs (x₀ X H B w g δ : ℝ) (cuts : List ℝ) (d : ℕ) (walls : Set ℝ) : Prop :=
  ∀ a ∈ abscissas x₀ cuts, (∃ i : ℤ, |a - (X - H + i * (2 * H))| < w) →
    ∀ l c b y Y : ℝ, markerWave l H c b = y → l = (y + Y - H) / 2 →
    ∀ a' b' s t : ℝ, |a' - a| ≤ δ → |b' - b| ≤ δ → |(t - b') - (s - a')| ≤ δ →
    ∀ x : ℝ, |abscissaProjection cuts s - x| ≤ δ → x₀ - B ≤ x →
      |t - b| < d * H ∧
        ∀ z : ℝ, |z - markerWave l H c t| ≤ δ →
          z ∈ Set.Icc (l - δ) (l + H + δ) ∧ (x ∈ walls → |z - Y| < g)

/-- A width `δ` is safe if the gap absorbs the residue error and five displacements:
the slab itself, two marker coordinates, and two projected coordinates. -/
theorem RightCuts.slab (h : RightCuts x₀ H ρ cuts m) (hH : 0 < H) (hρ : 0 < ρ)
    (hne : cuts ≠ []) (htail : ∃ k : ℤ, m + x₀ = 2 * (X - H) + k * (2 * H))
    {B g : ℝ} {d : ℕ} {walls : Set ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hg : w + 5 * δ ≤ g)
    (hd : 2 ^ cuts.length * (2 * H) + B + 4 * δ < d * H)
    (hw : ∀ x ∈ walls, ∃ j : ℤ, x = X + j * (2 * H))
    (hc : ∀ x ∈ walls, x ∉ Set.Icc (x₀ - H - δ) (x₀ + ρ + δ)) :
    ClearSlabs x₀ X H B w g δ cuts d walls := by
  intro a ha hi l c b y Y hmark hcell a' b' s t ha' hb' hst x hx hleft
  have hline : |(t - b) - (s - a)| ≤ 3 * δ := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha'
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb'
    obtain ⟨hs₁, hs₂⟩ := abs_le.mp hst
    rw [abs_le]
    constructor <;> linarith
  constructor
  · have hs := h.support (s := s) hH hρ hne ha (add_nonneg hB hδ.le)
      (by linarith only [hleft, (abs_le.mp hx).1])
    calc
      _ = |t - b - 0| := by rw [sub_zero]
      _ ≤ |(t - b) - (s - a)| + |s - a - 0| := abs_sub_le _ _ _
      _ < d * H := by rw [sub_zero]; linarith only [hline, hs, hd]
  intro z hz
  constructor
  · have hm := markerWave_mem hH l c t
    exact ⟨by linarith only [hm.1, (abs_le.mp hz).1],
      by linarith only [hm.2, (abs_le.mp hz).2]⟩
  intro hxw
  obtain ⟨k, hk⟩ := h.wall_offset hH hρ htail hi (hw x hxw) (hc x hxw) hx
  have hgap : markerWave l H c (b + H + k * (2 * H)) = Y := by
    rw [markerWave_period]
    linarith only [markerWave_half hH l c b, hmark, hcell]
  have hdist := markerWave_lipschitz l H c t (b + H + k * (2 * H))
  rw [hgap] at hdist
  have hu : |t - (b + H + k * (2 * H))| < w + 4 * δ := by
    rw [show t - (b + H + k * (2 * H)) =
      ((t - b) - (s - a)) + (s - a - (H + k * (2 * H))) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith only [hline, hk])
  exact (abs_sub_le z (markerWave l H c t) Y).trans_lt (by linarith only [hg, hz, hdist, hu])

/-- One positive perturbation radius works for every marker and slab in this finite
schedule. On each deep run the unperturbed vertical projection must coincide with the
triangular wave. A solid in the enlarged band can occur only at a vertical wall outside
the primary gap. No projection identity is required outside the run. -/
theorem ClearSlabs.avoids {B g : ℝ} {d : ℕ} {walls : Set ℝ}
    (h : ClearSlabs x₀ X H B w g δ cuts d walls) (hδ : 0 < δ) (rows : List (Bool × ℝ)) :
    ∃ ε > (0 : ℝ), ∀ (cuts' : List ℝ) (rows' : List (Bool × ℝ)),
      List.Forall₂ (fun c e ↦ |c - e| ≤ ε) cuts cuts' →
      List.Forall₂ (fun c e ↦ c.1 = e.1 ∧ |c.2 - e.2| ≤ ε) rows rows' →
      ∀ a ∈ abscissas x₀ cuts, (∃ i : ℤ, |a - (X - H + i * (2 * H))| < w) →
      ∀ l c b y Y : ℝ, markerWave l H c b = y → l = (y + Y - H) / 2 →
      (∀ t, |t - b| < d * H → axisProjection rows t = markerWave l H c t) →
      ∀ solid : ℝ → ℝ → Prop, (∀ x z, solid x z → x₀ - B ≤ x ∧
        (z ∈ Set.Icc (l - δ) (l + H + δ) → x ∈ walls ∧ g ≤ |z - Y|)) →
      ∀ a' b' s t : ℝ, |a' - a| ≤ δ → |b' - b| ≤ δ → |(t - b') - (s - a')| ≤ δ →
        ¬solid (abscissaProjection cuts' s) (axisProjection rows' t) := by
  let D := 2 * (cuts.length : ℝ) + 2 * (rows.length : ℝ) + 1
  have hD : 0 < D := by unfold D; positivity
  let ε := δ / D
  have hε : 0 < ε := div_pos hδ hD
  have he : D * ε = δ := mul_div_cancel₀ _ hD.ne'
  have bound (r : ℝ) (hr : r ≤ D) : r * ε ≤ δ := (mul_le_mul_of_nonneg_right hr hε.le).trans_eq he
  have hc := bound (2 * cuts.length) (by unfold D; linarith [Nat.cast_nonneg (α := ℝ) rows.length])
  have hr := bound (2 * rows.length) (by unfold D; linarith [Nat.cast_nonneg (α := ℝ) cuts.length])
  refine ⟨ε, hε, ?_⟩
  intro cuts' rows' hx hy a ha hi l c b y Y hb hl hp solid hs a' b' s t ha' hb' hst hit
  obtain ⟨hleft, hwall⟩ := hs _ _ hit
  have hdx := abscissaProjection_perturb hx s s
  have hdy := axisProjection_perturb hy t t
  simp only [sub_self, abs_zero, zero_add] at hdx hdy
  obtain ⟨ht, hband⟩ := h a ha hi l c b y Y hb hl a' b' s t ha' hb' hst _ (hdx.trans hc) hleft
  rw [hp t ht, abs_sub_comm] at hdy
  obtain ⟨hz, hgap⟩ := hband _ (hdy.trans hr)
  exact (hwall hz).2.not_gt (hgap (hwall hz).1)

/-- Fix a positive slack `η` for the wall-free central interval, a left support allowance
`B`, and a residue tolerance `w` smaller than the gap radius `g`. The number of vertical
cuts, required run depth and positive slab width can all be chosen before the abscissas.
At most an `ε` fraction of the physical copies miss the prescribed residue tolerance. -/
theorem exists_slab_template (H ρ B w g ε η : ℝ) (hH : 0 < H) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hw : 0 < w) (hg : w < g) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (n d : ℕ) (δ : ℝ), 0 < n ∧ 0 < d ∧ 0 < δ ∧ δ ≤ η ∧
      ∀ x₀ X : ℝ, ∃ (cuts : List ℝ) (m : ℝ),
        cuts.length = n ∧ RightCuts x₀ H ρ cuts m ∧
        (∃ k : ℤ, m + x₀ = 2 * (X - H) + k * (2 * H)) ∧
        (abscissaMisses (X - H) H w (abscissas x₀ cuts) : ℝ) <
          ε * (abscissas x₀ cuts).length ∧
        ∀ walls : Set ℝ, (∀ x ∈ walls, ∃ j : ℤ, x = X + j * (2 * H)) →
          (∀ x ∈ walls, x ∉ Set.Icc (x₀ - H - η) (x₀ + ρ + η)) →
          ClearSlabs x₀ X H B w g δ cuts d walls := by
  obtain ⟨n, hn, chooseCuts⟩ := abscissa_concentration H w ε hH hw hε ρ hρ
  let δ := min η ((g - w) / 5)
  have hδ : 0 < δ := lt_min hη (by linarith)
  have hδη : δ ≤ η := min_le_left _ _
  have hgap : w + 5 * δ ≤ g := by linarith [show δ ≤ (g - w) / 5 from min_le_right _ _]
  obtain ⟨d, hd⟩ := exists_nat_gt ((2 ^ n * (2 * H) + B + 4 * δ) / H)
  have hd₀ : (0 : ℝ) < d := lt_trans (by positivity) hd
  refine ⟨n, d, δ, hn, by exact_mod_cast hd₀, hδ, hδη, fun x₀ X ↦ ?_⟩
  obtain ⟨cuts, m, hlen, h, ht, hm⟩ := chooseCuts x₀ (X - H)
  refine ⟨cuts, m, hlen, h, ht, hm, fun walls hwall hclear ↦ ?_⟩
  have hne : cuts ≠ [] := by rintro rfl; simp at hlen; omega
  refine h.slab hH hρ hne ht hB hδ hgap ?_ hwall ?_
  · rw [hlen]
    exact (div_lt_iff₀ hH).mp hd
  intro x hx hx'
  apply hclear x hx
  exact ⟨by linarith only [hx'.1, hδη], by linarith only [hx'.2, hδη]⟩

end StatMech.Tiles
