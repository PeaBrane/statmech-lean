module

public import StatMech.FK.Tiles.BranchCuts
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Secondary gaps for finitely many axis cuts

After the primary gaps are fixed, project each planned seam back through its earlier
parallel folds. On each straight fragment remove open intervals about the distinct
transverse hits. All fragments and all templates use the same radius. For each fixed
sufficiently small radius there is room for a strip about each seam, errors in the
folds and displacement of the original solids.
-/

@[expose] public section
noncomputable section
open Filter Metric Topology

namespace StatMech.Tiles.SecondaryGaps

/-- The coordinate normal to the cut. As in `BranchCuts`, true means a vertical line. -/
def coord (v : Bool) (p : ℝ × ℝ) : ℝ := if v then p.1 else p.2

/-- A closed straight fragment in the original plane after the primary openings. -/
structure Run where
  vertical : Bool
  level : ℝ
  lo : ℝ
  hi : ℝ
  ordered : lo < hi

/-- Normal coordinate fixed, tangential coordinate between the two ends. -/
def Run.carrier (r : Run) : Set (ℝ × ℝ) :=
  {p | coord r.vertical p = r.level ∧ coord (!r.vertical) p ∈ Set.Icc r.lo r.hi}

/-- A transverse seam must miss both endpoints, a parallel seam the whole supporting
line. The additional coordinates `A` may protect marks, corners and other features. -/
def forbidden (R : Finset Run) (A : Bool → Finset ℝ) (v : Bool) : Finset ℝ :=
  A v ∪ R.biUnion fun r ↦ if v = r.vertical then {r.level} else {r.lo, r.hi}

/-- Each cut level occurs just once on a given fragment, even across different trees. -/
def centers (C : Bool → Finset ℝ) (r : Run) : Finset ℝ :=
  (C (!r.vertical)).filter fun q ↦ r.lo < q ∧ q < r.hi

/-- What remains of the solid after removing open intervals of radius `σ`. -/
def remaining (R : Finset Run) (C : Bool → Finset ℝ) (σ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r ∈ R, p ∈ r.carrier ∧ ∀ q ∈ centers C r, σ ≤ |coord (!r.vertical) p - q|}

/-- Spacing of distinct projected levels and clearance of the forbidden levels. -/
structure Margins (R : Finset Run) (A C : Bool → Finset ℝ) (σ : ℝ) : Prop where
  pos : 0 < σ
  off : ∀ v, ∀ q ∈ C v, ∀ a ∈ forbidden R A v, 2 * σ < |q - a|
  apart : ∀ v, ∀ q ∈ C v, ∀ t ∈ C v, q ≠ t → 2 * σ < |q - t|

variable {R : Finset Run} {A C : Bool → Finset ℝ} {σ : ℝ} {v : Bool} {q : ℝ} {r : Run}

/-- No nonemptiness requirements on the families of runs, cuts or features. -/
theorem exists_margins (h : ∀ v, ∀ q ∈ C v, q ∉ forbidden R A v) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → Margins R A C σ := by
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v, ∀ q ∈ C v, ∀ t ∈ C v ∪ forbidden R A v,
      q ≠ t → 2 * s < |q - t| := by
    refine eventually_all.mpr fun v ↦ (C v).eventually_all.mpr fun q _ ↦
      (C v ∪ forbidden R A v).eventually_all.mpr fun t _ ↦ ?_
    by_cases he : q = t
    · exact Eventually.of_forall fun _ hn ↦ (hn he).elim
    have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr he))
    have ht : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < |q - t| / 2 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)
    exact ht.mono fun _ hs _ ↦ by linarith
  obtain ⟨s, hs, hm⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨s, hs, fun σ hσ hle ↦ ⟨hσ, ?_, ?_⟩⟩
  · intro v q hq a ha
    have hn : q ≠ a := fun e ↦ h v q hq (e.symm ▸ ha)
    exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans_lt
      (hm v q hq a (Finset.mem_union_right _ ha) hn)
  · intro v q hq t ht he
    exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans_lt
      (hm v q hq t (Finset.mem_union_left _ ht) he)

private theorem ends (hr : r ∈ R) :
    r.lo ∈ forbidden R A (!r.vertical) ∧ r.hi ∈ forbidden R A (!r.vertical) := by
  constructor <;> apply Finset.mem_union_right <;>
    exact Finset.mem_biUnion.mpr ⟨r, hr, by simp⟩

/-- Even the closed interval around a transverse hit lies strictly inside the run.
A second radius of slack remains at either endpoint and at protected coordinates. -/
theorem Margins.interior (h : Margins R A C σ) (hr : r ∈ R) (hq : q ∈ centers C r)
    {u : ℝ} (hu : |u - q| ≤ σ) :
    r.lo + σ < u ∧ u < r.hi - σ ∧ ∀ a ∈ A (!r.vertical), σ < |u - a| := by
  obtain ⟨hc, hl, hh⟩ := Finset.mem_filter.mp hq
  obtain ⟨h₁, h₂⟩ := ends (A := A) hr
  have lo := h.off _ _ hc _ h₁
  have hi := h.off _ _ hc _ h₂
  rw [abs_of_pos (sub_pos.mpr hl)] at lo
  rw [abs_of_neg (sub_neg.mpr hh)] at hi
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  refine ⟨by linarith, by linarith, fun a ha ↦ ?_⟩
  have hs := h.off _ _ hc _ (Finset.mem_union_left _ ha)
  rw [abs_sub_comm u q] at hu
  linarith only [hu, hs, abs_sub_le q u a]

/-- On disjoint runs the closed holes are pairwise disjoint, even for coincident
preimages on different runs. -/
theorem Margins.unique (h : Margins R A C σ)
    (hd : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r.carrier s.carrier)
    {s : Run} {t : ℝ} {p : ℝ × ℝ}
    (hr : r ∈ R) (hs : s ∈ R) (hq : q ∈ centers C r) (ht : t ∈ centers C s)
    (hpr : p ∈ r.carrier) (hps : p ∈ s.carrier)
    (hpq : |coord (!r.vertical) p - q| ≤ σ) (hpt : |coord (!s.vertical) p - t| ≤ σ) :
    r = s ∧ q = t := by
  have he : r = s := by
    by_contra hn
    exact Set.disjoint_left.mp (hd r hr s hs hn) hpr hps
  subst s
  refine ⟨rfl, ?_⟩
  by_contra hn
  have hc := h.apart _ _ (Finset.mem_filter.mp hq).1 _ (Finset.mem_filter.mp ht).1 hn
  rw [abs_sub_comm] at hpq
  linarith only [hpq, hpt, hc, abs_sub_le q (coord (!r.vertical) p) t]

/-- The old endpoints and protected marks retain a whole radius of the solid. -/
theorem Margins.keep (h : Margins R A C σ) (hr : r ∈ R) {p : ℝ × ℝ} (hp : p ∈ r.carrier)
    {a : ℝ} (ha : a ∈ forbidden R A (!r.vertical)) (hu : |coord (!r.vertical) p - a| ≤ σ) :
    p ∈ remaining R C σ := by
  refine ⟨r, hr, hp, fun q hq ↦ ?_⟩
  have hs := h.off _ _ (Finset.mem_filter.mp hq).1 _ ha
  rw [abs_sub_comm]
  linarith only [hs, hu, abs_sub_le q (coord (!r.vertical) p) a]

/-- The new tips survive all the other openings on the run. -/
theorem Margins.tip (h : Margins R A C σ) (hr : r ∈ R) (hq : q ∈ centers C r)
    {p : ℝ × ℝ} (hn : coord r.vertical p = r.level) (hu : |coord (!r.vertical) p - q| = σ) :
    p ∈ remaining R C σ := by
  obtain ⟨hl, hh, _⟩ := h.interior hr hq hu.le
  refine ⟨r, hr, ⟨hn, by linarith only [hl, h.pos], by linarith only [hh, h.pos]⟩, ?_⟩
  intro t ht
  by_cases he : q = t
  · exact he ▸ hu.ge
  have hs := h.apart _ _ (Finset.mem_filter.mp hq).1 _ (Finset.mem_filter.mp ht).1 he
  rw [abs_sub_comm] at hu
  linarith only [hs, hu, abs_sub_le q (coord (!r.vertical) p) t]

/-- Additional removals never add solids. -/
theorem remaining_anti {D : Bool → Finset ℝ} (h : ∀ v, C v ⊆ D v) :
    remaining R D σ ⊆ remaining R C σ := by
  rintro p ⟨r, hr, hp, ha⟩
  refine ⟨r, hr, hp, fun q hq ↦ ha q ?_⟩
  obtain ⟨hc, he⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨h _ hc, he⟩

/-- Every protected point or surviving wall point misses the open strip in the
original plane. A transverse cut outside a run is separated by its nearest end. -/
theorem Margins.clear (h : Margins R A C σ) (hq : q ∈ C v) {p : ℝ × ℝ}
    (hp : p ∈ remaining R C σ ∨ coord v p ∈ A v) :
    σ ≤ |coord v p - q| := by
  have far (a : ℝ) (ha : a ∈ forbidden R A v) : σ < |a - q| := by
    rw [abs_sub_comm]
    exact lt_trans (by linarith only [h.pos] : σ < 2 * σ) (h.off v q hq a ha)
  rcases hp with ⟨r, hr, ⟨hn, hl, hh⟩, hc⟩ | ha
  · by_cases he : v = r.vertical
    · subst v
      rw [hn]
      exact (far _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, hr, by simp⟩))).le
    have he' : v = !r.vertical := by cases v <;> cases hvr : r.vertical <;> simp_all
    subst v
    obtain ⟨h₁, h₂⟩ := ends (A := A) hr
    by_cases lo : r.lo < q
    · by_cases hi : q < r.hi
      · exact hc q (Finset.mem_filter.mpr ⟨hq, lo, hi⟩)
      have ha := far _ h₂
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hi))] at ha
      linarith only [ha, hh, neg_le_abs (coord (!r.vertical) p - q)]
    have ha := far _ h₁
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt lo))] at ha
    linarith only [ha, hl, le_abs_self (coord (!r.vertical) p - q)]
  · exact (far _ (Finset.mem_union_left _ ha)).le

/-- Quantitative vacancy through any number of earlier parallel folds. The three
single error allowances are for the current seam, strip radius and original solid. -/
theorem Margins.strip (h : Margins R A C σ) {cs ds : List (Bool × ℝ)} {ε s t : ℝ}
    (hq : axisProjection cs q ∈ C v)
    (hf : List.Forall₂ (fun a b ↦ a.1 = b.1 ∧ |a.2 - b.2| ≤ ε) cs ds)
    (ht : |q - t| ≤ ε) (hs : |t - s| ≤ ε)
    (he : (3 + 2 * cs.length) * ε < σ) {p : ℝ × ℝ}
    (hp : p ∈ remaining R C σ ∨ coord v p ∈ A v) :
    ε < |coord v p - axisProjection ds s| := by
  have hc := h.clear hq hp
  rw [abs_sub_comm] at hc
  have hd := axisProjection_perturb hf q s
  rw [abs_sub_comm (coord v p)]
  linarith only [hc, hd, ht, hs, he, abs_sub_le q t s,
    abs_sub_le (axisProjection cs q) (axisProjection ds s) (coord v p)]

variable {d : ℕ} {L : Type*} {I : L → Type*}

/-- All prescribed projections, including any repeated ones, avoid the finite guards. -/
def Guarded (R : Finset Run) (A : Bool → Finset ℝ) (P : BranchCuts d I) (c : Fin d → ℝ) :
    Prop :=
  ∀ l i, BranchCuts.project i (P.ancestors l i) c ∉ forbidden R A (P.vertical i)

/-- Vacancy for a cut on a branch after moving the whole vector of seams and thickening
the new seam by `ε`. A rounded wall or protected feature may move by a further `ε`. -/
def Vacant (R : Finset Run) (A C : Bool → Finset ℝ) (σ ε : ℝ) (P : BranchCuts d I)
    (c : Fin d → ℝ) : Prop :=
  ∀ c' : Fin d → ℝ, dist c' c ≤ ε → ∀ l i s, |c' i - s| ≤ ε →
    ∀ p, p ∈ remaining R C σ ∨ coord (P.vertical i) p ∈ A (P.vertical i) →
      ε < |coord (P.vertical i) p -
        axisProjection ((P.ancestors l i).map fun a ↦ (a.1, c' a.2)) s|

theorem Margins.vacant (h : Margins R A C σ) {P : BranchCuts d I} {c : Fin d → ℝ}
    (hc : ∀ l i, BranchCuts.project i (P.ancestors l i) c ∈ C (P.vertical i))
    {ε : ℝ} (he : ∀ l i, (3 + 2 * (P.ancestors l i).length) * ε < σ) :
    Vacant R A C σ ε P c := by
  intro c' hd l i s hs p hp
  have hi (j) : |c j - c' j| ≤ ε := by
    rw [← Real.dist_eq, dist_comm]
    exact (dist_pi_le_iff (dist_nonneg.trans hd)).mp hd j
  refine h.strip (hc l i) ?_ (hi i) hs ?_ hp
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun a _ ↦ ⟨rfl, hi a.2⟩
  · simpa using he l i

/-- A lattice coordinate with a surviving preimage witness is outside the integer
collar of the rounded seam. For tile corners take `k = 4 * r + 3` and include the
offset from the tile center in the preimage error. -/
theorem Vacant.away {P : BranchCuts d I} {c : Fin d → ℝ} {ε : ℝ}
    (h : Vacant R A C σ ε P c) {n k : ℕ} (hn : 0 < n) (hk : (k : ℝ) ≤ ε * n)
    {z : Fin d → ℤ} (hz : ∀ i, |(z i : ℝ) - c i * n| ≤ ε * n)
    {l : L} {i : Fin d} {t : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ remaining R C σ ∨ coord (P.vertical i) p ∈ A (P.vertical i))
    (hit : |coord (P.vertical i) p -
      axisProjection ((P.ancestors l i).map fun a ↦ (a.1, (z a.2 : ℝ) / n))
        ((t : ℝ) / n)| ≤ ε) :
    (k : ℤ) < |t - z i| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hk) hn'
  have hd : dist (fun j ↦ (z j : ℝ) / n) c ≤ ε := by
    refine (dist_pi_le_iff he).mpr fun j ↦ ?_
    rw [Real.dist_eq, div_sub' hn'.ne', mul_comm (n : ℝ), abs_div, abs_of_pos hn']
    exact (div_le_iff₀ hn').mpr (hz j)
  by_contra! ht
  have ht' : |(t : ℝ) - z i| ≤ (k : ℝ) := by exact_mod_cast ht
  refine (h _ hd l i ((t : ℝ) / n) ?_ p hp).not_ge hit
  rw [← sub_div, abs_div, abs_of_pos hn', abs_sub_comm]
  exact (div_le_iff₀ hn').mpr (ht'.trans hk)

variable {X : Type*} [MetricSpace X]

/-- Add every guard for the original fragments to the simultaneous perturbation.
The other guards can include direct tests against the pre-cut marker positions. -/
theorem exists_guarded_perturbation [Finite L] [∀ l, Finite (I l)]
    {J : Type*} [Finite J] (R : Finset Run) (A : Bool → Finset ℝ) (P : BranchCuts d I)
    (p : ∀ l, I l → X → ℝ × ℝ) (hp : ∀ l i, Continuous (p l i))
    (g : J → BranchCuts.Guard X d) {x : X}
    (ha : ∀ l i j, i ≠ j → P.history l i = P.history l j →
      AxisHistory.Apart (p l i x) (p l j x))
    {c : Fin d → ℝ} {U : Set (X × (Fin d → ℝ))} (ho : IsOpen U) (hu : (x, c) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Fin d → ℝ, dist c' c < ε ∧ Guarded R A P c' ∧ ∃ δ > (0 : ℝ),
      {z | z ∈ U ∧ (∀ j, δ < |(g j).gap z|) ∧
        ∀ l i j, i ≠ j →
          δ < |AxisHistory.time P.vertical (P.history l i) z.2 (p l i z.1) -
            AxisHistory.time P.vertical (P.history l j) z.2 (p l j z.1)|} ∈ 𝓝 (x, c') := by
  let H := Σ _ : L, Σ i : Fin d, ↥(forbidden R A (P.vertical i))
  let guard : H → BranchCuts.Guard X d := fun a ↦
    BranchCuts.Guard.projected a.2.1 (P.ancestors a.1 a.2.1) (P.ancestors_lt a.1 a.2.1)
      (fun _ ↦ a.2.2.val) continuous_const (fun _ _ _ _ ↦ rfl)
  obtain ⟨c', hd, δ, hδ, hs⟩ := P.exists_perturbation p hp (Sum.elim g guard) ha ho hu hε
  refine ⟨c', hd, ?_, δ, hδ, mem_of_superset hs fun z hz ↦
    ⟨hz.1, fun j ↦ hz.2.1 (.inl j), hz.2.2⟩⟩
  intro l i h
  have hh := (mem_of_mem_nhds hs).2.1 (.inr ⟨l, i, _, h⟩)
  change δ < |BranchCuts.project i (P.ancestors l i) c' -
    BranchCuts.project i (P.ancestors l i) c'| at hh
  rw [sub_self, abs_zero] at hh
  exact (lt_asymm hδ hh)

section Menu

variable {T : Type*} {arity : T → ℕ} {Leaves : T → Type*} {Copies : ∀ t, Leaves t → Type*}
    [∀ t, Finite (Leaves t)] (P : ∀ t, BranchCuts (arity t) (Copies t))

/-- Union over all branches of all templates, taken in the original plane. -/
def levels (M : Finset (CutTemplate arity)) (v : Bool) : Finset ℝ :=
  M.biUnion fun p ↦
    (@Finset.univ (Leaves p.history) (Fintype.ofFinite _)).biUnion fun l ↦
      let B := P p.history
      (Finset.univ.filter fun i ↦ B.vertical i = v).image fun i ↦
        BranchCuts.project i (B.ancestors l i) p.cuts

variable {P} {M : Finset (CutTemplate arity)}

theorem mem_levels :
    q ∈ levels P M v ↔ ∃ p ∈ M, ∃ l i, (P p.history).vertical i = v ∧
      BranchCuts.project i ((P p.history).ancestors l i) p.cuts = q := by
  simp [levels, Finset.mem_biUnion]

/-- First take the union, then choose any sufficiently small radius. For each fixed
choice there is one positive tolerance for all seams, even with varying tree depths. -/
theorem exists_uniform_gaps
    (hg : ∀ p ∈ M, Guarded R A (P p.history) p.cuts) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
      Margins R A (levels P M) σ ∧ ∃ ε > 0,
        ∀ p ∈ M, Vacant R A (levels P M) σ ε (P p.history) p.cuts := by
  have hs : ∀ v, ∀ q ∈ levels P M v, q ∉ forbidden R A v := by
    intro v q hq
    obtain ⟨p, hp, l, i, rfl, rfl⟩ := mem_levels.mp hq
    exact hg p hp l i
  obtain ⟨σ₀, h₀, hm⟩ := exists_margins hs
  refine ⟨σ₀, h₀, fun σ hσ hle ↦ ⟨hm σ hσ hle, ?_⟩⟩
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ M, ∀ l i,
      (3 + 2 * ((P p.history).ancestors l i).length) * ε < σ := by
    refine M.eventually_all.mpr fun p _ ↦ eventually_all.mpr fun l ↦
      eventually_all.mpr fun i ↦ ?_
    have ht : (0 : ℝ) < 3 + 2 * ((P p.history).ancestors l i).length := by positivity
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < σ / (3 + 2 * ((P p.history).ancestors l i).length) :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hσ ht))
    exact he.mono fun _ h ↦ (mul_comm ..).trans_lt ((lt_div_iff₀ ht).mp h)
  obtain ⟨ε, hε, hd⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨ε, hε, fun p hp ↦ (hm σ hσ hle).vacant ?_ (hd p hp)⟩
  exact fun l i ↦ mem_levels.mpr ⟨p, hp, l, i, rfl, rfl⟩

/-- Compact-cover form of the secondary gap construction. The hypotheses refer only
to local templates with strict margins. The radius of the probe neighborhoods is fixed
before the secondary radius. The tolerance for rounding may then decrease with it. -/
theorem exists_cover {K : Set X} (hK : IsCompact K)
    {U : (p : CutTemplate arity) → Set (X × (Fin (arity p.history) → ℝ))}
    (h : ∀ x ∈ K, ∃ p, Guarded R A (P p.history) p.cuts ∧ U p ∈ 𝓝 (x, p.cuts)) :
    ∃ M : Finset (CutTemplate arity), ∃ r > 0,
      (∀ x ∈ K, ∃ p ∈ M, p.Covers (U p) x r) ∧
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
        Margins R A (levels P M) σ ∧ ∃ ε > 0, ε < r ∧
          ∀ p ∈ M, Vacant R A (levels P M) σ ε (P p.history) p.cuts := by
  classical
  let Good := fun p : CutTemplate arity ↦ Guarded R A (P p.history) p.cuts
  let V := fun p ↦ {z | z ∈ U p ∧ Good p}
  have hV : ∀ x ∈ K, ∃ p, V p ∈ 𝓝 (x, p.cuts) := by
    intro x hx
    obtain ⟨p, hg, hp⟩ := h x hx
    exact ⟨p, mem_of_superset hp fun _ hz ↦ ⟨hz, hg⟩⟩
  obtain ⟨M, r, hr, hc⟩ := CutTemplate.exists_finite_cover hK hV
  let S := M.filter Good
  have hg : ∀ p ∈ S, Guarded R A (P p.history) p.cuts :=
    fun _ hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨σ₀, h₀, hs⟩ := exists_uniform_gaps hg
  refine ⟨S, r, hr, ?_, σ₀, h₀, fun σ hσ hle ↦ ?_⟩
  · intro x hx
    obtain ⟨p, hp, hv⟩ := hc x hx
    have gp := (hv x p.cuts (by simpa using hr) (by simpa using hr)).2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, gp⟩, fun y c hy hc' ↦ (hv y c hy hc').1⟩
  obtain ⟨hm, ε, hε, hv⟩ := hs σ hσ hle
  refine ⟨hm, min ε (r / 2), lt_min hε (half_pos hr),
    (min_le_right ..).trans_lt (half_lt_self hr), ?_⟩
  intro p hp c hd l i s hsi z hz
  have he := min_le_left ε (r / 2)
  exact he.trans_lt (hv p hp c (hd.trans he) l i s (hsi.trans he) z hz)

/-- Starting from feasible open constraints at each probe, simultaneously separate
the copies, avoid the supplied guards and open the original walls. The second component
of a history records the positive separation achieved by that template. -/
theorem exists_cover_of_open [∀ t l, Finite (Copies t l)] {J : T → Type*}
    [∀ t, Finite (J t)] (R : Finset Run) (A : Bool → Finset ℝ)
    {K : Set X} (hK : IsCompact K)
    (p : ∀ t l, Copies t l → X → ℝ × ℝ) (hp : ∀ t l i, Continuous (p t l i))
    (g : ∀ t, J t → BranchCuts.Guard X (arity t))
    (U : ∀ t, Set (X × (Fin (arity t) → ℝ))) (ho : ∀ t, IsOpen (U t))
    (h : ∀ x ∈ K, ∃ t c, (x, c) ∈ U t ∧ ∀ l i j, i ≠ j →
      (P t).history l i = (P t).history l j → AxisHistory.Apart (p t l i x) (p t l j x)) :
    let Q := fun a : T × ℝ ↦ P a.1
    ∃ M : Finset (CutTemplate fun a : T × ℝ ↦ arity a.1), ∃ r > 0,
      (∀ x ∈ K, ∃ b ∈ M,
        let t := b.history.1
        let δ := b.history.2
        b.Covers {z | 0 < δ ∧ z ∈ U t ∧ (∀ j, δ < |(g t j).gap z|) ∧
          ∀ l i j, i ≠ j →
            δ < |AxisHistory.time (P t).vertical ((P t).history l i) z.2 (p t l i z.1) -
              AxisHistory.time (P t).vertical ((P t).history l j) z.2 (p t l j z.1)|} x r) ∧
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
        Margins R A (levels Q M) σ ∧ ∃ ε > 0, ε < r ∧
          ∀ b ∈ M, Vacant R A (levels Q M) σ ε (Q b.history) b.cuts := by
  intro Q
  apply exists_cover (P := Q) hK
  intro x hx
  obtain ⟨t, c, hc, ha⟩ := h x hx
  obtain ⟨c', _, hg, δ, hδ, hs⟩ := exists_guarded_perturbation R A (P t) (p t) (hp t)
    (g t) ha (ho t) hc zero_lt_one
  exact ⟨⟨(t, δ), c'⟩, hg, mem_of_superset hs fun _ hz ↦ ⟨hδ, hz⟩⟩

end Menu

end StatMech.Tiles.SecondaryGaps
