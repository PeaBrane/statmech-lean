module

public import StatMech.FK.Tiles.Histories
public import StatMech.FK.Tiles.FiniteCover
public import StatMech.FK.Tiles.Slab
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Perturbing all branches of a finite cut plan

Index the nodes once, in chronological order. The leaves may have different inventories.
A single perturbation separates copies within each leaf and keeps cuts and their projections
off prescribed levels. The resulting margins persist on a product neighborhood.
-/

@[expose] public section
noncomputable section
open Filter Metric Topology

namespace StatMech.Tiles

/-- Nodes are numbered with ancestors first. A vertical line tests the abscissa.
On each leaf path, `none` means inactive and `some true` retains the lower coordinates.
The reflection choice belongs to a copy, independently of the retained side. -/
structure BranchCuts (d : ℕ) {L : Type*} (I : L → Type*) where
  vertical : Fin d → Bool
  side : L → Fin d → Option Bool
  reflected : ∀ l, I l → Fin d → Bool

namespace BranchCuts

variable {d : ℕ} {L : Type*} {I : L → Type*} (P : BranchCuts d I)
    {X : Type*} [MetricSpace X]

/-- Off-path nodes act by the identity. -/
def history (l : L) (a : I l) (i : Fin d) : Bool :=
  (P.side l i).isSome && P.reflected l a i

/-- Earlier active nodes parallel to the given cut, with the sides retained on this path. -/
def ancestors (l : L) (i : Fin d) : List (Bool × Fin d) :=
  (List.finRange d).filterMap fun j ↦
    if j < i ∧ P.vertical j = P.vertical i then (P.side l j).map (·, j) else none

theorem ancestors_lt (l : L) (i : Fin d) :
    ∀ a ∈ P.ancestors l i, a.2 < i := by
  intro a ha
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp ha
  split at hj
  next h =>
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact h.1
  contradiction

/-- A forbidden equality, expressed as a signed difference. -/
structure Guard (X : Type*) [MetricSpace X] (d : ℕ) where
  gap : X × (Fin d → ℝ) → ℝ
  continuous : Continuous gap
  dense : ∀ x, Dense {c | gap (x, c) ≠ 0}

private theorem finite_fiber (cs : List (Bool × ℝ)) (b : ℝ) :
    {t | axisProjection cs t = b}.Finite := by
  induction cs generalizing b with
  | nil => exact Set.finite_singleton b
  | cons a cs ih =>
    refine ((ih b).union (ih (2 * a.2 - b))).subset ?_
    intro t ht
    let u := axisProjection cs t
    change (if a.1 then min u (2 * a.2 - u) else max u (2 * a.2 - u)) = b at ht
    change u = b ∨ u = 2 * a.2 - b
    have h : b = u ∨ b = 2 * a.2 - u := by
      rw [← ht]
      split
      · exact min_choice _ _
      · exact max_choice _ _
    exact h.elim (fun e ↦ .inl e.symm) (fun e ↦ .inr (by linarith))

/-- Project a cut back through a chronological list of earlier folds. -/
def project (i : Fin d) (as : List (Bool × Fin d)) (c : Fin d → ℝ) : ℝ :=
  axisProjection (as.map fun a ↦ (a.1, c a.2)) (c i)

theorem continuous_project (i : Fin d) (as : List (Bool × Fin d)) :
    Continuous (project i as) := by
  induction as with
  | nil => exact continuous_apply i
  | cons a as ih =>
    have h : Continuous fun c : Fin d → ℝ ↦ 2 * c a.2 :=
      continuous_const.mul (continuous_apply a.2)
    rcases a with ⟨(_ | _), j⟩
    · exact ih.max (h.sub ih)
    · exact ih.min (h.sub ih)

/-- Forbid coincidence with a continuous level determined by the probe and earlier cuts.
Use `[]` for a direct test and `P.ancestors l i` for a test on the original wall. -/
def Guard.projected (i : Fin d) (as : List (Bool × Fin d)) (ha : ∀ a ∈ as, a.2 < i)
    (level : X × (Fin d → ℝ) → ℝ) (hl : Continuous level)
    (prior : ∀ x c c', (∀ j, j < i → c j = c' j) → level (x, c) = level (x, c')) :
    Guard X d where
  gap z := project i as z.2 - level z
  continuous := ((continuous_project i as).comp continuous_snd).sub hl
  dense x := by
    refine Metric.dense_iff.mpr fun c ε hε ↦ ?_
    have hd := dense_univ.sdiff_finite
      (finite_fiber (as.map fun a ↦ (a.1, c a.2)) (level (x, c)))
    obtain ⟨t, ht, hdist⟩ := hd.exists_dist_lt (c i) hε
    let c' := Function.update c i t
    have he (j) (hj : j < i) : c' j = c j := Function.update_of_ne hj.ne _ _
    refine ⟨c', (dist_pi_lt_iff hε).mpr ?_, sub_ne_zero.mpr ?_⟩
    · intro j
      by_cases hji : j = i
      · simpa [c', hji, dist_comm] using hdist
      simpa [c', hji] using hε
    have hmap : as.map (fun a ↦ (a.1, c' a.2)) = as.map (fun a ↦ (a.1, c a.2)) :=
      List.map_congr_left fun a h ↦ by rw [he _ (ha a h)]
    change project i as c' ≠ level (x, c')
    rw [project, hmap, prior x c' c he, show c' i = t from Function.update_self ..]
    exact ht.2

/-- Affine tests may also involve later cuts provided their linear part is nonzero. -/
def Guard.affine (A : (Fin d → ℝ) →L[ℝ] ℝ) (hA : A ≠ 0) (b : X → ℝ) (hb : Continuous b) :
    Guard X d where
  gap z := A z.2 - b z.1
  continuous := (A.continuous.comp continuous_snd).sub (hb.comp continuous_fst)
  dense x := by
    refine Metric.dense_iff.mpr fun c ε hε ↦ ?_
    obtain ⟨c', hc', hg⟩ := CutTemplate.exists_generic_cuts isOpen_univ
      (Set.mem_univ (x, c)) (fun _ : Unit ↦ A) (fun _ ↦ hA) (fun _ ↦ b) (fun _ ↦ hb) hε
    exact ⟨c', hc', sub_ne_zero.mpr ((mem_of_mem_nhds hg).2 ())⟩

private theorem exists_slack {A : Type*} [Finite A] (f : A → X × (Fin d → ℝ) → ℝ)
    (hf : ∀ a, Continuous (f a)) {x : X} (hd : ∀ a, Dense {c | f a (x, c) ≠ 0})
    {c : Fin d → ℝ} {U : Set (X × (Fin d → ℝ))} (ho : IsOpen U) (hu : (x, c) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Fin d → ℝ, dist c' c < ε ∧ ∃ δ > (0 : ℝ),
      {z | z ∈ U ∧ ∀ a, δ < |f a z|} ∈ 𝓝 (x, c') := by
  have hd' : Dense (⋂ a, {c | f a (x, c) ≠ 0}) := by
    rw [← Set.sInter_range]
    apply (Set.finite_range _).dense_sInter
    · rintro _ ⟨a, rfl⟩
      exact isOpen_ne_fun ((hf a).comp (continuous_const.prodMk continuous_id)) continuous_const
    · rintro _ ⟨a, rfl⟩
      exact hd a
  have ho' : IsOpen {c' : Fin d → ℝ | (x, c') ∈ U} :=
    ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨c', ⟨hu', hc'⟩, hne⟩ := hd'.inter_open_nonempty _ (ho'.inter isOpen_ball)
    ⟨c, hu, mem_ball_self hε⟩
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, δ < |f a (x, c')| :=
    eventually_all.mpr fun a ↦ mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (abs_pos.mpr (Set.mem_iInter.mp hne a)))
  obtain ⟨δ, hδ, hsmall⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨c', hc', δ, hδ, ?_⟩
  change ∀ᶠ z in 𝓝 (x, c'), z ∈ U ∧ ∀ a, δ < |f a z|
  exact Filter.Eventually.and (ho.mem_nhds hu') (eventually_all.mpr fun a ↦
    (isOpen_lt continuous_const (hf a).abs).mem_nhds (hsmall a))

variable {J : Type*} [Finite J] [Finite L] [∀ l, Finite (I l)]

/-- One shared cut vector, as close as requested to the nominal one, gives a common
positive clearance from all forbidden levels and separates all distinct copies in each
leaf. Equal histories in different leaves impose no condition. Both clearances and the
original open constraints survive simultaneous perturbations of probes and cuts. -/
theorem exists_perturbation (p : ∀ l, I l → X → ℝ × ℝ) (hp : ∀ l i, Continuous (p l i))
    (g : J → Guard X d) {x : X}
    (ha : ∀ l i j, i ≠ j → P.history l i = P.history l j →
      AxisHistory.Apart (p l i x) (p l j x))
    {c : Fin d → ℝ} {U : Set (X × (Fin d → ℝ))} (ho : IsOpen U) (hu : (x, c) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Fin d → ℝ, dist c' c < ε ∧ ∃ δ > (0 : ℝ),
      {z | z ∈ U ∧ (∀ a, δ < |(g a).gap z|) ∧
        ∀ l i j, i ≠ j →
          δ < |AxisHistory.time P.vertical (P.history l i) z.2 (p l i z.1) -
            AxisHistory.time P.vertical (P.history l j) z.2 (p l j z.1)|} ∈ 𝓝 (x, c') := by
  let R := Σ l, {ij : I l × I l // ij.1 ≠ ij.2}
  let t := fun l i (z : X × (Fin d → ℝ)) ↦
    AxisHistory.time P.vertical (P.history l i) z.2 (p l i z.1)
  let f : J ⊕ R → X × (Fin d → ℝ) → ℝ := Sum.elim (fun a ↦ (g a).gap)
    (fun r z ↦ t r.1 r.2.val.1 z - t r.1 r.2.val.2 z)
  have ht l i : Continuous (t l i) := by
    have h := AxisHistory.continuous_position P.vertical (P.history l i)
      (continuous_snd (X := X)) ((hp l i).comp continuous_fst)
    exact h.snd.sub h.fst
  have hf : ∀ a, Continuous (f a) := by
    rintro (a | ⟨l, ⟨⟨i, j⟩, _⟩⟩)
    · exact (g a).continuous
    · exact (ht l i).sub (ht l j)
  have hd : ∀ a, Dense {c | f a (x, c) ≠ 0} := by
    rintro (a | ⟨l, ⟨⟨i, j⟩, hij⟩⟩)
    · exact (g a).dense x
    refine Metric.dense_iff.mpr fun b r hr ↦ ?_
    obtain ⟨b', hb', δ, hδ, hg⟩ := AxisHistory.exists_separated_cuts P.vertical (P.history l)
      (p l) (hp l) (ha l) isOpen_univ (Set.mem_univ (x, b)) hr
    exact ⟨b', hb', abs_pos.mp (hδ.trans ((mem_of_mem_nhds hg).2 i j hij))⟩
  obtain ⟨c', hc', δ, hδ, hs⟩ := exists_slack f hf hd ho hu hε
  refine ⟨c', hc', δ, hδ, mem_of_superset hs fun z hz ↦ ?_⟩
  exact ⟨hz.1, fun a ↦ hz.2 (.inl a), fun l i j hij ↦ hz.2 (.inr ⟨l, (i, j), hij⟩)⟩

end BranchCuts
end StatMech.Tiles
