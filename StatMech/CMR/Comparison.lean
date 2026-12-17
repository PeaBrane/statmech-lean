module

public import StatMech.CMR.Periodic
public import StatMech.CMR.Reverse
public import StatMech.Ising.Disorder

/-!
# One weakly convergent sequence for the two directions of blue order

The comparison, moment limits and the exhaustion of the root cluster are
derived here. The finite model identities, a local expansion with centered
noise, and spatial ergodic convergence are separate hypotheses.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace StatMech.CMR.Periodic

variable {V Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω] {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
  {P : Periodic V ν μ}

def pairTest (P : Periodic V ν μ) (F : SpatialField P.selection.limit) (x : V) (k : ℕ) :=
  ∫ ω, F.field P.root ω * F.field x ω ∂(ν k).val

def boxTest (P : Periodic V ν μ) (F : SpatialField P.selection.limit) (n k : ℕ) :=
  ∫ ω, spatialMean F.field (P.box n) ω ^ 2 ∂(ν k).val

theorem pair_limit (F : SpatialField P.selection.limit) (hc : ∀ y, Continuous (F.field y))
    (x : V) : Tendsto (P.pairTest F x) atTop (𝓝 (F.pair x)) := by
  have h (ω) : |F.field P.root ω * F.field x ω| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (F.bound _ _)).trans (F.bound _ _)
  simpa only [Measure.restrict_univ, Pi.mul_apply] using!
    weak_clopen P.weak isClopen_univ ((hc P.root).mul (hc x)) h

theorem box_limit (F : SpatialField P.selection.limit) (hc : ∀ y, Continuous (F.field y))
    (n : ℕ) : Tendsto (P.boxTest F n) atTop (𝓝 (F.boxMoment n)) := by
  have h (ω) : |spatialMean F.field (P.box n) ω| ≤ 1 := by
    unfold spatialMean
    by_cases hz : (P.box n).card = 0
    · simp [hz]
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (P.box n).card : (0 : ℝ) ≤ _), div_le_iff₀
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)), one_mul]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun y _ ↦ F.bound y ω).trans (by simp))
  have hb (ω) : |spatialMean F.field (P.box n) ω ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h ω)
  have ht : Continuous (fun ω ↦ spatialMean F.field (P.box n) ω ^ 2) :=
    ((continuous_finsetSum _ (fun i _ ↦ hc i)).div_const _).pow _
  simpa only [Measure.restrict_univ, Pi.mul_apply] using! weak_clopen P.weak isClopen_univ ht hb

/-- One disorder law for all windows and displacements. -/
structure Disorder where
  β : ℝ
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  positive : 0 < β
  symmetric : MeasurePreserving (fun x ↦ -x) law law
  nontrivial : law {x | x ≠ 0} ≠ 0

/-- The changing finite systems represent the two observables by an
independent replacement window with a uniform edge budget. -/
structure Mark (P : Periodic V ν μ) (J : Disorder) where
  obs : SpatialField P.selection.limit
  continuous : ∀ x, Continuous (obs.field x)
  support : Finset V
  odd : Odd support.card
  translate : V → V → V
  product : ∀ x ω, obs.field x ω = ∏ i ∈ support, P.q (translate x i) ω
  edges : ℕ
  realize : ∀ x, ∀ᶠ k in atTop, Interpolation.FinitePair J.β J.law edges
    (P.pairTest obs x k) (P.pairTest (SpatialField.site P.selection.limit) x k)

variable {J : Disorder}

theorem Mark.comparison (A : Mark P J) :
    ∃ C tail : ℕ → ℝ, Tendsto tail atTop (𝓝 0) ∧ ∀ M x,
      A.obs.pair x ≤ C M * (SpatialField.site P.selection.limit).pair x + tail M := by
  let := J.prob
  refine Interpolation.selected_iid J.β J.law _ _ (N := A.edges)
    J.positive J.symmetric J.nontrivial fun x ↦ ?_
  exact ⟨_, _, pair_limit A.obs A.continuous x,
    pair_limit (P := P) (SpatialField.site P.selection.limit) P.continuous_q x, A.realize x⟩

def Mark.channel (A : Mark P J) : OddChannel P.selection.limit where
  obs := A.obs
  support := A.support
  odd := A.odd
  translate := A.translate
  product := A.product
  C := A.comparison.choose
  tail := A.comparison.choose_spec.choose
  vanishing := A.comparison.choose_spec.choose_spec.1
  compare := A.comparison.choose_spec.choose_spec.2

structure PairTerm (P : Periodic V ν μ) (J : Disorder) where
  left : Mark P J
  right : Mark P J
  obs : SpatialField P.selection.limit
  continuous : ∀ x, Continuous (obs.field x)
  realize : ∀ n, ∀ᶠ k in atTop, ReplicaForm (P.boxTest left.obs n k)
    (P.boxTest right.obs n k) (P.boxTest obs n k)

def PairTerm.mixed (T : PairTerm P J) : MixedTerm P.selection.limit where
  left := T.left.channel
  right := T.right.channel
  obs := T.obs
  fixedBox n := ⟨_, _, _, box_limit T.left.obs T.left.continuous n,
    box_limit T.right.obs T.right.continuous n, box_limit T.obs T.continuous n, T.realize n⟩


/-- Leaving a finite window is the complement of a finite union of exact shapes. -/
def exits (P : Periodic V ν μ) (B : Finset V) : Set Ω :=
  (⋃ A ∈ B.powerset, P.cluster A)ᶜ

omit [HasOuterApproxClosed Ω] in
theorem exits_measurable (P : Periodic V ν μ) (B : Finset V) :
    MeasurableSet (P.exits B) :=
  (MeasurableSet.biUnion (p := fun A ↦ A ∈ B.powerset) B.powerset.countable_toSet
    (fun A _ ↦ (P.clopen A).isOpen.measurableSet)).compl

theorem exit_limit (P : Periodic V ν μ) {B : ℕ → Finset V}
    (h : ∀ A, ∀ᶠ n in atTop, A ⊆ B n) (ω : Ω) :
    ∀ᶠ n in atTop, ω ∈ P.exits (B n) ↔ ω ∉ P.selection.limit.finiteSites := by
  change ∀ᶠ n in atTop, ω ∈ P.exits (B n) ↔ ω ∉ ⋃ A, P.cluster A
  by_cases hf : ω ∈ ⋃ A, P.cluster A
  · obtain ⟨A, ha⟩ := Set.mem_iUnion.mp hf
    filter_upwards [h A] with n hn
    exact iff_of_false (fun hx ↦ hx (Set.mem_iUnion₂.mpr
      ⟨A, mem_powerset.mpr hn, ha⟩)) (fun hn ↦ hn hf)
  · exact Eventually.of_forall fun _ ↦ iff_of_true (fun hx ↦ by
      obtain ⟨A, _, ha⟩ := Set.mem_iUnion₂.mp hx
      exact hf (Set.mem_iUnion.mpr ⟨A, ha⟩)) hf

/-- Data for the finite-radius expansion. Distant activation noise only
has to be centered against distant translates in sufficiently large volumes. -/
structure Windows (P : Periodic V ν μ) (J : Disorder) where
  B : ℕ → Finset V
  exhaust : ∀ A, ∀ᶠ n in atTop, A ⊆ B n
  count : ℕ → ℕ
  term : ∀ n, Fin (count n) → PairTerm P J
  noise : ℕ → SpatialField P.selection.limit
  continuous : ∀ n x, Continuous ((noise n).field x)
  range : ∀ n, ∃ A : Finset V, ∀ x ∉ A, ∀ᶠ k in atTop, P.pairTest (noise n) x k = 0
  expand : ∀ n, (P.exits (B n)).indicator (P.q P.root) =ᵐ[μ.val]
    (noise n).field P.root + ∑ i, (term n i).obs.field P.root

def Windows.expansion (H : Windows P J) : OddExpansion P.selection.limit where
  arm n := P.exits (H.B n)
  event _ := P.exits_measurable _
  approach := .of_forall (P.exit_limit H.exhaust)
  count := H.count
  term n i := (H.term n i).mixed
  noise := H.noise
  range n := by
    obtain ⟨A, hA⟩ := H.range n
    exact ⟨A, fun x hx ↦ tendsto_nhds_unique (pair_limit _ (H.continuous n) x)
      (tendsto_const_nhds.congr' ((hA x hx).mono fun _ h ↦ h.symm))⟩
  expansion := H.expand

/-- Order and the strict moment comparison from a weak limit and finite
model identities. Neither implication of the equivalence is an input. -/
theorem order [Countable V] (P : Periodic V ν μ) (J : Disorder) (H : Windows P J) :
    let L := P.selection.limit
    (0 < L.q2 ↔ 0 < L.d2) ∧
    (0 < L.q2 → L.qs < 0 ∧ L.qd ^ 2 / L.q2 ≤ L.d2 ∧ L.q2 < L.qd ^ 2 / L.q2) :=
  ⟨P.selection.order_iff_of_expansion H.expansion, P.selection.strict_moments⟩

end StatMech.CMR.Periodic
