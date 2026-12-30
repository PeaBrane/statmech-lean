module

import StatMech

/-! Regression checks for the finite identities and the analytic boundary cases. -/
open StatMech
open Classical
noncomputable section

namespace Examples

-- With zero off-diagonal correlation, the two diagonal terms still give half the overlap.
example (μ : Weight (Bool → Bool))
    (h : (μ.expect fun σ ↦ Tilt.sign (σ true) * Tilt.sign (σ false)) = 0) :
    (μ.expect fun σ ↦ μ.expect fun τ ↦ SpinGlass.siteOverlap σ τ ^ 2) = 1 / 2 := by
  have h' : (μ.expect fun σ ↦ Tilt.sign (σ false) * Tilt.sign (σ true)) = 0 := by
    simpa only [mul_comm] using h
  have diag (a : Bool) : Tilt.sign a * Tilt.sign a = 1 := by cases a <;> simp [Tilt.sign]
  rw [SpinGlass.expect_siteOverlap_sq]
  norm_num [Fintype.sum_bool, diag, h, h']

-- Two equal blocks can lose their entire overlap on merging.
example : SpinGlass.mergeLoss Tilt.sign = 1 := by
  norm_num [SpinGlass.mergeLoss, Fintype.sum_bool, Tilt.sign]

def twoSites : Network Bool Unit := ⟨fun _ => false, fun _ => true⟩

-- Zero bonds leave two singletons. Global charge zero is insufficient.
example : ¬ twoSites.Neutral ∅ ![false, false, true, true] ![(1 : ZMod 3), 1, -1, -1] := by
  have h : ¬ twoSites.Linked ∅ false true := by
    intro hxy
    have he := twoSites.eq_of_compatible ∅ (σ := id) (by simp [Network.Compatible]) hxy
    exact Bool.false_ne_true he
  simp [twoSites.neutral_four_three_state, h]

-- In a single cluster both pairings hold, but their union contributes one.
example :
    twoSites.colorMean {()} (spinWord ZMod.stdAddChar
      ![false, false, true, true] ![(1 : ZMod 3), 1, -1, -1]) = 1 := by
  have h : twoSites.Linked {()} false true := twoSites.edge_linked {()} (e := ()) (by simp)
  rw [twoSites.conditional_word (ZMod.isPrimitive_stdAddChar 3)]
  simp [twoSites.neutral_four_three_state, h]

-- The affine-line exclusion cannot start at two spins of opposite charge.
example : ThreeState.cost 8 ![false, true] = 0 := by
  norm_num [ThreeState.cost, ThreeState.pair, Fin.sum_univ_succ]

open Filter Topology

-- One can assign zero at a puncture even when the regular values tend to one.
def puncturedOne (z : ℂ) : ℝ := if z = 0 then 0 else 1

example {K d : ℝ} (hg : ∀ᶠ z in cocompact ℂ, puncturedOne z ≤ K * ‖z‖ ^ d) :
    0 ≤ d := by
  refine punctured_exponent_nonneg {0} ?_ ?_ ?_ ⟨1, by simp, by simp [puncturedOne]⟩ hg
  · intro z
    unfold puncturedOne
    split <;> norm_num
  · intro z hz
    simp only [Finset.mem_singleton] at hz
    apply SupportedAt.of_local_norm (g := fun _ => (1 : ℂ))
      (Eventually.of_forall fun _ => differentiableAt_const _)
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [puncturedOne, hw]
  · intro a _
    refine ⟨1, Eventually.of_forall fun w => ?_⟩
    unfold puncturedOne
    split <;> norm_num

-- A pair of parallel cut edges has two distinct odd terms even when both
-- exterior marks read the same spin.
example (t : ℝ) :
    CMR.oddSum (fun _ : Bool => t) (fun _ : Unit => 1)
      (fun _ _ => -1) (fun _ => -1) = 2 * t := by
  have he : (Finset.univ : Finset (Finset Bool)) = {∅, {true}, {false}, {true, false}} := by
    decide
  rw [CMR.oddSum, he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [CMR.moment, CMR.coeff, Nat.odd_iff]
  ring

-- Polarization permits freezing the right variable while the left one moves.
example {n : ℕ} {H : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ} {y : Fin n → ℂ}
    (ha : AnalyticAt ℂ H (y, star y)) (hz : ∀ᶠ z in 𝓝 y, H (z, star z) = 0) :
    ∀ᶠ z in 𝓝 y, H (z, star y) = 0 :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (polarize ha hz)

open ThreeState ThreeState.FourSpin

-- The identity and the weight-three channel are distinct under exchange,
-- but a full turn cannot detect this off-diagonal coefficient.
example : phase 0 ≠ phase 1 ∧
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), sixPairing (Matrix.single 0 1 1) (deck * ξ) =
      sixPairing (Matrix.single 0 1 1) ξ := by
  refine ⟨phase_injective.ne (by decide), (six_loop_invariant_iff _).mpr ?_⟩
  intro i j h
  simp [Matrix.single_apply] at h
  exact Or.inr (Or.inl ⟨h.1.symm, h.2.symm⟩)

-- An impossible blue cluster has zero contribution before conditioning.
example {I R E Ω : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype E] [Fintype Ω] (A : CMR.Region I R E Ω) (y : Ω → Bool)
    (hi : ∀ σ τ, CMR.inside A.G A.h A.ρ A.o σ τ = 0) : A.overlap y = 0 := by
  simp [CMR.Region.overlap_eq, CMR.Region.common, hi]

-- Vanishing three-point amplitude contradicts the two vacuum limits and crossing.
example (N : Normalization) (u : Values) : IsEmpty (FourData N u 0) := by
  refine ⟨fun D ↦ ?_⟩
  exact N.amplitude_pos.ne (N.identify D le_rfl).1

-- The level-six shift permits the vacuum to energy edge, but the vacuum null excludes it.
example : SpinShift (Kac.label (Kac.emb 0)) (Kac.weight (Kac.emb 2)) ∧
    ¬ Kac.Tests (Kac.emb 0) (Kac.emb 2) := by
  refine ⟨(Kac.step_iff _ _).mp (by decide), fun h ↦ ?_⟩
  exact (show ¬ Generation.SpinEdge 0 2 by decide) h.edge

-- A common three-point functional cannot realize even the reversed extra edge.
example {m : ℂ} (h : Kac.PrimaryCoefficient (Kac.emb 2) (Kac.emb 0) m) : m = 0 := by
  by_contra hn
  exact (show ¬ Generation.SpinEdge 2 0 by decide) (h.tests hn).edge

-- At the right level-one thermal power both a descendant and an independent
-- top contribute. Their incoming duals have opposite signs.
open ProductSupport in
example : GradeTransfer.proper 4 5 ∧ parity 5 = -1 ∧ parity 4 = 1 := by
  refine ⟨by decide, (parity_negative _).mpr (by decide), ?_⟩
  rw [parity_rule, show jointSpin 4 = 0 by decide]
  simp

-- A collision series with a missing reference triple cannot represent the
-- normalized lattice moments, even when the other coefficient is complex.
example (A : SquareBox.ArmInput) {G : Correlations} {b : Bool → ℂ}
    (upper : NeutralPairUpper A.F) (h : SphereComparison A.F G A.K b) :
    b true ≠ 0 ∧ b false ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [(A.spin_identification upper h).1]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr A.K_pos.ne')

end Examples

namespace Examples.LongRange

open Peapods.LongRange

-- A compatible coloring is constant along a long-range path, even though
-- the network chose one orientation for each unordered pair.
example {d : ℕ} (G : FinGraph d) (ω : Config d) (x y : G.vertices)
    (σ : G.vertices → Fin 3)
    (hσ : G.network.Compatible (Network.openBonds (fun e : G.edges ↦ ω e.val)) σ)
    (h : G.Conn ω x.val y.val) : σ x = σ y :=
  G.network.eq_of_compatible _ hσ ((FinGraph.conn_iff_linked ω x y).mp h)

-- Use the paper's liminf hypothesis, including kernels without a tail limit.
example {d : ℕ} (K : Kernel d) (hd : 2 ≤ d) (hs : K.SignInvariant)
    (hp : 0 < K.J (unitAt 0))
    (ht : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ d * K.tail n))
      Filter.atTop = 0) :
    0 < K.critical ∧ ∀ᵐ ω ∂K.law K.critical, ∀ x, (cluster ω x).Finite := by
  have hT := K.tailSmall_iff_liminf.mpr ht
  exact ⟨(K.main hd hs hp hT).1, K.critical_finite_clusters_ae hd hs hp hT⟩

-- In particular, a binary model may use arbitrary signed pair scores on open edges.
example {d : ℕ} (K : Kernel d) (hd : 2 ≤ d) (hs : K.SignInvariant)
    (hp : 0 < K.J (unitAt 0)) (ht : K.TailSmall) :
    ∀ᵐ ω ∂K.law K.critical, ∀ H : Gibbs.Interaction (Vertex d) (Fin 2) ℕ,
      (∀ e, ∃ x y, H.support e = {x, y} ∧ Adj ω x y) → ∀ β, ∃! μ, H.IsDLR β μ := by
  filter_upwards [K.critical_unique_dlr_ae hd hs hp ht (Fin 2) ℕ] with ω h
  intro H hH
  apply h H
  intro e i hi j hj
  obtain ⟨x, y, he, hxy⟩ := hH e
  simp only [he, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact .refl
  · exact Relation.ReflTransGen.single hxy
  · exact Relation.ReflTransGen.single (adj_symm hxy)
  · exact .refl

end Examples.LongRange

namespace Examples.Riesz

open Peapods.NegativeRiesz MeasureTheory

-- The explicit temperature condition gives strictly positive intensity at every size.
example {a β : ℝ} (ha : 0 < a) (ha' : a < 1) (hβ : 0 < β)
    (hc : 2 * Real.pi ^ 2 * (96 / (a ^ 2 * (1 - a))) < β) {N : ℕ} (hN : 2 ≤ N) :
    0 < ∫ y, ‖Fourier.amplitude N (pos N y)‖ ^ 2 ∂palmLaw a β N := by
  refine lt_of_lt_of_le ?_ (fourier_intensity_lower ha ha' hβ hN)
  apply pow_pos
  apply lt_max_of_lt_left
  rw [sub_pos, ← mul_div_assoc]
  exact (div_lt_one hβ).mpr hc

-- At four displacement scales, exp(-4κ) = 1/3. The same C works at every size.
example {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 < β → ∀ i < N,
      palmLaw a β N {y | 4 * Real.sqrt (C / β) < |pos N y i - i|} ≤
        ENNReal.ofReal (2 / 3) := by
  obtain ⟨C, hC, h⟩ := uniform_particle_displacements ha ha'
  refine ⟨C, hC, ?_⟩
  intro N hN β hβ i hi
  have hs : 0 < Real.sqrt (C / β) := by positivity
  have he : LogConcave.tailRate * (4 * Real.sqrt (C / β)) / Real.sqrt (C / β) =
      Real.log 3 := by
    unfold LogConcave.tailRate
    field_simp
  have ht := (h N hN β hβ i hi).2.2.2.1 (4 * Real.sqrt (C / β)) (by positivity)
  rwa [he, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), ← div_eq_mul_inv] at ht

end Examples.Riesz

-- Thinning all the way to zero erases the coupling. Full retention recovers it.
example (β : ℝ) : XY.thinned 0 β = 0 ∧ XY.thinned 1 β = β := by
  simp [XY.thinned, Bond.rate, Bond.activation]

-- Two independent occupied edges contribute the square of the one-edge mean.
example (p : Set.Icc (0 : ℝ) 1) (β : ℝ) :
    XY.diluted (fun z : Bool → ℝ ↦ z true * z false) p β = (p.val * β) ^ 2 := by
  rw [XY.diluted, Weight.expect_prob, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
  simp only [Weight.product_prob]
  simp [Weight.prob, Weight.bernoulli, Weight.total,
    Fintype.sum_prod_type, Equiv.boolArrowEquivProd]
  ring

namespace Examples.Cuts

open StatMech.FourCycle Finset

def shore (i : Bool) := if i then shore₁ else shore₂

-- The two nested shores overlap. Their joint strict inequality comes from a
-- surviving path after one edge is removed, with no partition enumeration.
example (β : ℝ) (hβ : 0 < β) :
    let f := Tilt.cutOrthant cycle shore univ (fun _ ↦ 1)
    Tilt.tilted cycle β (fun _ ↦ 1) 0 f < Tilt.independent β (fun _ ↦ 1) f := by
  have hs := nested_cuts β hβ
  have hd : (↑(univ : Finset Bool) : Set Bool).PairwiseDisjoint (fun i ↦ cycle.cut (shore i)) := by
    intro i _ j _ hij
    cases i <;> cases j
    · contradiction
    · exact hs.2.1.symm
    · exact hs.2.1
    · contradiction
  have hc (i : Bool) : (cycle.cut (shore i)).card = 2 := by cases i <;> decide
  have ht := Tilt.cut_orthant_comparison cycle shore univ (fun _ ↦ 1) hβ hd
    (fun i _ ↦ card_pos.mp (by rw [hc]; decide)) (fun i _ ↦ by rw [hc]; decide) 0
  apply (ht.strict_lower (by constructor <;> norm_num)).mpr
  refine ⟨fun i _ ↦ by rw [hc]; norm_num, 0, ?_, ?_⟩
  · exact mem_biUnion.mpr ⟨true, mem_filter.mpr ⟨mem_univ _, by rw [hc]; norm_num⟩, by decide⟩
  have h := hs.2.2.1.2 {0} (by decide) (cycle.src 0) (cycle.dst 0)
  exact cycle.linked_mono _ (by decide) h

-- At size four the intermediate magnitude two survives, so alignment alone
-- cannot classify the upper orthants of the checkerboard cut.
example : |Tilt.cutEnergy (fun _ ↦ 1) (cycle.cut {0, 2}) (fun i ↦ decide (i = 0))| = 2 := by
  rw [show cycle.cut {0, 2} = {0, 1, 2, 3} by decide]
  norm_num [Tilt.cutEnergy, Tilt.sign]

end Examples.Cuts

-- The two words share a site. Concatenation needs no disjoint-support assumption.
example {V E C : Type*} [Fintype V] [Fintype E] [CommRing C] [Fintype C]
    (G : Network V E) {v : E → ℝ} (hv : ∀ e, 0 ≤ v e)
    {χ : AddChar C ℂ} (hχ : χ.IsPrimitive) (x y z : V) (a : C) :
    let μ := G.potts v hv C
    let W := fun u w (σ : V → C) ↦ χ (σ u * a) * χ (σ w * -a)
    (μ.expect (W x y)).re * (μ.expect (W y z)).re ≤ (μ.expect (W x z)).re := by
  let marks := fun (u w : V) (b : Bool) ↦ if b = true then u else w
  let charges := fun b : Bool ↦ if b then a else -a
  have h := G.multipoint_product hv hχ (marks x y) charges (marks y z) charges
  unfold spinWord at h
  simp only [Fintype.prod_bool, marks, charges, ↓reduceIte, Bool.false_eq_true] at h
  have cancel (σ : V → C) : χ (σ y * -a) * χ (σ y * a) = 1 := by
    rw [← χ.map_add_eq_mul, mul_neg, neg_add_cancel, χ.map_zero_eq_one]
  simp_rw [mul_assoc, ← mul_assoc (χ (_ * -a)) (χ (_ * a)), cancel, one_mul] at h
  exact h

-- An uneven split can put all mirrored copies on one side. With three
-- s-marks the paired cost is -1. Omitting one makes the same numbers sum to zero.
example : FK.ReflectionBound (fun _ ↦ 0) (FK.bankCharges (-1) 1 1 1) 0
    (fun _ ↦ 1) (-1) := by
  refine FK.ReflectionBound.split (x := -2) (y := 0)
    (l := fun _ ↦ 2 * 1) (r := fun _ ↦ 2 * 0) (by intro; decide) (by norm_num)
    (.leaf (fun _ ↦ 1) ?_) (.leaf (fun _ ↦ 0) ?_)
  · norm_num [FK.bankCharges, Fin.sum_univ_succ]
  · simp

namespace Examples.Critical

open StatMech.RandomCurrent.Box Filter Topology

-- The observation point moves away from all six faces, but is never the center.
example :
    Tendsto (fun n : ℕ => magnetization criticalBeta
      (fun _ => ⟨n, by omega⟩ : Vertex (3*n + 2))) atTop (𝓝 0) := by
  rw [← critical_magnetization]
  refine tendsto_interior criticalBeta_pos.le (n := fun n => 3*n + 2)
    (fun n _ => ⟨n, by omega⟩) ?_
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  intro i
  exact ⟨hn, by omega⟩

-- A single-site cube has six exterior neighbors, including both signs of each axis.
example (β : ℝ) : field 1 β (center 0) = 6 * β := by
  norm_num [field, missing, center, Fin.sum_univ_succ, mul_comm]

end Examples.Critical

namespace Examples.Interfaces

open MeasureTheory PerturbedPartition CrossingRank

-- The two coupling signs on a single edge give the same information at every temperature.
example (β a : ℝ) :
    Tilt.mutualInformation twoSites β (fun _ ↦ a) (fun _ ↦ true) {false} =
    Tilt.mutualInformation twoSites β (fun _ ↦ a) (fun _ ↦ false) {false} := by
  exact Tilt.mutualInformation_gauge twoSites β (fun _ ↦ a) (fun _ ↦ false) id {false}

-- Forbid the all-plus string. The surviving strings can have unrelated offsets.
example (u : (Fin 2 → Bool) → ℝ) (μ : Fin 2 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h : ∀ i, μ i ≤ volume) :
    let S := Finset.univ.erase (fun _ : Fin 2 ↦ true)
    ∀ hS : S.Nonempty, (∫ J, partition 2 hS u J ∂Measure.pi μ) ≤ 9 / 4 := by
  intro S hS
  have hμ : ∀ i, μ i ≤ ENNReal.ofReal 1 • volume := by simpa using h
  convert integral_partition_le_of_le_volume (by norm_num : (0 : ℝ) < 2) hS u μ
    (by norm_num : (0 : ℝ) ≤ 1) hμ using 1
  norm_num

-- At unit error the zero tensor is admissible, even for a normalized point mass.
example : width (fun _ _ : Unit ↦ (1 : ℂ)) 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨0, 0, ?_, by simp, by simp⟩
  simp [crossingError]

end Examples.Interfaces

namespace Examples.Cubic

open StatMech.Cubic

-- Three colors in dimension one hundred, the corner of the range covered by the theorem.
example : 1 / 1000 ≤ order 100 3 (threshold 100 3) :=
  (discontinuous le_rfl le_rfl).jump

example : ¬ContinuousAt (order 100 3) (threshold 100 3) :=
  (discontinuous le_rfl le_rfl).not_continuousAt

end Examples.Cubic
