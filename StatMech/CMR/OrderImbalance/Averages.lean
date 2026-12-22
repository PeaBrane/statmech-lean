module

public import StatMech.CMR.Stationary
public import StatMech.CMR.TwoClusters
public import StatMech.Potts.Cubic.Defs

/-! Spatial averages of the overlap and of the two signs of infinite blue clusters in a periodic
limit. They are defined as conditional expectations on the translation-invariant events, and we
prove that they are the mean-square limits of the averages over cubes. -/
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Topology
namespace StatMech.CMR.OrderImbalance
open Canonical Torus

section Cubes

variable (d : ℕ)

theorem card_box (l : ℕ) : (Cubic.box d l).card = (2 * l + 1) ^ d := by
  rw [Cubic.box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem box_growing (hd : 0 < d) : Tendsto (fun n ↦ (Cubic.box d n).card) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
  rw [card_box]
  exact (show n ≤ 2 * n + 1 by omega).trans (Nat.le_self_pow hd.ne' _)

/-- The cube of side `2 l + 1` lies in the cube of side `2 (l + m) + 1` and in its translate. -/
private theorem box_subset (g : Fin d → ℤ) {m : ℕ} (hm : ∀ i, (g i).natAbs ≤ m) (l : ℕ) :
    Cubic.box d l ⊆ Cubic.box d (l + m) ∩ (Cubic.box d (l + m)).image (· + g) := by
  intro x hx
  rw [Cubic.mem_box] at hx
  refine mem_inter.mpr ⟨Cubic.mem_box.mpr fun i ↦ (hx i).trans (Nat.le_add_right _ _),
    mem_image.mpr ⟨x - g, Cubic.mem_box.mpr fun i ↦ ?_, sub_add_cancel x g⟩⟩
  have h1 := hx i
  have h2 := hm i
  rw [Pi.sub_apply]
  omega

/-- Cubes are Følner sets: the relative size of their boundary vanishes. -/
theorem box_foelner : Ergodic.IsFinsetFoelner (Cubic.box d) atTop where
  nonempty := .of_forall fun n ↦ ⟨0, Cubic.zero_mem_box d n⟩
  boundary g := by
    let m := ∑ i, (g i).natAbs
    have hm (i : Fin d) : (g i).natAbs ≤ m :=
      single_le_sum (f := fun i ↦ (g i).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    rw [← tendsto_add_atTop_iff_nat m]
    have ht : Tendsto (fun l : ℕ ↦ 2 * (1 - (1 - 2 * (m : ℝ) / (2 * ((l + m : ℕ) : ℝ) + 1)) ^ d))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ ↦ 2 * ((l + m : ℕ) : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ ((tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat m)).const_mul_atTop two_pos)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 2 * (m : ℝ))).div_atTop h1)).pow d).const_sub 1 |>.const_mul 2
    refine squeeze_zero (fun l ↦ ?_) (fun l ↦ ?_) ht
    · unfold Ergodic.boundaryRatio
      positivity
    let S := Cubic.box d (l + m)
    let T := S.image (· + g)
    have hT : T.card = S.card := card_image_of_injective _ (add_left_injective g)
    have h1 : (T \ S).card + (Cubic.box d l).card ≤ S.card := by
      rw [← hT, ← card_sdiff_add_card_inter T S, inter_comm]
      exact Nat.add_le_add_left (card_le_card (box_subset d g hm l)) _
    have h2 : (S \ T).card + (Cubic.box d l).card ≤ S.card := by
      rw [← card_sdiff_add_card_inter S T]
      exact Nat.add_le_add_left (card_le_card (box_subset d g hm l)) _
    have hS : (0 : ℝ) < S.card := by
      rw [card_box]
      positivity
    have h3 : (((T \ S).card : ℝ) + (S \ T).card) ≤ 2 * (S.card - (Cubic.box d l).card) := by
      have h1' : ((T \ S).card : ℝ) + (Cubic.box d l).card ≤ S.card := by exact_mod_cast h1
      have h2' : ((S \ T).card : ℝ) + (Cubic.box d l).card ≤ S.card := by exact_mod_cast h2
      linarith
    have hr : ((Cubic.box d l).card : ℝ) / S.card =
        (1 - 2 * (m : ℝ) / (2 * ((l + m : ℕ) : ℝ) + 1)) ^ d := by
      rw [card_box, card_box]
      push_cast
      rw [← div_pow]
      congr 1
      field_simp
      ring
    rw [← hr]
    change (S.card : ℝ)⁻¹ * (((T \ S).card : ℝ) + (S \ T).card) ≤ _
    rw [inv_mul_le_iff₀ hS]
    refine h3.trans (le_of_eq ?_)
    field_simp

end Cubes

variable {d : ℕ} {β : ℝ} {μ : ProbabilityMeasure (Config (Fin d → ℤ))}

/-- The overlap at `x` as a real sign: `1` where the two replicas agree and `-1` where they
differ. -/
def site (x : Fin d → ℤ) (ω : Config (Fin d → ℤ)) : ℝ := spin (q ω x)

/-- Sanity check for the sign convention. -/
theorem site_eq_one_iff (x : Fin d → ℤ) (ω : Config (Fin d → ℤ)) :
    site x ω = 1 ↔ q ω x = false := by
  cases h : q ω x <;> norm_num [site, h, spin, Tilt.sign]

/-- The configurations in which `x` lies in an infinite blue cluster with overlap label `s`.
The label is `false` where the replicas agree. -/
def blueSet (s : Bool) (x : Fin d → ℤ) : Set (Config (Fin d → ℤ)) :=
  {ω | q ω x = s ∧ BK.InfiniteAt (b ω) x}

/-- The events invariant under every lattice translation. -/
abbrev invariant (d : ℕ) : MeasurableSpace (Config (Fin d → ℤ)) :=
  Ergodic.invariantSigma (shift (V := Fin d → ℤ))

/-- The spatial average of the overlap. `tendsto_Q` identifies it with the limit over cubes. -/
def Q (μ : ProbabilityMeasure (Config (Fin d → ℤ))) : Config (Fin d → ℤ) → ℝ :=
  μ.val[site 0 | invariant d]

/-- The density of the sites in infinite blue clusters with overlap label `s`.
`tendsto_density` identifies it with the limit over cubes. -/
def density (μ : ProbabilityMeasure (Config (Fin d → ℤ))) (s : Bool) :
    Config (Fin d → ℤ) → ℝ :=
  μ.val[(blueSet s 0).indicator (fun _ ↦ (1 : ℝ)) | invariant d]

/-- The density of positive minus the density of negative infinite blue clusters. -/
def D (μ : ProbabilityMeasure (Config (Fin d → ℤ))) : Config (Fin d → ℤ) → ℝ :=
  density μ false - density μ true

theorem continuous_site (x : Fin d → ℤ) : Continuous (site x) :=
  (continuous_of_discreteTopology (f := spin)).comp ((continuous_apply x).comp continuous_fst)

theorem site_bound (x : Fin d → ℤ) (ω : Config (Fin d → ℤ)) : |site x ω| ≤ 1 := by
  cases h : q ω x <;> norm_num [site, h, spin, Tilt.sign]

theorem site_shift (x : Fin d → ℤ) : site x = site 0 ∘ shift x := by
  funext ω
  simp only [site, Function.comp_apply, q_shift, zero_add]

theorem measurable_blueSet (s : Bool) (x : Fin d → ℤ) : MeasurableSet (blueSet s x) :=
  (measurable_q x (measurableSet_singleton s)).inter
    (BK.measurable_infiniteAt (G := b) measurable_b x).setOf

theorem infiniteAt_shift (x : Fin d → ℤ) (ω : Config (Fin d → ℤ)) :
    BK.InfiniteAt (b (shift x ω)) 0 ↔ BK.InfiniteAt (b ω) x := by
  let e : b (shift x ω) ≃g b ω := ⟨Equiv.addRight x, (b_shift x ω _ _).symm⟩
  have hr (y z : Fin d → ℤ) :
      (b ω).Reachable (y + x) (z + x) ↔ (b (shift x ω)).Reachable y z :=
    SimpleGraph.Iso.reachable_iff (φ := e)
  have h : {y | (b ω).Reachable x y} = (· + x) '' {y | (b (shift x ω)).Reachable 0 y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, ← hr, zero_add]
    exact ⟨fun hy ↦ ⟨y - x, by rwa [sub_add_cancel], sub_add_cancel y x⟩,
      fun ⟨z, hz, he⟩ ↦ he ▸ hz⟩
  rw [BK.InfiniteAt, BK.InfiniteAt, h, Set.infinite_image_iff (add_left_injective x).injOn]

theorem blueSet_shift (s : Bool) (x : Fin d → ℤ) :
    (blueSet s x).indicator (fun _ ↦ (1 : ℝ)) =
      (blueSet s 0).indicator (fun _ ↦ (1 : ℝ)) ∘ shift x := by
  funext ω
  have h : shift x ω ∈ blueSet s 0 ↔ ω ∈ blueSet s x := by
    simp only [blueSet, Set.mem_ofPred_eq, q_shift, zero_add, infiniteAt_shift]
  by_cases hx : ω ∈ blueSet s x
  · simp [hx, h.mpr hx]
  · simp [hx, mt h.mp hx]

theorem shift_comp (g h : Fin d → ℤ) :
    shift h ∘ shift g = shift (V := Fin d → ℤ) (g + h) := by
  funext ω
  simp only [Function.comp_apply, shift, add_right_comm _ h g, add_assoc]

theorem shift_zero : shift (V := Fin d → ℤ) 0 = id := by
  funext ω
  simp [shift]

/-- The mean ergodic theorem along cubes in a periodic limit, for one bounded observable. -/
theorem tendsto_mean (h : PeriodicLimit d β μ) {u : Config (Fin d → ℤ) → ℝ} (hu : Measurable u)
    (hb : ∀ ω, |u ω| ≤ 1) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦
      spatialMean (fun x ↦ u ∘ shift x) (Cubic.box d n) ω - (μ.val[u | invariant d]) ω) 2 μ.val)
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ.val := μ.2
  have hs : ∀ g, MeasurePreserving (shift g) μ.val μ.val := h.stationary
  have hu2 : MemLp u 2 μ.val := MemLp.of_bound hu.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb ω)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    (Ergodic.tendsto_orbitAverage_condExp (box_foelner d) hs shift_comp shift_zero (hu2.toLp u))
  refine ht.congr fun n ↦ eLpNorm_congr_ae ?_
  have he : ∀ᵐ ω ∂μ.val, ∀ g ∈ Cubic.box d n,
      Ergodic.koopman hs g (hu2.toLp u) ω = u (shift g ω) := by
    rw [eventually_all_finset]
    exact fun g _ ↦ (Lp.coeFn_compMeasurePreserving (hu2.toLp u) (hs g)).trans
      ((hs g).quasiMeasurePreserving.ae_eq_comp hu2.coeFn_toLp)
  have ho := Ergodic.orbitAverage_apply (Ergodic.koopman hs) (Cubic.box d n) (hu2.toLp u)
  filter_upwards [he, Lp.coeFn_smul ((Cubic.box d n).card : ℝ)⁻¹
      (∑ g ∈ Cubic.box d n, Ergodic.koopman hs g (hu2.toLp u)),
    Lp.coeFn_fun_finsetSum (Cubic.box d n) (fun g ↦ Ergodic.koopman hs g (hu2.toLp u)),
    hu2.condExpL2_ae_eq_condExp (𝕜 := ℝ) (Ergodic.invariantSigma_le shift)] with ω h1 h2 h3 h4
  refine congrArg₂ (· - ·) ?_ h4
  rw [ho]
  refine h2.trans ?_
  rw [Pi.smul_apply, h3, smul_eq_mul, sum_congr rfl h1, spatialMean, div_eq_inv_mul]
  rfl

/-- In every periodic limit the overlap averaged over the cubes `[-n, n]^d` converges to `Q`
in mean square. No ergodicity is assumed, so `Q` can be random. -/
theorem tendsto_Q (h : PeriodicLimit d β μ) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ spatialMean site (Cubic.box d n) ω - Q μ ω) 2
      (μ : Measure (Config (Fin d → ℤ)))) atTop (𝓝 0) := by
  have ht := tendsto_mean h (continuous_site 0).measurable (site_bound 0)
  simp only [← site_shift] at ht
  exact ht

/-- In every periodic limit the fraction of sites of the cube `[-n, n]^d` in infinite blue
clusters with label `s` converges to `density μ s` in mean square. -/
theorem tendsto_density (h : PeriodicLimit d β μ) (s : Bool) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦
      spatialMean (fun x ↦ (blueSet s x).indicator fun _ ↦ (1 : ℝ)) (Cubic.box d n) ω -
        density μ s ω) 2 (μ : Measure (Config (Fin d → ℤ)))) atTop (𝓝 0) := by
  have ht := tendsto_mean h (measurable_const.indicator (measurable_blueSet s 0))
    (u := (blueSet s 0).indicator fun _ ↦ (1 : ℝ)) fun ω ↦ by
      by_cases hω : ω ∈ blueSet s 0 <;> simp [hω]
  simp only [← blueSet_shift] at ht
  exact ht

/-- Sanity check: the expected density is the probability used in `PeriodicLimit.percolation`. -/
theorem integral_density (μ : ProbabilityMeasure (Config (Fin d → ℤ))) (s : Bool) :
    ∫ ω, density μ s ω ∂μ =
      (μ : Measure (Config (Fin d → ℤ))).real {ω | q ω 0 = s ∧ BK.InfiniteAt (b ω) 0} := by
  have : IsProbabilityMeasure μ.val := μ.2
  refine (integral_condExp (Ergodic.invariantSigma_le _)).trans ?_
  rw [integral_indicator_const _ (measurable_blueSet s 0), smul_eq_mul, mul_one]
  rfl

/-- One subsequence of the cubes along which the averages of the overlap converge almost surely. -/
theorem exists_boxes (h : PeriodicLimit d β μ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ ω ∂μ.val, Tendsto (fun n ↦ spatialMean site (Cubic.box d (φ n)) ω) atTop
      (𝓝 (Q μ ω)) := by
  have : IsProbabilityMeasure μ.val := μ.2
  obtain ⟨φ, hφ, ht⟩ := Ergodic.exists_subseq_spatialMean_condExp (J := Unit) (box_foelner d)
    h.stationary shift_comp shift_zero (u := fun _ ↦ site 0) fun _ ↦
      MemLp.of_bound (continuous_site 0).measurable.aestronglyMeasurable 1
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using site_bound 0 ω)
  refine ⟨φ, hφ, ht.mono fun ω hω ↦ (hω ()).congr fun n ↦ ?_⟩
  exact congrArg (· / _) (sum_congr rfl fun g _ ↦ (congrFun (site_shift g) ω).symm)

end StatMech.CMR.OrderImbalance
