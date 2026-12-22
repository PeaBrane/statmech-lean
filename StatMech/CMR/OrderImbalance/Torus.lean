module

public import StatMech.CMR.Comparison
public import StatMech.CMR.OrderImbalance.Averages
public import StatMech.CMR.OrderImbalance.Model

/-! The periodic tori as an instance of the abstract comparison data `Periodic`. The disorder is a
uniform choice of signs on the torus edges, the star of a site has total strength `2 d β`, and
all finite-volume identities hold as soon as the torus contains the cluster shape, its neighbors
and the marked site without identifications. -/
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Topology
namespace StatMech.CMR.OrderImbalance
open Canonical Torus

variable {d : ℕ} {β : ℝ}

section Star

theorem proj_unit_ne (L : ℕ) (hL : 1 < L) (i : Fin d) : proj L (unit i) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  intro h
  have hi := congrFun h i
  simp [proj, unit] at hi

variable (L : ℕ) [NeZero L] (hL : 1 < L)

include hL

theorem no_loop (e : (volume d L).E) :
    ¬((volume d L).G.src e = (volume d L).π 0 ∧ (volume d L).G.dst e = (volume d L).π 0) := by
  obtain ⟨z, i⟩ := e
  change ¬(z = proj L 0 ∧ z + proj L (unit i) = proj L 0)
  rw [map_zero]
  rintro ⟨rfl, h⟩
  exact proj_unit_ne L hL i (by simpa using h)

/-- A torus of side at least two has exactly `2 d` edges between the origin and other sites. -/
theorem star_card : (univ.filter fun e : (volume d L).E ↦
    ¬((volume d L).G.src e = (volume d L).π 0 ↔ (volume d L).G.dst e = (volume d L).π 0)).card =
      2 * d := by
  let f : Bool × Fin d → (volume d L).E :=
    fun a ↦ (if a.1 then (0 : Fin d → ZMod L) else -proj L (unit a.2), a.2)
  have hf : Function.Injective f := by
    rintro ⟨a, i⟩ ⟨a', i'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change i = i' at h2
    subst h2
    have hn := proj_unit_ne L hL i
    cases a <;> cases a' <;> simp_all
  have he : (univ.filter fun e : (volume d L).E ↦
      ¬((volume d L).G.src e = (volume d L).π 0 ↔ (volume d L).G.dst e = (volume d L).π 0)) =
        univ.image f := by
    ext e
    rw [mem_filter, mem_image]
    simp only [mem_univ, true_and]
    obtain ⟨z, i⟩ := e
    have hn := proj_unit_ne L hL i
    change ¬(z = proj L 0 ↔ z + proj L (unit i) = proj L 0) ↔ _
    rw [map_zero]
    constructor
    · intro h
      by_cases hz : z = 0
      · exact ⟨(true, i), Prod.ext hz.symm rfl⟩
      · have hz' : z + proj L (unit i) = 0 := by tauto
        exact ⟨(false, i), Prod.ext (eq_neg_of_add_eq_zero_left hz').symm rfl⟩
    · rintro ⟨⟨a, j⟩, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change j = i at h2
      subst h2
      cases a
      · simp only [Bool.false_eq_true, ite_false] at h1
        subst h1
        simp [hn]
      · simp only [ite_true] at h1
        subst h1
        simp [hn]
  rw [he, card_image_of_injective _ hf]
  simp

end Star

/-- The sites that a torus must represent faithfully for the shape `A` and the mark `y`. -/
def window (A : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  insert y (insert 0 (A ∪ A.biUnion fun x ↦ (grid d).neighborFinset x))

private theorem subset_window (A : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : A ⊆ window A y :=
  fun _ h ↦ mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))

private theorem neighbor_window (A : Finset (Fin d → ℤ)) (y : Fin d → ℤ) :
    ∀ x ∈ A, ∀ z, (grid d).Adj x z → z ∈ window A y :=
  fun x hx _ h ↦ mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
    (mem_biUnion.mpr ⟨x, hx, (SimpleGraph.mem_neighborFinset _ _ _).mpr h⟩)))

variable (hβ : 0 ≤ β) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)

/-- A cluster sample without crossing edges. Its overlap expectation is zero. -/
def trivialSample : ClusterSample where
  vertices := 1
  internalEdges := 0
  cutEdges := 0
  states := 1
  region := ⟨⟨Fin.elim0, Fin.elim0⟩, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun _ ↦ 1, Fin.elim0⟩
  mark _ := false
  internal r := r.elim0
  crossing e := e.elim0
  nonneg _ := zero_le_one
  positive := ⟨0, zero_lt_one⟩

theorem trivialSample_overlap : trivialSample.overlap = 0 := by
  rw [ClusterSample.overlap, Region.overlap_eq]
  have h (F : Finset (Fin 0)) : ¬Odd F.card := by simp [Subsingleton.elim F ∅]
  simp [oddSum, trivialSample, h]

include hN in
/-- Every cluster integral on the tori is an average over signs of `ClusterSample` data. -/
theorem torus_regions (A : Finset (Fin d → ℤ)) (y : Fin d → ℤ) (hy : y ∉ A) :
    ∃ v : ℕ → Volume ClusterSample, (∀ n, (v n).integrable ClusterSample.overlap) ∧
      ∀ᶠ n in atTop, (v n).average ClusterSample.overlap =
        ∫ ω in blueShape 0 (fun x ↦ (grid d).neighborFinset x) blueBit A, site y ω * site 0 ω
          ∂(law (volume d (N n + 1)) (grid d) β hβ).val := by
  by_cases h0 : (0 : Fin d → ℤ) ∈ A
  · refine ⟨fun n ↦ signVolume fun η ↦ clusterSample (volume d (N n + 1)).G
      (A.image (volume d (N n + 1)).π) β η ((volume d (N n + 1)).π y) hβ
      (mem_image_of_mem _ h0), fun n ↦ signVolume_integrable _ _, ?_⟩
    filter_upwards [hN.eventually (eventually_faithful (window A y))] with n hn
    rw [signVolume_average]
    exact (shape_integral β hβ hn h0 (subset_window A y) (neighbor_window A y) hy
      (mem_insert_self _ _)).symm
  · refine ⟨fun _ ↦ signVolume (E := Fin 0) fun _ ↦ trivialSample,
      fun n ↦ signVolume_integrable _ _, .of_forall fun n ↦ ?_⟩
    have he : blueShape 0 (fun x ↦ (grid d).neighborFinset x) blueBit A = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ h0 ?_
      exact (Set.ext_iff.mp hω 0).mp .refl
    rw [signVolume_average, he]
    simp [trivialSample_overlap]

include hN in
/-- Every star integral on the tori is an average over signs of `StarSample` data. The strength of
the star is the constant `2 d β`. -/
theorem torus_stars (y : Fin d → ℤ) (hy : y ≠ 0) :
    ∃ v : ℕ → Volume StarSample, (∀ n, (v n).integrable StarSample.singleton) ∧
      (∀ᶠ n in atTop, (v n).average StarSample.singleton =
        ∫ ω in blueShape 0 (fun x ↦ (grid d).neighborFinset x) blueBit {0}, site y ω * site 0 ω
          ∂(law (volume d (N n + 1)) (grid d) β hβ).val) ∧
      ∀ M : ℝ, 0 < M → (∀ n, (v n).integrable fun S ↦ S.truncated M) ∧
        ∀ᶠ n in atTop, (v n).average (fun S ↦ S.truncated M) =
          ∫ ω in {_ω : Config (Fin d → ℤ) | 2 * d * β ≤ M}, site y ω * site 0 ω
            ∂(law (volume d (N n + 1)) (grid d) β hβ).val := by
  have hlarge : ∀ᶠ n in atTop, 1 < N n + 1 :=
    (hN.eventually (eventually_gt_atTop 0)).mono fun n hn ↦ by omega
  have hne {n} (hn : (volume d (N n + 1)).Faithful (grid d) (window {0} y)) :
      (volume d (N n + 1)).π y ≠ (volume d (N n + 1)).π 0 := fun h ↦
    hy (hn.inj (mem_insert_self _ _) (subset_window _ _ (mem_singleton_self _)) h)
  refine ⟨fun n ↦ signVolume fun η ↦ starSample (volume d (N n + 1)).G β η
    ((volume d (N n + 1)).π 0) ((volume d (N n + 1)).π y) hβ,
      fun n ↦ signVolume_integrable _ _, ?_, fun M _ ↦ ⟨fun n ↦ signVolume_integrable _ _, ?_⟩⟩
  · filter_upwards [hN.eventually (eventually_faithful (window {0} y)), hlarge] with n hn hL
    rw [signVolume_average]
    exact (star_integral β hβ hn (subset_window _ y) (neighbor_window _ y) hy
      (mem_insert_self _ _) (no_loop _ hL)).symm
  · filter_upwards [hN.eventually (eventually_faithful (window {0} y)), hlarge] with n hn hL
    rw [signVolume_average]
    have hs (η) : (starSample (volume d (N n + 1)).G β η ((volume d (N n + 1)).π 0)
        ((volume d (N n + 1)).π y) hβ).strength = 2 * d * β := by
      rw [starSample_strength, star_card _ hL]
      push_cast
      ring
    by_cases hM : 2 * d * β ≤ M
    · simp only [StarSample.truncated, hs, hM, ite_true, Set.ofPred_true, setIntegral_univ,
        starSample_pair _ β _ _ _ (no_loop _ hL) hβ (hne hn)]
      exact (pair_integral β hβ 0 y).symm
    · simp [StarSample.truncated, hs, hM]

variable {μ : ProbabilityMeasure (Config (Fin d → ℤ))} (hd : 0 < d)
  (hμ : Tendsto (fun n ↦ law (volume d (N n + 1)) (grid d) β hβ) atTop (𝓝 μ))

/-- The periodic tori satisfy the hypotheses of the abstract comparison. The boxes are a
subsequence of the cubes, chosen after the limit law. -/
def periodic : Periodic (Fin d → ℤ) (fun n ↦ law (volume d (N n + 1)) (grid d) β hβ) μ where
  weak := hμ
  root := 0
  inv := invariant d
  sub := Ergodic.invariantSigma_le _
  q := site
  continuous_q := continuous_site
  binary y ω := by cases h : q ω y <;> simp [site, h, spin, Tilt.sign]
  box n := Cubic.box d ((exists_boxes ⟨hβ, N, hN, hμ⟩).choose n)
  growing := (box_growing d hd).comp
    (exists_boxes ⟨hβ, N, hN, hμ⟩).choose_spec.1.tendsto_atTop
  spatial := (exists_boxes ⟨hβ, N, hN, hμ⟩).choose_spec.2
  adj x := (grid d).neighborFinset x
  blue := blueBit
  continuous_blue i j := by
    have hc (x y : Fin d → ℤ) : Continuous fun ω : Config (Fin d → ℤ) ↦ ω.2 x y :=
      (continuous_apply_apply x y).comp continuous_snd
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
      ((hc i j).prodMk (hc j i))
  g _ := 2 * d * β
  continuous_g := continuous_const
  regions := torus_regions hβ N hN
  stars := torus_stars hβ N hN

/-- Almost surely the origin is in one of the finite shapes exactly when its blue cluster is
finite. -/
theorem finiteSites_iff : ∀ᵐ ω ∂μ.val,
    ω ∈ (periodic hβ N hN hd hμ).selection.limit.finiteSites ↔ ¬BK.InfiniteAt (b ω) 0 := by
  have h : PeriodicLimit d β μ := ⟨hβ, N, hN, hμ⟩
  filter_upwards [h.toLocalLimit.some.ae_le] with ω hω
  change ω ∈ ⋃ A, blueShape 0 (fun x ↦ (grid d).neighborFinset x) blueBit A ↔ _
  simp only [Set.mem_iUnion, mem_blueShape hω, BK.InfiniteAt, Set.not_infinite]
  constructor
  · rintro ⟨A, hA⟩
    exact A.finite_toSet.subset fun y hy ↦ (hA y).mp hy
  · intro hf
    exact ⟨hf.toFinset, fun y ↦ by simp⟩

/-- The signed density of the abstract comparison is the difference of the two densities. -/
theorem periodic_D : (periodic hβ N hN hd hμ).selection.limit.D =ᵐ[μ.val] D μ := by
  let P := periodic hβ N hN hd hμ
  have hs (s : Bool) : P.selection.limit.density (spin s) =ᵐ[μ.val] density μ s := by
    refine condExp_congr_ae ?_
    filter_upwards [finiteSites_iff hβ N hN hd hμ] with ω hω
    have hm : ω ∈ P.selection.limit.sector (spin s) ↔ ω ∈ blueSet s 0 := by
      refine Iff.trans (and_congr ((not_congr hω).trans not_not) (?_ : _ ↔ q ω 0 = s)) and_comm
      change spin (q ω 0) = spin s ↔ _
      cases q ω 0 <;> cases s <;> norm_num [spin, Tilt.sign]
    by_cases hx : ω ∈ blueSet s 0
    · simp [hx, hm.mpr hx]
    · simp [hx, mt hm.mp hx]
  have h1 : spin false = 1 := by simp [spin, Tilt.sign]
  have h2 : spin true = -1 := by simp [spin, Tilt.sign]
  refine (P.selection.limit.D_eq_density_sub (P.binary 0)).trans ?_
  have h := (hs false).sub (hs true)
  rwa [h1, h2] at h

end StatMech.CMR.OrderImbalance
