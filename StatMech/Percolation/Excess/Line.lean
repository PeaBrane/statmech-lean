module

public import StatMech.Percolation.Excess.Box

/-!
# Boxes and the whole line

An interval of the line sees independent bits with the rates of the finite model. Every connection
on the line uses finitely many points, so probabilities on the line are limits of probabilities in
centered boxes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Vertex Pair Config Connected InfiniteAt Adj adj_symm)
namespace StatMech.Excess

variable {K : ℕ → ℝ≥0}

/-- The integer `z` as a vertex of the one-dimensional lattice. -/
def point (z : ℤ) : Vertex 1 := fun _ ↦ z

theorem point_injective : point.Injective := fun _ _ h ↦ congrFun h 0

theorem point_apply_zero (x : Vertex 1) : point (x 0) = x :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

/-- The pair `{a + i, a + l}` of integers. -/
def linePair (a : ℤ) (N : ℕ) (e : IntervalEdge N) : Pair 1 :=
  s(point (a + (e.1.1 : ℕ)), point (a + (e.1.2 : ℕ)))

theorem linePair_injective (a : ℤ) (N : ℕ) : (linePair a N).Injective := by
  rintro ⟨⟨i, l⟩, h⟩ ⟨⟨i', l'⟩, h'⟩ he
  have h : (i : ℕ) < l := h
  have h' : (i' : ℕ) < l' := h'
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₁ : a + (i : ℕ) = a + (i' : ℕ) := point_injective h₁
    have h₂ : a + (l : ℕ) = a + (l' : ℕ) := point_injective h₂
    exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
  · have h₁ : a + (i : ℕ) = a + (l' : ℕ) := point_injective h₁
    have h₂ : a + (l : ℕ) = a + (i' : ℕ) := point_injective h₂
    omega

/-- The bits of the pairs inside `{a, …, a + N - 1}`. -/
def see (a : ℤ) (N : ℕ) (ω : Config 1) (e : IntervalEdge N) : Bool := ω (linePair a N e)

theorem measurable_see (a : ℤ) (N : ℕ) : Measurable (see a N) := by
  unfold see
  fun_prop

/-- An interval of the line carries the finite law. -/
theorem lineLaw_map_see (K : ℕ → ℝ≥0) (a : ℤ) (N : ℕ) : (lineLaw K).map (see a N) =
    OAI.ProductCylinder.law fun e ↦ openProb (rate K N e) := by
  refine (law_map_comp (linePair_injective a N) _).trans ?_
  congr 1
  funext e
  have : (e.1.1 : ℕ) < e.1.2 := e.2
  rw [linePair, pairRate_mk, rate, separation]
  congr 2
  simp only [point]
  omega

/-- The probability on the line of an event inside an interval is a finite mean. -/
theorem lineLaw_see (K : ℕ → ℝ≥0) (a : ℤ) (N : ℕ) (P : (IntervalEdge N → Bool) → Prop) :
    (lineLaw K).real {ω | P (see a N ω)} =
      bitMean (fun e ↦ rate K N e) fun ω ↦ if P ω then 1 else 0 := by
  have hP : MeasurableSet {ω | P ω} := (Set.toFinite _).measurableSet
  rw [bitMean_eq_integral, ← lineLaw_map_see K a N]
  refine (map_measureReal_apply (measurable_see a N) hP).symm.trans ?_
  rw [← integral_indicator_one hP]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [Set.indicator]

/-- Links inside an interval are paths of open pairs that stay in it. -/
theorem linked_see_iff (a : ℤ) (N : ℕ) (ω : Config 1) (i l : Fin N) :
    (interval N).Linked (openBonds (see a N ω)) i l ↔ Relation.ReflTransGen
      (fun x y : Fin N ↦ Adj ω (point (a + (x : ℕ))) (point (a + (y : ℕ)))) i l := by
  have sym {x y : Fin N} (h : Relation.ReflTransGen
      (fun x y : Fin N ↦ Adj ω (point (a + (x : ℕ))) (point (a + (y : ℕ)))) x y) :
      Relation.ReflTransGen
        (fun x y : Fin N ↦ Adj ω (point (a + (x : ℕ))) (point (a + (y : ℕ)))) y x := by
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact .head (adj_symm hab) ih
  constructor
  · intro h
    have hr : Relation.EqvGen ((interval N).step (openBonds (see a N ω))) i l := Quotient.exact h
    clear h
    induction hr with
    | rel x y h =>
      obtain ⟨e, he, rfl, rfl⟩ := h
      refine .single ⟨fun h ↦ ?_, (mem_filter.mp he).2⟩
      have h₁ := point_injective h
      have h₂ : (e.1.1 : ℕ) < e.1.2 := e.2
      simp only [interval] at h₁
      omega
    | refl => exact .refl
    | symm _ _ _ ih => exact sym ih
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h
    induction h with
    | refl => rfl
    | @tail x y _ h ih =>
      refine Eq.trans ih ?_
      rcases lt_trichotomy x y with hxy | rfl | hxy
      · exact (interval N).edge_linked _ (e := ⟨(x, y), hxy⟩) (mem_filter.mpr ⟨mem_univ _, h.2⟩)
      · rfl
      · refine Eq.symm ((interval N).edge_linked _ (e := ⟨(y, x), hxy⟩)
          (mem_filter.mpr ⟨mem_univ _, ?_⟩))
        exact (adj_symm h).2

theorem connected_of_linked {a : ℤ} {N : ℕ} {ω : Config 1} {i l : Fin N}
    (h : (interval N).Linked (openBonds (see a N ω)) i l) :
    Connected ω (point (a + (i : ℕ))) (point (a + (l : ℕ))) :=
  ((linked_see_iff a N ω i l).mp h).lift (fun x : Fin N ↦ point (a + (x : ℕ))) fun _ _ h ↦ h

/-- The Poisson multigraph on an interval has the connections of percolation on the line: for
every kernel, the probability that `i` and `l` are linked in it equals the `lineLaw K` probability
that they are linked by open pairs inside `{0, …, N - 1}`. -/
theorem linkProb_interval_eq_lineLaw (K : ℕ → ℝ≥0) (N : ℕ) (i l : Fin N) :
    linkProb (interval N) (rate K N) i l =
      (lineLaw K).real {ω | Relation.ReflTransGen (fun x y : Fin N ↦
        Peapods.LongRange.Adj ω (fun _ ↦ (x : ℤ)) (fun _ ↦ (y : ℤ))) i l} := by
  rw [linkProb_eq, ← lineLaw_see K 0 N fun ω ↦ (interval N).Linked (openBonds ω) i l]
  simp only [linked_see_iff, zero_add]
  rfl

/-! ### Centered boxes exhaust the line -/

/-- The bits of the pairs inside `{-R, …, R}`. -/
def seeBox (R : ℕ) (ω : Config 1) : IntervalEdge (2 * R + 1) → Bool := see (-R) (2 * R + 1) ω

theorem pull_seeBox {R R' : ℕ} (h : R ≤ R') (h' : R' - R + (2 * R + 1) ≤ 2 * R' + 1)
    (ω : Config 1) : pull (R' - R) h' (seeBox R' ω) = seeBox R ω := by
  funext e
  have shifted (i : ℕ) : -(R' : ℤ) + ((i + (R' - R) : ℕ) : ℤ) = -(R : ℤ) + (i : ℤ) := by omega
  exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (shifted _) (shifted _))

/-- A point connected to `0` is linked to the center of every large box. -/
theorem linked_of_connected {ω : Config 1} {y : Vertex 1} (h : Connected ω 0 y) :
    ∃ R₀, ∀ R ≥ R₀, ∃ i : Fin (2 * R + 1), ((i : ℕ) : ℤ) = y 0 + R ∧
      (interval (2 * R + 1)).Linked (openBonds (seeBox R ω)) (center R) i := by
  induction h with
  | refl => exact ⟨0, fun R _ ↦ ⟨center R, by simp [center], rfl⟩⟩
  | @tail b c _ hbc ih =>
    obtain ⟨R₀, h⟩ := ih
    refine ⟨max R₀ (c 0).natAbs, fun R hR ↦ ?_⟩
    obtain ⟨i, hi, hl⟩ := h R ((le_max_left _ _).trans hR)
    have hc := (le_max_right _ _).trans hR
    refine ⟨⟨(c 0 + R).toNat, by omega⟩, by simp only; omega, Eq.trans hl ?_⟩
    refine (linked_see_iff _ _ ω _ _).mpr (.single ?_)
    have h₁ : (-R : ℤ) + (i : ℕ) = b 0 := by omega
    have h₂ : (-R : ℤ) + ((c 0 + R).toNat : ℕ) = c 0 := by omega
    rw [h₁, h₂, point_apply_zero, point_apply_zero]
    exact hbc

theorem connected_of_linked_center {R : ℕ} {ω : Config 1} {i : Fin (2 * R + 1)}
    (h : (interval (2 * R + 1)).Linked (openBonds (seeBox R ω)) (center R) i) :
    Connected ω 0 (point (-R + (i : ℕ))) := by
  have := connected_of_linked h
  rwa [show (-R : ℤ) + ((center R : Fin _) : ℕ) = 0 by simp [center]] at this

/-! ### Cluster sizes -/

/-- The indicator of sizes at least `M`. -/
def large (M : ℕ) (n : ℕ) : ℝ := if M ≤ n then 1 else 0

theorem large_mono (M : ℕ) : Monotone (large M) := by
  intro m n h
  unfold large
  split_ifs with h₁ h₂
  exacts [le_rfl, (h₂ (h₁.trans h)).elim, zero_le_one, le_rfl]

theorem large_le_one (M n : ℕ) : large M n ≤ 1 := by
  unfold large; split_ifs <;> norm_num

/-- The event that the cluster of `0` has at least `M` points. -/
def LargeAt (M : ℕ) : Set (Config 1) :=
  {ω | ∃ T : Finset (Vertex 1), T.card = M ∧ ∀ y ∈ T, Connected ω 0 y}

theorem largeAt_eq_iUnion (M : ℕ) : LargeAt M =
    ⋃ R, {ω | M ≤ size (interval (2 * R + 1)) (openBonds (seeBox R ω)) (center R)} := by
  ext ω
  simp only [LargeAt, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨T, rfl, hT⟩
    choose! R₀ hR₀ using fun y (hy : y ∈ T) ↦ linked_of_connected (hT y hy)
    refine ⟨T.sup R₀, ?_⟩
    choose! i hi hl using fun y (hy : y ∈ T) ↦ hR₀ y hy (T.sup R₀) (le_sup hy)
    refine card_le_card_of_injOn i (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, hl y hy⟩)
      fun y hy z hz hyz ↦ ?_
    have h₁ := hi y hy
    have h₂ := hi z hz
    rw [hyz] at h₁
    rw [← point_apply_zero y, ← point_apply_zero z]
    congr 1
    omega
  · rintro ⟨R, hR⟩
    obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hR
    have hinj : (fun i : Fin (2 * R + 1) ↦ point (-R + (i : ℕ))).Injective := fun i j h ↦
      Fin.ext (by have := point_injective h; omega)
    refine ⟨S.image fun i : Fin (2 * R + 1) ↦ point (-R + (i : ℕ)),
      card_image_of_injective _ hinj, fun y hy ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact connected_of_linked_center (mem_filter.mp (hS hi)).2

/-- Increasing events in centered boxes have probabilities that converge to that of their union. -/
theorem tendsto_box_union (K : ℕ → ℝ≥0) (P : (R : ℕ) → (IntervalEdge (2 * R + 1) → Bool) → Prop)
    (hP : Monotone fun R ↦ {ω : Config 1 | P R (seeBox R ω)}) :
    Tendsto (fun R ↦ bitMean (fun e ↦ rate K (2 * R + 1) e) fun ω ↦ if P R ω then 1 else 0) atTop
      (𝓝 ((lineLaw K).real (⋃ R, {ω | P R (seeBox R ω)}))) := by
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := lineLaw K) hP)).congr fun R ↦ ?_
  exact lineLaw_see K (-R) (2 * R + 1) (P R)

/-- `P_K(|C| ≥ M)` for the cluster `C` of `0` on the line is the limit over boxes. -/
theorem lineLaw_largeAt (K : ℕ → ℝ≥0) (M : ℕ) :
    (lineLaw K).real (LargeAt M) = clusterMean K (large M) := by
  rw [largeAt_eq_iUnion]
  have hm : Monotone fun R ↦ {ω : Config 1 |
      M ≤ size (interval (2 * R + 1)) (openBonds (seeBox R ω)) (center R)} := fun R R' h ω hω ↦ ?_
  · refine tendsto_nhds_unique (tendsto_box_union K (fun R ω ↦
      M ≤ size (interval (2 * R + 1)) (openBonds ω) (center R)) hm)
      ((tendsto_boxMean (large_mono M) (large_le_one M)).congr fun R ↦ ?_)
    unfold boxMean siteMean large
    congr 1
    funext ω
    split_ifs <;> rfl
  have h' : R' - R + (2 * R + 1) ≤ 2 * R' + 1 := by omega
  have hs := size_pull (R' - R) h' (seeBox R' ω) (center R)
  rw [pull_seeBox h h'] at hs
  have hc : shift (R' - R) h' (center R) = center R' := Fin.ext (Nat.add_sub_cancel' h)
  rw [hc] at hs
  exact le_trans hω hs

theorem measurableSet_largeAt (M : ℕ) : MeasurableSet (LargeAt M) := by
  rw [largeAt_eq_iUnion]
  exact .iUnion fun R ↦ measurable_see (-R) (2 * R + 1) (Set.toFinite
    {ω | M ≤ size (interval (2 * R + 1)) (openBonds ω) (center R)}).measurableSet

theorem largeAt_antitone : Antitone LargeAt := by
  rintro M M' h ω ⟨T, rfl, hT⟩
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
  exact ⟨S, hc, fun y hy ↦ hT y (hS hy)⟩

theorem infiniteAt_eq_iInter : InfiniteAt (0 : Vertex 1) = ⋂ M, LargeAt M := by
  ext ω
  rw [Set.mem_iInter]
  constructor
  · intro h M
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq h M
    exact ⟨T, hc, fun y hy ↦ hT hy⟩
  · intro h hf
    obtain ⟨T, hc, hT⟩ := h (hf.toFinset.card + 1)
    have := card_le_card (s := T) (t := hf.toFinset) fun y hy ↦ hf.mem_toFinset.mpr (hT y hy)
    omega

/-- `θ_K` is the limit as `M → ∞` of the box limits of `P(|C| ≥ M)`. -/
theorem tendsto_large (K : ℕ → ℝ≥0) :
    Tendsto (fun M ↦ clusterMean K (large M)) atTop (𝓝 (theta K)) := by
  rw [theta, infiniteAt_eq_iInter]
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (μ := lineLaw K)
      (fun M ↦ (measurableSet_largeAt M).nullMeasurableSet) largeAt_antitone
      ⟨0, measure_ne_top _ _⟩)).congr fun M ↦ ?_
  exact lineLaw_largeAt K M

theorem theta_le_large (K : ℕ → ℝ≥0) (M : ℕ) : theta K ≤ clusterMean K (large M) := by
  rw [← lineLaw_largeAt, theta, infiniteAt_eq_iInter]
  exact measureReal_mono (Set.iInter_subset _ M)

theorem theta_nonneg (K : ℕ → ℝ≥0) : 0 ≤ theta K := measureReal_nonneg

theorem theta_le_one (K : ℕ → ℝ≥0) : theta K ≤ 1 := measureReal_le_one

end StatMech.Excess
