module

public import StatMech.Percolation.CriticalDensity.ThresholdBlocks
public import StatMech.Percolation.CriticalDensity.ThresholdLayers

/-!
# Renormalization at the threshold

The line is cut into blocks `{i L, …, i L + L - 1}`. A block is dense when one internal cluster
fills all of its `m` cells at density `t`. In every dense block one such cluster is chosen. Given
the configuration inside the blocks, the chosen clusters are joined by open pairs independently for
different pairs of blocks, so the dense blocks form a site-bond percolation on `ℤ`. If dense blocks
are likely enough, this percolation has an infinite cluster, and so does the original one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
open OAI.ProductCylinder (law)
open Peapods.LongRange (Vertex Pair Config Connected InfiniteAt Adj)
namespace StatMech.Excess.ThresholdRenorm

open ThresholdBlocks ThresholdLayers

variable {K : ℕ → ℝ≥0} {L m : ℕ} {t : ℝ} {w η : Config 1} {i j : ℤ}

/-! ### Dense blocks and their chosen clusters -/

/-- One cluster of the bits `ξ` of a block fills all `m` cells at density `t`. -/
def Dense (L m : ℕ) (t : ℝ) (ξ : IntervalEdge L → Bool) : Prop :=
  ∃ x : Fin L, Filled m t (univ.filter fun y ↦ (interval L).Linked (openBonds ξ) x y)

theorem dense_see_zero (ω : Config 1) :
    Dense L m t (see 0 L ω) ↔ ∃ x : Fin L, ∀ u < m, Fills L m t ω x u := Iff.rfl

/-- One cluster that fills all cells of a dense block, and the empty set for other blocks. -/
def chosen (L m : ℕ) (t : ℝ) (ξ : IntervalEdge L → Bool) : Finset (Fin L) :=
  if h : Dense L m t ξ then
    univ.filter fun y ↦ (interval L).Linked (openBonds ξ) h.choose y else ∅

variable {ξ : IntervalEdge L → Bool}

theorem filled_chosen (h : Dense L m t ξ) : Filled m t (chosen L m t ξ) := by
  rw [chosen, dite_eq_left h]
  exact h.choose_spec

theorem chosen_nonempty (h : Dense L m t ξ) : (chosen L m t ξ).Nonempty := by
  rw [chosen, dite_eq_left h]
  exact ⟨h.choose, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem linked_of_mem_chosen {x y : Fin L} (hx : x ∈ chosen L m t ξ) (hy : y ∈ chosen L m t ξ) :
    (interval L).Linked (openBonds ξ) x y := by
  by_cases h : Dense L m t ξ
  · rw [chosen, dite_eq_left h] at hx hy
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  · rw [chosen, dite_eq_right h] at hx
    exact absurd hx (notMem_empty x)

/-! ### Blocks of the line -/

/-- The point `x` of block `i`. -/
def site (L : ℕ) (i : ℤ) (x : Fin L) : Vertex 1 := point (i * L + (x : ℕ))

/-- The block that contains a point. -/
def blockOf (L : ℕ) (v : Vertex 1) : ℤ := v 0 / L

@[simp] theorem blockOf_site (i : ℤ) (x : Fin L) : blockOf L (site L i x) = i := by
  have hx := x.isLt
  have hL : (0 : ℤ) < L := by omega
  change (i * L + (x : ℕ)) / (L : ℤ) = i
  rw [add_comm, Int.add_mul_ediv_right _ _ hL.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

theorem site_injective (i : ℤ) : (site L i).Injective := fun x y h ↦ by
  have h := point_injective h
  exact Fin.ext (by omega)

/-- The pairs inside blocks. -/
def inside (L : ℕ) : Set (Pair 1) := {e | (e.map (blockOf L)).IsDiag}

theorem map_linePair (i : ℤ) (e : IntervalEdge L) :
    (linePair (i * L) L e).map (blockOf L) = s(i, i) := by
  change s(blockOf L (site L i e.1.1), blockOf L (site L i e.1.2)) = _
  simp

theorem see_splice (i : ℤ) (w η : Config 1) :
    see (i * L) L (splice (inside L) (w, η)) = see (i * L) L w := by
  funext e
  have : linePair (i * L) L e ∈ inside L := by
    change ((linePair (i * L) L e).map (blockOf L)).IsDiag
    rw [map_linePair]
    simp
  simp [see, splice, this]

/-- The event that block `i` is dense. -/
def good (L m : ℕ) (t : ℝ) (i : ℤ) : Set (Config 1) := {w | Dense L m t (see (i * L) L w)}

theorem measurableSet_good (i : ℤ) : MeasurableSet (good L m t i) :=
  measurable_see (i * L) L (Set.toFinite {ξ | Dense L m t ξ}).measurableSet

theorem lineLaw_good (K : ℕ → ℝ≥0) (i : ℤ) : (lineLaw K).real (good L m t i) =
    (lineLaw K).real {ω | ∃ x : Fin L, ∀ u < m, Fills L m t ω x u} :=
  (lineLaw_see K (i * L) L (Dense L m t)).trans (lineLaw_see K 0 L (Dense L m t)).symm

/-- Different blocks are dense independently. -/
theorem iIndepSet_good (K : ℕ → ℝ≥0) : iIndepSet (good L m t) (lineLaw K) := by
  let T : ℤ → Set (Pair 1) := fun i ↦ {e | e.map (blockOf L) = s(i, i)}
  have hT : Pairwise (Function.onFun Disjoint T) := fun i j hij ↦
    Set.disjoint_left.mpr fun e hi hj ↦ hij (by
      have : s(i, i) = s(j, j) := hi.symm.trans hj
      simpa using this)
  have h := iIndepFun_restrict (fun e ↦ openProb (pairRate K e)) hT
  let g (i : ℤ) (ξ : T i → Bool) (e : IntervalEdge L) : Bool :=
    ξ ⟨linePair (i * L) L e, map_linePair i e⟩
  have hg (i : ℤ) : Measurable (g i) := by
    unfold g
    fun_prop
  rw [iIndepSet_iff_meas_biInter measurableSet_good]
  intro s
  exact h.measure_inter_preimage_eq_mul s (sets := fun i ↦ g i ⁻¹' {ξ | Dense L m t ξ})
    fun i _ ↦ hg i (Set.toFinite {ξ | Dense L m t ξ}).measurableSet

/-! ### Pairs between chosen clusters -/

/-- The pairs between the chosen clusters of the two blocks in `f`. -/
def cross (L m : ℕ) (t : ℝ) (w : Config 1) (f : Sym2 ℤ) : Set (Pair 1) :=
  {e | e.map (blockOf L) = f ∧
    ∀ v ∈ e, ∃ i, ∃ x ∈ chosen L m t (see (i * L) L w), v = site L i x}

/-- The event that some pair between the chosen clusters of the two blocks in `f` is open. -/
def bridge (L m : ℕ) (t : ℝ) (w : Config 1) (f : Sym2 ℤ) : Set (Config 1) :=
  {η | ∃ e ∈ cross L m t w f, η e = true}

theorem measurableSet_bridge (w : Config 1) (f : Sym2 ℤ) : MeasurableSet (bridge L m t w f) := by
  have : bridge L m t w f = ⋃ e ∈ cross L m t w f, {η | η e = true} := by
    ext η
    simp [bridge]
  rw [this]
  exact .biUnion (Set.to_countable _) fun e _ ↦
    measurableSet_eq_fun (measurable_pi_apply e) measurable_const

/-- The probability that the chosen clusters of the two blocks in `f` are joined by an open pair,
given the configuration `w` inside blocks. -/
def joinProb (K : ℕ → ℝ≥0) (L m : ℕ) (t : ℝ) (w : Config 1) (f : Sym2 ℤ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(lineLaw K).real (bridge L m t w f), measureReal_nonneg, measureReal_le_one⟩

/-- Different pairs of chosen clusters are joined independently. -/
theorem map_bridge (K : ℕ → ℝ≥0) (w : Config 1) :
    (lineLaw K).map (fun η f ↦ decide (η ∈ bridge L m t w f)) = law (joinProb K L m t w) := by
  refine map_decide (measurableSet_bridge w) ?_
  have hT : Pairwise (Function.onFun Disjoint (cross L m t w)) := fun f f' hf ↦
    Set.disjoint_left.mpr fun e h h' ↦ hf (h.1.symm.trans h'.1)
  have h := iIndepFun_restrict (fun e ↦ openProb (pairRate K e)) hT
  have hg (f : Sym2 ℤ) :
      Measurable fun ξ : cross L m t w f → Bool ↦ decide (∃ k, ξ k = true) := by
    refine measurable_to_bool ?_
    have : (fun ξ : cross L m t w f → Bool ↦ decide (∃ k, ξ k = true)) ⁻¹' {true} =
        ⋃ k, {ξ | ξ k = true} := by
      ext ξ
      simp
    rw [this]
    exact .iUnion fun k ↦ measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have hcomp : (fun (f : Sym2 ℤ) (η : Config 1) ↦ decide (η ∈ bridge L m t w f)) =
      fun f ↦ (fun ξ : cross L m t w f → Bool ↦ decide (∃ k, ξ k = true)) ∘
        fun η (k : cross L m t w f) ↦ η k := by
    funext f η
    refine decide_eq_decide.mpr ?_
    simp [bridge]
  rw [hcomp]
  exact h.comp _ hg

/-- The chosen clusters of two blocks are joined with probability at least `1 - exp (-S)`, where
`S` is the total rate between them. -/
theorem le_joinProb (K : ℕ → ℝ≥0) (w : Config 1) (hij : i ≠ j) :
    1 - Real.exp (-between K L i j (chosen L m t (see (i * L) L w))
      (chosen L m t (see (j * L) L w))) ≤ joinProb K L m t w s(i, j) := by
  set C := chosen L m t (see (i * L) L w)
  set C' := chosen L m t (see (j * L) L w)
  let f : Fin L × Fin L → Pair 1 := fun p ↦ s(site L i p.1, site L j p.2)
  have hf : f.Injective := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (site_injective i h1) (site_injective j h2)
    · have := congrArg (blockOf L) h1
      simp only [blockOf_site] at this
      exact absurd this hij
  have hsub : {η : Config 1 | ∃ e ∈ (C ×ˢ C').image f, η e = true} ⊆ bridge L m t w s(i, j) := by
    rintro η ⟨e, he, hη⟩
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    refine ⟨_, ⟨by simp [f], fun v hv ↦ ?_⟩, hη⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    exacts [⟨i, x, hx, rfl⟩, ⟨j, y, hy, rfl⟩]
  refine le_trans (le_of_eq ?_) (measureReal_mono hsub)
  unfold lineLaw
  rw [law_exists, prod_image hf.injOn, between, ← sum_product', ← sum_neg_distrib, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun p _ ↦ ?_
  simp [f, openProb, Bond.activation, site, point]

/-! ### From blocks to points -/

theorem connected_in_block {x y : Fin L} (hx : x ∈ chosen L m t (see (i * L) L w))
    (hy : y ∈ chosen L m t (see (i * L) L w)) :
    Connected (splice (inside L) (w, η)) (site L i x) (site L i y) := by
  refine connected_of_linked ?_
  rw [see_splice]
  exact linked_of_mem_chosen hx hy

/-- Dense blocks joined through chosen clusters lie in one cluster of the line. -/
theorem connected_of_cluster {x : Fin L} (hx : x ∈ chosen L m t (see ((0 : ℤ) * L) L w))
    (h : Relation.ReflTransGen (SiteBond.Adj (fun i ↦ decide (w ∈ good L m t i))
      fun f ↦ decide (η ∈ bridge L m t w f)) 0 i) :
    ∀ y ∈ chosen L m t (see (i * L) L w),
      Connected (splice (inside L) (w, η)) (site L 0 x) (site L i y) := by
  induction h with
  | refl => exact fun y hy ↦ connected_in_block hx hy
  | @tail i j _ hij ih =>
    intro y hy
    obtain ⟨hne, -, -, hb⟩ := hij
    obtain ⟨e, ⟨he, hv⟩, hη⟩ := of_decide_eq_true hb
    have hout : e ∉ inside L := by
      change ¬ (e.map (blockOf L)).IsDiag
      rw [he]
      simpa using hne
    have hopen : splice (inside L) (w, η) e = true := by simpa [splice, hout] using hη
    obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ : ∃ x₁ ∈ chosen L m t (see (i * L) L w),
        ∃ x₂ ∈ chosen L m t (see (j * L) L w), e = s(site L i x₁, site L j x₂) := by
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨i₁, x₁, hx₁, rfl⟩ := hv u (by simp)
        obtain ⟨i₂, x₂, hx₂, rfl⟩ := hv v (by simp)
        simp only [Sym2.map_mk, blockOf_site] at he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        · exact ⟨x₂, hx₂, x₁, hx₁, Sym2.eq_swap⟩
    subst h12
    have hadj : Adj (splice (inside L) (w, η)) (site L i x₁) (site L j x₂) :=
      ⟨fun h ↦ hne (by simpa using congrArg (blockOf L) h), hopen⟩
    exact ((ih x₁ hx₁).tail hadj).trans (connected_in_block hx₂ hy)

/-- An infinite cluster of dense blocks gives an infinite cluster of points that starts in block
`0`. -/
theorem infiniteAt_of_cluster (h : (SiteBond.cluster (fun i ↦ decide (w ∈ good L m t i))
      (fun f ↦ decide (η ∈ bridge L m t w f)) 0).Infinite) :
    splice (inside L) (w, η) ∈ ⋃ x : Fin L, InfiniteAt (site L 0 x) := by
  have h0 : w ∈ good L m t 0 := by
    by_contra h0
    rw [SiteBond.cluster_of_absent (by simpa using h0)] at h
    exact h (Set.finite_singleton 0)
  obtain ⟨x, hx⟩ := chosen_nonempty h0
  refine Set.mem_iUnion.mpr ⟨x, Set.Infinite.of_image (blockOf L) (h.mono fun i hi ↦ ?_)⟩
  have hd : w ∈ good L m t i := by
    rcases Relation.ReflTransGen.cases_tail hi with rfl | ⟨j, -, hj⟩
    exacts [h0, of_decide_eq_true hj.2.2.1]
  obtain ⟨y, hy⟩ := chosen_nonempty hd
  exact ⟨site L i y, connected_of_cluster hx hi y hy, blockOf_site i y⟩

end ThresholdRenorm

open ThresholdBlocks ThresholdLayers ThresholdRenorm

/-- **Renormalization at the threshold.** For every `a > 1` there are `pstar < 1` and `m₀` with the
following property. Let `K d ≥ b / d ^ 2` for `d ≥ n₀`, and let `b t ^ 2 ≥ a`. Cut
`{0, …, L - 1}` into `m ≥ m₀` cells of equal length at least `n₀`. If with probability at least
`pstar` one internal cluster fills all the cells at density `t`, then the infinite cluster has
positive density. -/
theorem theta_pos_of_dense_block {a : ℝ} (ha : 1 < a) : ∃ (pstar : ℝ) (m₀ : ℕ), pstar < 1 ∧
    ∀ (K : ℕ → ℝ≥0) (L m n₀ : ℕ) (b t : ℝ), m₀ ≤ m → 0 < m → m ∣ L → 0 < L → n₀ * m ≤ L →
      0 ≤ t → a ≤ b * t ^ 2 → (∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) →
      pstar ≤ (lineLaw K).real {ω | ∃ x : Fin L, ∀ u < m, Fills L m t ω x u} →
      0 < theta K := by
  obtain ⟨pstar, D, h1, h⟩ :=
    SiteBond.exists_infinite_cluster_of_environment ha (ε := 1 / 2) (by norm_num)
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨m₀, hm₀⟩ := exists_le_ladder ha0 D
  refine ⟨pstar, m₀, h1, fun K L m n₀ b t hm hm0 hmL hL hn ht hab hK hp ↦ ?_⟩
  have hnL : n₀ ≤ L := (Nat.le_mul_of_pos_right n₀ hm0).trans hn
  have key := h (Config 1) (lineLaw K) (good L m t) (joinProb K L m t) measurableSet_good
    (iIndepSet_good K) (fun i ↦ by rwa [lineLaw_good K i])
    (fun w i j hi hj hij ↦ by
      refine le_trans ?_ (le_joinProb K w fun h ↦ by simp [h] at hij)
      have h2 := (hm₀ m hm).trans (le_between_of_neighbors ha0 ht hab hK hL hm0 hmL hn
        (filled_chosen hi) (filled_chosen hj) hij)
      gcongr)
    (fun w i j hi hj hij ↦ by
      refine le_trans ?_ (le_joinProb K w fun h ↦ by simp [h] at hij)
      have h2 := le_between_of_two_le ha0 ht hab hK hL hm0 hnL
        (filled_chosen hi) (filled_chosen hj) hij
      rw [neg_div]
      gcongr) 0
  set A : Set (Config 1) := ⋃ x : Fin L, InfiniteAt (site L 0 x)
  have hA : MeasurableSet A :=
    .iUnion fun x ↦ Peapods.LongRange.measurableSet_infiniteAt (site L 0 x)
  have hle : ENNReal.ofReal (1 - 1 / 2) ≤ lineLaw K A := by
    have hs := measurable_splice (inside L)
    have hprod : lineLaw K A =
        ∫⁻ w, lineLaw K {η | splice (inside L) (w, η) ∈ A} ∂lineLaw K := by
      conv_lhs => rw [lineLaw, ← map_splice (inside L), Measure.map_apply hs hA]
      exact Measure.prod_apply (hs hA)
    rw [hprod]
    refine key.trans (lintegral_mono fun w ↦ ?_)
    rw [← map_bridge, Measure.map_apply (Measurable.of_eval fun f ↦ measurable_to_bool ?_)
      (SiteBond.measurableSet_infinite_section _ 0)]
    · exact measure_mono fun η hη ↦ infiniteAt_of_cluster hη
    · have : (fun η ↦ decide (η ∈ bridge L m t w f)) ⁻¹' {true} = bridge L m t w f := by
        ext η
        simp
      rw [this]
      exact measurableSet_bridge w f
  refine (theta_nonneg K).lt_of_ne fun h0 ↦ ?_
  have hz : lineLaw K A = 0 := measure_iUnion_null fun x ↦ by
    have := lineLaw_infiniteAt K (site L 0 x)
    rwa [← h0, measureReal_eq_zero_iff] at this
  rw [hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  norm_num at hle

end StatMech.Excess
