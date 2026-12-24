module

public import StatMech.CMR.Coalescence.Boxes
public import StatMech.CMR.Coalescence.Uniqueness
public import StatMech.Percolation.HalfSpace.Core
public import StatMech.Percolation.HalfSpace.Opening

/-!
# At most one infinite cluster in a layered graph

Percolation on a layered graph on `ℤ^k × Y`, `k ≥ 1`, whose law is invariant under horizontal
translations. Every edge can be open whatever happens elsewhere, uniformly for the horizontal edges
at the heights in infinitely many disjoint cuts of bounded size. Then there is almost surely at most
one infinite cluster. The same holds for the clusters of one colour of a random colouring of the
sites. The half-space `ℤ^k × ℕ` and the full space `ℤ^k × ℤ` are special cases.
-/

@[expose] public section
noncomputable section
open Finset Function SimpleGraph MeasureTheory StatMech.CMR.BK Filter
open scoped ENNReal

namespace StatMech.HalfSpace

variable {k : ℕ} {Y : Type*}

/-- A finite set can be moved away from another one by a horizontal translation. -/
theorem exists_slide_notMem (hk : 0 < k) (A B : Finset ((Fin k → ℤ) × Y)) :
    ∃ v : Fin k → ℤ, ∀ x ∈ A, slide v x ∉ B := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Infinite (Fin k → ℤ) := Pi.infinite_of_right
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ((A ×ˢ B).image fun p ↦ p.2.1 - p.1.1)
  refine ⟨v, fun x hx hB ↦ hv (mem_image.mpr ⟨(x, slide v x), mem_product.mpr ⟨hx, hB⟩, ?_⟩)⟩
  simp

/-! ## Labels -/

section Labels

variable {ι K : Type*} [DecidableEq Y] {H : SimpleGraph ((Fin k → ℤ) × Y)}
  {ends : ι → Finset ((Fin k → ℤ) × Y)} {a : K} {σ : (Fin k → ℤ) → ι ≃ ι}

/-- A horizontal translation of the labels is a translation of the graph. -/
theorem labelGraph_translate (hH : ∀ v x y, H.Adj (slide v x) (slide v y) ↔ H.Adj x y)
    (hσ : ∀ v i, ends (σ v i) = (ends i).map (slide v).toEmbedding) (v : Fin k → ℤ) (ω : ι → K)
    (x y : (Fin k → ℤ) × Y) :
    (labelGraph H ends a fun i ↦ ω (σ v i)).Adj x y ↔
      (labelGraph H ends a ω).Adj (slide v x) (slide v y) := by
  refine and_congr (hH v x y).symm (.trans (forall_congr' fun i ↦ imp_congr_left ?_)
    ((σ v).forall_congr_right (q := fun i ↦ ends i ⊆ {slide v x, slide v y} → ω i = a)))
  have he : ({slide v x, slide v y} : Finset ((Fin k → ℤ) × Y)) =
      ({x, y} : Finset _).map (slide v).toEmbedding := by simp
  rw [hσ, he, map_subset_map]

/-- The horizontal translation as an isomorphism between the two graphs. -/
def translateIso (hH : ∀ v x y, H.Adj (slide v x) (slide v y) ↔ H.Adj x y)
    (hσ : ∀ v i, ends (σ v i) = (ends i).map (slide v).toEmbedding) (v : Fin k → ℤ) (ω : ι → K) :
    labelGraph H ends a (fun i ↦ ω (σ v i)) ≃g labelGraph H ends a ω :=
  ⟨slide v, fun {x y} ↦ (labelGraph_translate hH hσ v ω x y).symm⟩

variable [Countable Y] [H.LocallyFinite] [DecidableEq ι] [MeasurableSpace K]
  [MeasurableSingletonClass K] {μ : Measure (ι → K)} [IsProbabilityMeasure μ]

/-- **At most one infinite cluster, for labels.** See the header of this file. -/
theorem ae_atMostOne_of_labels (hk : 0 < k) (hH : Layered H) (hc : H.Preconnected)
    (hlayer : ∀ n h, ConnectedInside H (layer k n h))
    (hHσ : ∀ v x y, H.Adj (slide v x) (slide v y) ↔ H.Adj x y)
    (hinj : Injective ends) (hne : ∀ i, (ends i).Nonempty) (hfin : ∀ x, {i | x ∈ ends i}.Finite)
    (hσ : ∀ v i, ends (σ v i) = (ends i).map (slide v).toEmbedding)
    (hinv : ∀ v, MeasurePreserving (fun ω i ↦ ω (σ v i)) μ μ)
    (hpos : ∀ i A, MeasurableSet A → Off i A → 0 < μ A → 0 < μ (A ∩ {ω | ω i = a}))
    {D C : ℕ → Finset Y} (hcut : ∀ j, Cut H (D j) (C j)) {m : ℕ} (hcard : ∀ j, (C j).card ≤ m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hexh : ∀ Z : Finset Y, ∀ᶠ j in atTop, Z ⊆ D j ∧ Disjoint Z (C j))
    {𝓗 : Set Y} (hC : ∀ j, ∀ h ∈ C j, h ∈ 𝓗)
    (hunif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ h ∈ 𝓗, ∀ i, (∀ x ∈ ends i, x.2 = h) →
        ∀ A, MeasurableSet A → Off i A → ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω i = a})) :
    ∀ᵐ ω ∂μ, AtMostOne (labelGraph H ends a ω) := by
  have : Countable ι := hinj.countable
  -- the labels at a finite set `F`, and those inside it
  let meet (F : Finset ((Fin k → ℤ) × Y)) : Finset ι := F.biUnion fun x ↦ (hfin x).toFinset
  have hmeet {F i} : i ∈ meet F ↔ ∃ x ∈ ends i, x ∈ F := by
    simp only [meet, mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_comm]
  let inner (F : Finset ((Fin k → ℤ) × Y)) : Finset ι := (meet F).filter fun i ↦ ends i ⊆ F
  have hinner {F i} : i ∈ inner F ↔ ends i ⊆ F := by
    refine mem_filter.trans (and_iff_right_of_imp fun h ↦ hmeet.mpr ?_)
    exact (hne i).imp fun x hx ↦ ⟨hx, h hx⟩
  have hsub {F i} (h : i ∈ inner F) : i ∈ meet F := (mem_filter.mp h).1
  have hle (ω : ι → K) : labelGraph H ends a ω ≤ H := labelGraph_le ω
  have hm (x y) : MeasurableSet {ω : ι → K | (labelGraph H ends a ω).Adj x y} :=
    measurableSet_labelGraph_adj x y fun i _ ↦
      cylinderEvents_le_pi _ (measurableSet_label_eq (Set.mem_univ i) a)
  have hG := labelGraph_translate (a := a) hHσ hσ
  -- no trifurcation sets
  have htwo := ae_twoEnds_of_cuts (P := μ) (G := labelGraph H ends a) hk hH hle hm hinv hG
    (fun F ↦ setOn a (inner F)) (fun F ω ↦ labelGraph_le_setOn _ ω)
    (fun F ω ↦ exterior_setOn (fun i hi ↦ hmeet.mp (hsub hi)) ω)
    (fun n h ω ↦ connectedInside_labelGraph (hlayer n h) fun i hi ↦
      setOn_of_mem (hinner.mpr hi) ω)
    hcut hcard hdisj hexh fun n ε hε ↦ by
      obtain ⟨δ, hδ, h⟩ := exists_setOn_bound (μ := μ) (a := a)
        (𝓔 := {i | ∃ h ∈ 𝓗, ∀ x ∈ ends i, x.2 = h}) (fun ε hε ↦ by
          obtain ⟨δ, hδ, h⟩ := hunif ε hε
          exact ⟨δ, hδ, fun i ⟨y, hy, hi⟩ ↦ h y hy i hi⟩) (2 ^ n ^ k) hε
      refine ⟨δ, hδ, fun j y hy B hB hμ ↦ h _ (fun i hi ↦ ⟨y, hC j y hy, fun x hx ↦ ?_⟩) ?_ B hB hμ⟩
      · exact mem_singleton.mp (mem_product.mp (hinner.mp (mem_coe.mp hi) hx)).2
      · have hl : (layer k n y).card = n ^ k := by
          rw [layer, card_product, card_singleton, mul_one, card_box, sub_zero, Int.toNat_natCast]
        rw [← hl, ← card_powerset]
        exact card_le_card_of_injOn ends (fun i hi ↦ mem_coe.mpr (mem_powerset.mpr
          (hinner.mp (mem_coe.mp hi)))) hinj.injOn
  -- finite sets of labels can be moved away
  have hfar (F : Finset ((Fin k → ℤ) × Y)) (B : Finset ι) : ∃ v, ∀ i ∈ B, σ v i ∉ meet F := by
    obtain ⟨v, hv⟩ := exists_slide_notMem hk (B.biUnion ends) F
    refine ⟨v, fun i hi h ↦ ?_⟩
    obtain ⟨y, hy, hyF⟩ := hmeet.mp h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (hσ v i ▸ hy)
    exact hv x (mem_biUnion.mpr ⟨i, hi, hx⟩) hyF
  -- the library's uniqueness theorem for boxes that are connected in the graph
  obtain ⟨boxes, hboxes, hcover⟩ := exists_connected_boxes hc
  refine ae_atMostOne (H := H) boxes hcover (ae_of_all μ hle)
    (fun n ↦ cylinderEvents {i | i ∉ meet (boxes n)}) ?_ (fun n ↦ ?_)
    (fun n ω ↦ ∀ i ∈ meet (boxes n), ω i = a) ?_
    (fun n ↦ ae_of_all μ fun ω ho ↦
      coalesces_labelGraph hne (hboxes n) fun i hi ↦ ho i (hmeet.mpr hi)) ?_
  · intro n x y hx hy
    refine @measurableSet_labelGraph_adj _ _ _ _ H ends a _ (cylinderEvents _) x y fun i hi ↦
      measurableSet_label_eq (fun h ↦ ?_) a
    obtain ⟨z, hz, hzB⟩ := hmeet.mp h
    rcases mem_insert.mp (hi hz) with rfl | hz
    · exact hx hzB
    · exact hy (mem_singleton.mp hz ▸ hzB)
  · obtain ⟨U, hU, hUA⟩ := exists_exterior_event hinv (meet (boxes n)) (hfar (boxes n))
      (A := {ω | AtMostOne (labelGraph H ends a ω)}) (measurable_atMostOne hm).setOf fun v ω ↦
        (InvariantTail.atMostOne_iff (translateIso hHσ hσ v ω)).symm
    exact ⟨U, hU, eventuallyEqSet_iff.mp hUA⟩
  · intro n S hS hμ
    have hS' := cylinderEvents_le_pi _ hS
    have ho : MeasurableSet {ω : ι → K | ∀ i ∈ meet (boxes n), ω i = a} := by
      have he : {ω : ι → K | ∀ i ∈ meet (boxes n), ω i = a} =
          ⋂ i ∈ meet (boxes n), {ω | ω i = a} := by
        ext ω
        simp
      rw [he]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        cylinderEvents_le_pi _ (measurableSet_label_eq (Set.mem_univ i) a)
    refine pos_iff_ne_zero.mpr fun h₀ ↦ hμ.ne' ?_
    refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_setOn_eq_zero hpos (meet (boxes n)) (hS'.inter ho) h₀)
    exact ⟨(mem_iff_of_cylinderEvents hS fun i hi ↦ (setOn_of_notMem hi ω).symm).mp hω,
      fun i hi ↦ setOn_of_mem hi ω⟩
  · intro n
    filter_upwards [htwo (boxes n)] with ω h ho using
      h (connectedInside_labelGraph (hboxes n) fun i hi ↦ ho i (hsub (hinner.mpr hi)))

end Labels

/-! ## Edges -/

variable [DecidableEq Y] [Countable Y] {H : SimpleGraph ((Fin k → ℤ) × Y)} [H.LocallyFinite]

/-- **At most one infinite cluster, for edges.** See the header of this file. -/
theorem ae_atMostOne_of_cuts {μ : Measure (H.edgeSet → Bool)} [IsProbabilityMeasure μ]
    {t : (Fin k → ℤ) → H ≃g H} (hk : 0 < k) (hH : Layered H) (hc : H.Preconnected)
    (hlayer : ∀ n h, ConnectedInside H (layer k n h)) (ht : ∀ v x, t v x = slide v x)
    (hinv : ∀ v, MeasurePreserving (fun ω e ↦ ω ((t v).mapEdgeSet e)) μ μ)
    (hpos : ∀ e A, MeasurableSet A → Off e A → 0 < μ A → 0 < μ (A ∩ {ω | ω e = true}))
    {D C : ℕ → Finset Y} (hcut : ∀ j, Cut H (D j) (C j)) {m : ℕ} (hcard : ∀ j, (C j).card ≤ m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hexh : ∀ Z : Finset Y, ∀ᶠ j in atTop, Z ⊆ D j ∧ Disjoint Z (C j))
    {𝓗 : Set Y} (hC : ∀ j, ∀ h ∈ C j, h ∈ 𝓗)
    (hunif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ h ∈ 𝓗, ∀ e : H.edgeSet, (∀ x ∈ (e : Sym2 ((Fin k → ℤ) × Y)), x.2 = h) →
        ∀ A, MeasurableSet A → Off e A → ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω e = true})) :
    ∀ᵐ ω ∂μ, AtMostOne (openGraph ω) := by
  simp only [openGraph_eq]
  refine ae_atMostOne_of_labels hk hH hc hlayer (fun v x y ↦ ?_) edgeEnds_injective
    edgeEnds_nonempty finite_mem_edgeEnds (σ := fun v ↦ (t v).mapEdgeSet) (fun v e ↦ ?_) hinv hpos
    hcut hcard hdisj hexh hC fun ε hε ↦ ?_
  · rw [← ht, ← ht]
    exact (t v).map_adj_iff
  · ext x
    rw [mem_edgeEnds, Finset.mem_map]
    refine Sym2.mem_map.trans (exists_congr fun y ↦ and_congr mem_edgeEnds.symm ?_)
    exact (ht v y).congr_left
  · obtain ⟨δ, hδ, h⟩ := hunif ε hε
    exact ⟨δ, hδ, fun y hy e he ↦ h y hy e fun x hx ↦ he x (mem_edgeEnds.mpr hx)⟩

/-! ## Colours -/

/-- **At most one infinite cluster, for one colour.** See the header of this file. -/
theorem ae_atMostOne_colour_of_cuts {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure ((Fin k → ℤ) × Y → K)} [IsProbabilityMeasure μ] {a : K} (hk : 0 < k)
    (hH : Layered H) (hc : H.Preconnected) (hlayer : ∀ n h, ConnectedInside H (layer k n h))
    (hHσ : ∀ v x y, H.Adj (slide v x) (slide v y) ↔ H.Adj x y)
    (hinv : ∀ v, MeasurePreserving (fun c x ↦ c (slide v x)) μ μ)
    (hpos : ∀ x A, MeasurableSet A → Off x A → 0 < μ A → 0 < μ (A ∩ {c | c x = a}))
    {D C : ℕ → Finset Y} (hcut : ∀ j, Cut H (D j) (C j)) {m : ℕ} (hcard : ∀ j, (C j).card ≤ m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hexh : ∀ Z : Finset Y, ∀ᶠ j in atTop, Z ⊆ D j ∧ Disjoint Z (C j))
    {𝓗 : Set Y} (hC : ∀ j, ∀ h ∈ C j, h ∈ 𝓗)
    (hunif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ h ∈ 𝓗, ∀ x : (Fin k → ℤ) × Y, x.2 = h →
      ∀ A, MeasurableSet A → Off x A → ε ≤ μ A → δ ≤ μ (A ∩ {c | c x = a})) :
    ∀ᵐ c ∂μ, AtMostOne (colourGraph H c a) := by
  have he (c : (Fin k → ℤ) × Y → K) : colourGraph H c a = labelGraph H (fun x ↦ {x}) a c := by
    ext x y
    refine and_congr_right fun _ ↦ ?_
    simp only [singleton_subset_iff, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  simp only [he]
  refine ae_atMostOne_of_labels hk hH hc hlayer hHσ singleton_injective singleton_nonempty
    (fun x ↦ ?_) (σ := slide) (fun v x ↦ (Finset.map_singleton (slide v).toEmbedding x).symm) hinv hpos hcut hcard hdisj hexh
    hC fun ε hε ↦ ?_
  · refine (Set.finite_singleton x).subset fun y hy ↦ ?_
    exact (mem_singleton.mp hy).symm
  · obtain ⟨δ, hδ, h⟩ := hunif ε hε
    exact ⟨δ, hδ, fun y hy x hx ↦ h y hy x (hx x (mem_singleton_self x))⟩

end StatMech.HalfSpace
