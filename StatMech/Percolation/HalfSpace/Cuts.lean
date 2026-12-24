module

public import StatMech.CMR.Coalescence.Boxes
public import StatMech.CMR.Coalescence.Uniqueness
public import StatMech.Percolation.HalfSpace.Core
public import StatMech.Percolation.HalfSpace.Opening
public import StatMech.Percolation.InvariantTail

/-!
# At most one infinite cluster in a layered graph

Edge percolation on a layered graph on `ℤ^k × Y`, `k ≥ 1`, whose law is invariant under horizontal
translations. Every edge can be open whatever happens elsewhere, uniformly for the horizontal edges
at the heights in infinitely many disjoint cuts of bounded size. Then there is almost surely at most
one infinite cluster. The half-space `ℤ^k × ℕ` and the full space `ℤ^k × ℤ` are special cases.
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

variable [DecidableEq Y] [Countable Y] {H : SimpleGraph ((Fin k → ℤ) × Y)} [H.LocallyFinite]
  {μ : Measure (H.edgeSet → Bool)} [IsProbabilityMeasure μ] {t : (Fin k → ℤ) → H ≃g H}

omit [DecidableEq Y] [Countable Y] [H.LocallyFinite] in
theorem openGraph_translate (ht : ∀ v x, t v x = slide v x) (v : Fin k → ℤ)
    (ω : H.edgeSet → Bool) (x y : (Fin k → ℤ) × Y) :
    (openGraph fun e ↦ ω ((t v).mapEdgeSet e)).Adj x y ↔
      (openGraph ω).Adj (slide v x) (slide v y) := by
  rw [← ht, ← ht]
  exact ⟨fun ⟨h, ho⟩ ↦ ⟨(t v).map_adj_iff.mpr h, ho⟩,
    fun ⟨h, ho⟩ ↦ ⟨(t v).map_adj_iff.mp h, ho⟩⟩

omit [DecidableEq Y] in
/-- The event of at most one infinite cluster is almost surely determined by the edges that do not
touch a given finite set. -/
theorem exists_exterior_atMostOne (hk : 0 < k) (ht : ∀ v x, t v x = slide v x)
    (hinv : ∀ v, MeasurePreserving (fun ω e ↦ ω ((t v).mapEdgeSet e)) μ μ)
    (B : Finset ((Fin k → ℤ) × Y)) :
    ∃ U, MeasurableSet[cylinderEvents {e | e ∉ touching H B}] U ∧
      ∀ᵐ ω ∂μ, ω ∈ U ↔ AtMostOne (openGraph ω) := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat H.edgeSet
  let Δ (n : ℕ) : Set H.edgeSet := {e | enc e < n}
  have hfin (n : ℕ) : (Δ n).Finite :=
    ((Set.finite_Iio n).preimage henc.injOn).subset fun _ h ↦ h
  have hmem (e : H.edgeSet) : e ∈ Δ (enc e + 1) := Nat.lt_succ_self _
  have hmono : Monotone Δ := fun m n h e he ↦ lt_of_lt_of_le he h
  let w (n : ℕ) : MeasurableSpace (H.edgeSet → Bool) := cylinderEvents (Δ n)
  have hA : MeasurableSet[⨆ n, w n] {ω : H.edgeSet → Bool | AtMostOne (openGraph ω)} := by
    refine @Measurable.setOf _ (⨆ n, w n) _ (@measurable_atMostOne _ _ (⨆ n, w n) _ _ ?_)
    intro x y
    by_cases hxy : H.Adj x y
    · exact le_iSup w (enc ⟨s(x, y), hxy⟩ + 1) _
        (measurableSet_openGraph_adj x y fun _ ↦ hmem _)
    · exact le_iSup w 0 _ (measurableSet_openGraph_adj x y fun h ↦ absurd h hxy)
  suffices h : ∃ U, MeasurableSet[cylinderEvents {e | e ∉ touching H B}] U ∧
      U =ᵐ[μ] {ω : H.edgeSet → Bool | AtMostOne (openGraph ω)} by
    obtain ⟨U, hU, hUA⟩ := h
    exact ⟨U, hU, eventuallyEqSet_iff.mp hUA⟩
  refine InvariantTail.exists_measurableSet_ae_eq_of_le (μ := μ) w
    (fun m n h ↦ cylinderEvents_mono (hmono h)) (fun _ ↦ cylinderEvents_le_pi) hA _ fun n ↦ ?_
  obtain ⟨v, hv⟩ := exists_slide_notMem hk
    ((hfin n).toFinset.biUnion fun e ↦ (e : Sym2 _).toFinset) B
  refine ⟨fun ω e ↦ ω ((t v).mapEdgeSet e), hinv v, ?_, ?_⟩
  · refine eventuallyEqSet_iff.mpr (ae_of_all μ fun ω ↦ ?_)
    let e : openGraph (fun e ↦ ω ((t v).mapEdgeSet e)) ≃g openGraph ω :=
      ⟨slide v, fun {x y} ↦ (openGraph_translate ht v ω x y).symm⟩
    exact (InvariantTail.atMostOne_iff e).symm
  · refine measurable_cylinderEvents_iff.mpr fun e he ↦ measurable_cylinderEvent_apply ?_
    intro hto
    obtain ⟨y, hy, hyB⟩ := mem_touching.mp hto
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hy
    refine hv x (mem_biUnion.mpr ⟨e, (hfin n).mem_toFinset.mpr he, Sym2.mem_toFinset.mpr hx⟩) ?_
    rw [← ht]
    exact hyB

/-- **At most one infinite cluster.** See the header of this file. -/
theorem ae_atMostOne_of_cuts (hk : 0 < k) (hH : Layered H) (hc : H.Preconnected)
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
  -- no trifurcation sets
  have htwo := ae_twoEnds_of_cuts (P := μ) (G := openGraph) hk hH openGraph_le
    measurableSet_openGraph hinv (openGraph_translate ht) (fun F ↦ openOn (inner H F))
    (fun F ω ↦ openGraph_le_openOn _ ω)
    (fun F ω ↦ exterior_openOn (fun e he ↦ mem_touching.mp (inner_subset_touching he)) ω)
    (fun n h ω ↦ connectedInside_openGraph (hlayer n h) fun e he ↦ openOn_of_mem he ω)
    hcut hcard hdisj hexh fun n ε hε ↦ by
      obtain ⟨δ, hδ, h⟩ := exists_openOn_bound (μ := μ)
        (𝓔 := {e : H.edgeSet | ∃ h ∈ 𝓗, ∀ x ∈ (e : Sym2 ((Fin k → ℤ) × Y)), x.2 = h})
        (fun ε hε ↦ by
          obtain ⟨δ, hδ, h⟩ := hunif ε hε
          exact ⟨δ, hδ, fun e ⟨y, hy, he⟩ ↦ h y hy e he⟩) ((n ^ k + 1).choose 2) hε
      refine ⟨δ, hδ, fun j y hy B hB hμ ↦ h _ (fun e he ↦ ⟨y, hC j y hy, fun x hx ↦ ?_⟩) ?_ B hB hμ⟩
      · exact mem_singleton.mp (mem_product.mp (mem_inner.mp (mem_coe.mp he) x hx)).2
      · refine (card_inner_le H _).trans_eq ?_
        rw [layer, card_product, card_singleton, mul_one, card_box, sub_zero, Int.toNat_natCast]
  -- the library's uniqueness theorem for boxes that are connected in the graph
  obtain ⟨boxes, hboxes, hcover⟩ := exists_connected_boxes hc
  refine ae_atMostOne (H := H) boxes hcover (ae_of_all μ openGraph_le)
    (fun n ↦ cylinderEvents {e | e ∉ touching H (boxes n)}) ?_
    (fun n ↦ exists_exterior_atMostOne hk ht hinv (boxes n))
    (fun n ω ↦ ∀ e ∈ touching H (boxes n), ω e = true) ?_
    (fun n ↦ ae_of_all μ fun ω ho ↦ coalesces_openGraph (hboxes n) ho) ?_
  · intro n x y hx hy
    refine measurableSet_openGraph_adj x y fun h he ↦ ?_
    obtain ⟨z, hz, hzB⟩ := mem_touching.mp he
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx hzB
    · exact hy hzB
  · intro n S hS hμ
    have hS' := cylinderEvents_le_pi _ hS
    have ho : MeasurableSet {ω : H.edgeSet → Bool | ∀ e ∈ touching H (boxes n), ω e = true} := by
      have he : {ω : H.edgeSet → Bool | ∀ e ∈ touching H (boxes n), ω e = true} =
          ⋂ e ∈ touching H (boxes n), (fun ω ↦ ω e) ⁻¹' {true} := by
        ext ω
        simp
      rw [he]
      exact Finset.measurableSet_biInter _ fun e _ ↦
        measurable_pi_apply e (measurableSet_singleton true)
    refine pos_iff_ne_zero.mpr fun h₀ ↦ hμ.ne' ?_
    refine measure_mono_null (fun ω hω ↦ ?_)
      (measure_openOn_eq_zero hpos (touching H (boxes n)) (hS'.inter ho) h₀)
    exact ⟨(mem_iff_of_cylinderEvents hS fun e he ↦ (openOn_of_notMem he ω).symm).mp hω,
      fun e he ↦ openOn_of_mem he ω⟩
  · intro n
    filter_upwards [htwo (boxes n)] with ω h ho using
      h (connectedInside_openGraph (hboxes n) fun e he ↦ ho e (inner_subset_touching he))

end StatMech.HalfSpace
