module

public import StatMech.CMR.Coalescence.Measurable
public import StatMech.Percolation.HalfSpace.Count
public import StatMech.Percolation.InvariantTail
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Changing finitely many labels

Random labels `ω : ι → K`, for example the states of the edges of a graph or the colours of its
sites, and one label `a`. If every label can be `a` whatever happens elsewhere, then setting finitely
many labels to `a` maps no event of positive probability to a null event. If this holds uniformly for
a set of labels, then setting at most `N` of them to `a` is uniformly absolutely continuous. An event
that is invariant under translations almost surely does not change.

Every label `i` belongs to a finite set `ends i` of sites. In the graph `labelGraph H ends a ω` an
edge of `H` is present if all labels that belong to its two sites, or to one of them, are `a`.
-/

@[expose] public section
noncomputable section
open Finset Function SimpleGraph MeasureTheory StatMech.CMR.BK
open scoped ENNReal symmDiff

namespace StatMech.HalfSpace

/-! ## Labels -/

section Config

variable {ι K : Type*} [DecidableEq ι] {a : K} {i : ι} {E : Finset ι} {A B : Set (ι → K)}

/-- The event `A` does not depend on the label `i`. -/
def Off (i : ι) (A : Set (ι → K)) : Prop :=
  ∀ ω b, update ω i b ∈ A ↔ ω ∈ A

/-- Set all labels in `E` to `a`. -/
def setOn (a : K) (E : Finset ι) (ω : ι → K) : ι → K := fun i ↦ if i ∈ E then a else ω i

theorem setOn_of_mem (h : i ∈ E) (ω : ι → K) : setOn a E ω i = a := by simp [setOn, h]

theorem setOn_of_notMem (h : i ∉ E) (ω : ι → K) : setOn a E ω i = ω i := by simp [setOn, h]

theorem setOn_empty (ω : ι → K) : setOn a ∅ ω = ω := by ext; simp [setOn]

theorem setOn_insert (i : ι) (E : Finset ι) (ω : ι → K) :
    setOn a (insert i E) ω = update (setOn a E ω) i a := by
  ext j
  by_cases h : j = i
  · subst h
    simp [setOn]
  · simp [setOn, h]

theorem preimage_setOn_insert (i : ι) (E : Finset ι) (B : Set (ι → K)) :
    setOn a (insert i E) ⁻¹' B = setOn a E ⁻¹' ((fun ω ↦ update ω i a) ⁻¹' B) := by
  ext ω
  simp only [Set.mem_preimage, setOn_insert]

theorem off_preimage (i : ι) (B : Set (ι → K)) : Off i ((fun ω ↦ update ω i a) ⁻¹' B) := by
  intro ω b
  simp

variable [MeasurableSpace K] {μ : Measure (ι → K)}

theorem measurable_setOn (a : K) (E : Finset ι) : Measurable (setOn a E) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i ∈ E
  · simpa only [setOn, h, ite_true] using measurable_const
  · simpa only [setOn, h, ite_false] using measurable_pi_apply i

theorem measurable_update_const (i : ι) (a : K) : Measurable fun ω : ι → K ↦ update ω i a := by
  convert measurable_setOn a {i} using 2 with ω
  rw [← insert_empty_eq, setOn_insert, setOn_empty]

/-- The configurations that setting the label `i` to `a` maps into `B` and in which this label is
already `a` are in `B`. -/
theorem measure_inter_le (i : ι) (a : K) (B : Set (ι → K)) :
    μ ((fun ω ↦ update ω i a) ⁻¹' B ∩ {ω | ω i = a}) ≤ μ B := by
  refine measure_mono fun ω ⟨hB, he⟩ ↦ ?_
  have h : update ω i a = ω := update_eq_self_iff.mpr (Set.mem_ofPred_eq ▸ he).symm
  exact h ▸ hB

/-- Setting finitely many labels to `a` maps no event of positive probability to a null event. -/
theorem measure_setOn_eq_zero
    (hpos : ∀ i A, MeasurableSet A → Off i A → 0 < μ A → 0 < μ (A ∩ {ω | ω i = a}))
    (E : Finset ι) (hB : MeasurableSet B) (h : μ B = 0) : μ (setOn a E ⁻¹' B) = 0 := by
  induction E using Finset.induction_on generalizing B with
  | empty => simpa only [Set.preimage, setOn_empty, Set.ofPred_mem_eq] using h
  | insert i E _ ih =>
    rw [preimage_setOn_insert]
    refine ih (measurable_update_const i a hB) (by_contra fun hne ↦ ?_)
    have hp := hpos i _ (measurable_update_const i a hB) (off_preimage i B)
      (pos_iff_ne_zero.mpr hne)
    exact (hp.trans_le (measure_inter_le i a B)).ne' h

/-- Setting one label in `𝓔` to `a` is uniformly absolutely continuous. -/
theorem exists_update_bound {𝓔 : Set ι}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i ∈ 𝓔, ∀ A, MeasurableSet A → Off i A →
      ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω i = a})) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i ∈ 𝓔, ∀ B, MeasurableSet B → μ B ≤ δ →
      μ ((fun ω ↦ update ω i a) ⁻¹' B) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := h ε hε
  have h₀ : min δ 1 ≠ 0 := (lt_min hδ one_pos).ne'
  have h₁ : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨min δ 1 / 2, ENNReal.half_pos h₀, fun i hi B hB hμ ↦ ?_⟩
  by_contra! hlt
  have hle := (h i hi _ (measurable_update_const i a hB) (off_preimage i B) hlt.le).trans
    (measure_inter_le i a B)
  exact absurd (((min_le_left δ 1).trans hle).trans hμ) (not_le.mpr (ENNReal.half_lt_self h₀ h₁))

/-- Setting at most `N` labels in `𝓔` to `a` is uniformly absolutely continuous. -/
theorem exists_setOn_bound {𝓔 : Set ι}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i ∈ 𝓔, ∀ A, MeasurableSet A → Off i A →
      ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω i = a})) (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Finset ι, ↑E ⊆ 𝓔 → E.card ≤ N → ∀ B, MeasurableSet B → μ B ≤ δ →
      μ (setOn a E ⁻¹' B) ≤ ε := by
  induction N with
  | zero =>
    refine ⟨ε, hε, fun E _ hE B _ hB ↦ ?_⟩
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hE)
    simpa only [Set.preimage, setOn_empty, Set.ofPred_mem_eq] using hB
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_update_bound h hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hN B hB hμ ↦ ?_⟩
    rcases hN.lt_or_eq with hlt | heq
    · exact h₁ E hE (Nat.lt_succ_iff.mp hlt) B hB (hμ.trans (min_le_left _ _))
    · obtain ⟨i, E', -, rfl, hc⟩ := card_eq_succ.mp heq
      rw [preimage_setOn_insert]
      rw [coe_insert] at hE
      exact h₁ E' ((Set.subset_insert _ _).trans hE) hc.le _ (measurable_update_const i a hB)
        (h₂ i (hE (Set.mem_insert _ _)) B hB (hμ.trans (min_le_right _ _)))

omit [DecidableEq ι] in
theorem measurableSet_label_eq [MeasurableSingletonClass K] {Δ : Set ι} (h : i ∈ Δ) (a : K) :
    MeasurableSet[cylinderEvents Δ] {ω : ι → K | ω i = a} := by
  change MeasurableSet[cylinderEvents Δ] ((fun ω : ι → K ↦ ω i) ⁻¹' {a})
  exact measurable_cylinderEvent_apply h (measurableSet_singleton a)

omit [DecidableEq ι] in
/-- An event that is determined by the labels in `Δ` contains with `ω` every configuration that
agrees with `ω` on `Δ`. -/
theorem mem_iff_of_cylinderEvents {Δ : Set ι} (hA : MeasurableSet[cylinderEvents Δ] A)
    {ω ω' : ι → K} (h : ∀ i ∈ Δ, ω i = ω' i) : ω ∈ A ↔ ω' ∈ A := by
  let r : (ι → K) → Δ → K := fun ω i ↦ ω i
  have hle : cylinderEvents (X := fun _ : ι ↦ K) Δ ≤ MeasurableSpace.comap r inferInstance :=
    iSup₂_le fun i hi ↦ measurable_iff_comap_le.mp
      ((measurable_pi_apply (⟨i, hi⟩ : Δ)).comp (comap_measurable r))
  obtain ⟨A', -, rfl⟩ := hle _ hA
  have hr : r ω = r ω' := funext fun i ↦ h i i.2
  simp only [Set.mem_preimage, hr]

/-! ## Invariant events -/

variable [Countable ι] [IsFiniteMeasure μ] {T : Type*} {σ : T → ι ≃ ι}

omit [DecidableEq ι] in
/-- An invariant event is almost surely determined by the labels outside a finite set `E`, if every
finite set can be moved away from `E`. -/
theorem exists_exterior_event (hinv : ∀ t, MeasurePreserving (fun ω i ↦ ω (σ t i)) μ μ)
    (E : Finset ι) (hfar : ∀ B : Finset ι, ∃ t, ∀ i ∈ B, σ t i ∉ E) (hA : MeasurableSet A)
    (hAσ : ∀ t ω, (fun i ↦ ω (σ t i)) ∈ A ↔ ω ∈ A) :
    ∃ U, MeasurableSet[cylinderEvents {i | i ∉ E}] U ∧ U =ᵐ[μ] A := by
  obtain ⟨enc, henc⟩ := exists_injective_nat ι
  let w (n : ℕ) : MeasurableSpace (ι → K) := cylinderEvents {i | enc i < n}
  refine InvariantTail.exists_measurableSet_ae_eq hA w
    (fun m n h ↦ cylinderEvents_mono fun i hi ↦ lt_of_lt_of_le hi h)
    (le_antisymm (iSup_le fun _ ↦ cylinderEvents_le_pi) (iSup_le fun i ↦ ?_)) _ fun n ↦ ?_
  · refine le_trans ?_ (le_iSup w (enc i + 1))
    exact measurable_iff_comap_le.mp (measurable_cylinderEvent_apply (Nat.lt_succ_self (enc i)))
  · have hfin : {i | enc i < n}.Finite :=
      ((Set.finite_Iio n).preimage henc.injOn).subset fun _ h ↦ h
    obtain ⟨t, ht⟩ := hfar hfin.toFinset
    refine ⟨fun ω i ↦ ω (σ t i), hinv t,
      Filter.eventuallyEqSet_iff.mpr (ae_of_all μ fun ω ↦ hAσ t ω), ?_⟩
    exact measurable_cylinderEvents_iff.mpr fun i hi ↦
      measurable_cylinderEvent_apply (ht i (hfin.mem_toFinset.mpr hi))

/-- Almost surely an invariant event still occurs after finitely many labels are set to `a`. -/
theorem ae_setOn_mem (hinv : ∀ t, MeasurePreserving (fun ω i ↦ ω (σ t i)) μ μ)
    (hpos : ∀ i A, MeasurableSet A → Off i A → 0 < μ A → 0 < μ (A ∩ {ω | ω i = a}))
    (E : Finset ι) (hfar : ∀ B : Finset ι, ∃ t, ∀ i ∈ B, σ t i ∉ E) (hA : MeasurableSet A)
    (hAσ : ∀ t ω, (fun i ↦ ω (σ t i)) ∈ A ↔ ω ∈ A) :
    ∀ᵐ ω ∂μ, ω ∈ A → setOn a E ω ∈ A := by
  obtain ⟨U, hU, hUA⟩ := exists_exterior_event hinv E hfar hA hAσ
  have hd : MeasurableSet (U ∆ A) := (cylinderEvents_le_pi _ hU).symmDiff hA
  have h₀ : μ (U ∆ A) = 0 := measure_symmDiff_eq_zero_iff.mpr hUA
  have h₁ := measure_setOn_eq_zero hpos E hd h₀
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₀, measure_eq_zero_iff_ae_notMem.mp h₁] with
    ω hω hω' hωA
  have hωU : ω ∈ U := by_contra fun h ↦ hω (Set.mem_symmDiff.mpr (.inr ⟨hωA, h⟩))
  have hU' : setOn a E ω ∈ U :=
    (mem_iff_of_cylinderEvents hU fun i hi ↦ (setOn_of_notMem hi ω).symm).mp hωU
  exact by_contra fun h ↦ hω' (Set.mem_symmDiff.mpr (.inl ⟨hU', h⟩))

end Config

/-! ## The graph of the edges with label `a` -/

section Graph

variable {V ι K : Type*} [DecidableEq V] {H : SimpleGraph V} {ends : ι → Finset V} {a : K}
  {F : Finset V} {ω : ι → K}

/-- An edge of `H` is present if all labels that belong to its two sites, or to one of them,
are `a`. -/
def labelGraph (H : SimpleGraph V) (ends : ι → Finset V) (a : K) (ω : ι → K) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ∀ i, ends i ⊆ {x, y} → ω i = a
  symm := ⟨fun x y h ↦ ⟨h.1.symm, fun i hi ↦ h.2 i (pair_comm y x ▸ hi)⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem labelGraph_le (ω : ι → K) : labelGraph H ends a ω ≤ H := fun _ _ h ↦ h.1

theorem measurableSet_labelGraph_adj [Countable ι] [MeasurableSpace (ι → K)] (x y : V)
    (h : ∀ i, ends i ⊆ {x, y} → MeasurableSet {ω : ι → K | ω i = a}) :
    MeasurableSet {ω | (labelGraph H ends a ω).Adj x y} := by
  by_cases hxy : H.Adj x y
  · have he : {ω | (labelGraph H ends a ω).Adj x y} =
        ⋂ i, ⋂ (_ : ends i ⊆ {x, y}), {ω : ι → K | ω i = a} := by
      ext ω
      simp only [Set.mem_iInter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxy, h⟩⟩
    rw [he]
    exact .iInter fun i ↦ .iInter fun hi ↦ h i hi
  · have he : {ω | (labelGraph H ends a ω).Adj x y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ hxy h.1
    rw [he]
    exact .empty

theorem labelGraph_le_setOn [DecidableEq ι] (E : Finset ι) (ω : ι → K) :
    labelGraph H ends a ω ≤ labelGraph H ends a (setOn a E ω) := by
  refine fun x y h ↦ ⟨h.1, fun i hi ↦ ?_⟩
  by_cases hE : i ∈ E
  · exact setOn_of_mem hE ω
  · rw [setOn_of_notMem hE, h.2 i hi]

theorem exterior_setOn [DecidableEq ι] {E : Finset ι} (hE : ∀ i ∈ E, ∃ x ∈ ends i, x ∈ F)
    (ω : ι → K) : exterior (labelGraph H ends a (setOn a E ω)) F =
      exterior (labelGraph H ends a ω) F := by
  ext x y
  refine and_congr_left fun ⟨hx, hy⟩ ↦ and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  rw [setOn_of_notMem fun h ↦ ?_]
  obtain ⟨z, hz, hzF⟩ := hE i h
  rcases mem_insert.mp (hi hz) with rfl | hz
  · exact hx hzF
  · exact hy (mem_singleton.mp hz ▸ hzF)

omit [DecidableEq V] in
/-- If all edges inside `F` are present, then `G` connects `F` as well as `H` does. -/
theorem connectedInside_of_inner {G : SimpleGraph V} [H.LocallyFinite] (h : ConnectedInside H F)
    (hG : ∀ x ∈ F, ∀ y ∈ F, H.Adj x y → G.Adj x y) : ConnectedInside G F := by
  intro x hx y hy C hC
  have hb : Disjoint F (boundary_finite H F).toFinset :=
    disjoint_left.mpr fun z hz hz' ↦ ((Set.Finite.mem_toFinset _).mp hz').1 hz
  have hr := h x hx y hy _ hb
  rw [reachable_iff_reflTransGen] at hr
  suffices hs : y ∈ F ∧ (exterior G C).Reachable x y from hs.2
  clear hy
  induction hr with
  | refl => exact ⟨hx, .rfl⟩
  | @tail u v _ huv ih =>
    obtain ⟨hu, hxu⟩ := ih
    have hv : v ∈ F := by_contra fun hv ↦
      huv.2.2 ((Set.Finite.mem_toFinset _).mpr ⟨hv, u, hu, huv.1⟩)
    exact ⟨hv, hxu.trans (Adj.reachable ⟨hG u hu v hv huv.1, disjoint_left.mp hC hu,
      disjoint_left.mp hC hv⟩)⟩

theorem connectedInside_labelGraph [H.LocallyFinite] (h : ConnectedInside H F)
    (ho : ∀ i, ends i ⊆ F → ω i = a) : ConnectedInside (labelGraph H ends a ω) F :=
  connectedInside_of_inner h fun _ hx _ hy hxy ↦
    ⟨hxy, fun i hi ↦ ho i (hi.trans (insert_subset hx (singleton_subset_iff.mpr hy)))⟩

/-- If all labels at `F` are `a`, then the pieces next to `F` belong to one component. -/
theorem coalesces_labelGraph [H.LocallyFinite] (hne : ∀ i, (ends i).Nonempty)
    (h : ConnectedInside H F) (ho : ∀ i, (∃ x ∈ ends i, x ∈ F) → ω i = a) :
    Coalesces H (labelGraph H ends a ω) F := by
  have hF := connectedInside_labelGraph h fun i hi ↦ ho i <|
    have ⟨x, hx⟩ := hne i
    ⟨x, hx, hi hx⟩
  have hj {x} (hx : Arm H (labelGraph H ends a ω) F x) :
      ∃ y ∈ F, (labelGraph H ends a ω).Reachable y x := by
    obtain ⟨y, hy, hyx⟩ := hx.1.2
    -- the site `x` has an open edge, so the labels that belong to `x` alone are `a`
    obtain ⟨z, hz⟩ : ∃ z, (labelGraph H ends a ω).Adj x z := by
      obtain ⟨z, hz, hne⟩ := hx.2.exists_notMem_finite (Set.finite_singleton x)
      obtain ⟨u, v, -, rfl, -, huv⟩ :=
        exists_exit hz (A := {x}) rfl hne
      exact ⟨v, huv.1⟩
    refine ⟨y, hy, Adj.reachable ⟨hyx, fun i hi ↦ ?_⟩⟩
    by_cases hyi : y ∈ ends i
    · exact ho i ⟨y, hyi, hy⟩
    · refine hz.2 i fun w hw ↦ ?_
      rcases mem_insert.mp (hi hw) with rfl | hw'
      · exact absurd hw hyi
      · exact mem_insert.mpr (.inl (mem_singleton.mp hw'))
  intro x y hx hy
  obtain ⟨u, hu, hux⟩ := hj hx
  obtain ⟨v, hv, hvy⟩ := hj hy
  exact hux.symm.trans
    (((hF u hu v hv ∅ (disjoint_empty_right _)).mono (exterior_le _ _)).trans hvy)

end Graph

end StatMech.HalfSpace
