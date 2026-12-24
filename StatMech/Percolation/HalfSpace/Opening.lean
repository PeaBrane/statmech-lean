module

public import StatMech.CMR.Coalescence.Measurable
public import StatMech.Percolation.Encounter
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Sym

/-!
# Opening finitely many edges

Random configurations `ω : ι → Bool`, for example of the edges of a graph. If every edge can be open
whatever happens elsewhere, then opening a finite set of edges maps no event of positive probability
to a null event. If this holds uniformly for a set of edges, then opening at most `N` of them is
uniformly absolutely continuous.
-/

@[expose] public section
noncomputable section
open Finset Function SimpleGraph MeasureTheory StatMech.CMR.BK
open scoped ENNReal

namespace StatMech.HalfSpace

/-! ## Configurations -/

section Config

variable {ι : Type*} [DecidableEq ι] {μ : Measure (ι → Bool)} {e : ι} {E : Finset ι}
  {A B : Set (ι → Bool)}

/-- The event `A` does not depend on the state of the edge `e`. -/
def Off (e : ι) (A : Set (ι → Bool)) : Prop :=
  ∀ ω b, update ω e b ∈ A ↔ ω ∈ A

/-- Open all edges in `E`. -/
def openOn (E : Finset ι) (ω : ι → Bool) : ι → Bool := fun e ↦ if e ∈ E then true else ω e

theorem openOn_of_mem (h : e ∈ E) (ω : ι → Bool) : openOn E ω e = true := by simp [openOn, h]

theorem openOn_of_notMem (h : e ∉ E) (ω : ι → Bool) : openOn E ω e = ω e := by simp [openOn, h]

theorem openOn_empty (ω : ι → Bool) : openOn ∅ ω = ω := by ext; simp [openOn]

theorem openOn_insert (e : ι) (E : Finset ι) (ω : ι → Bool) :
    openOn (insert e E) ω = update (openOn E ω) e true := by
  ext i
  by_cases h : i = e
  · subst h
    simp [openOn]
  · simp [openOn, h]

theorem measurable_openOn (E : Finset ι) : Measurable (openOn E) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i ∈ E
  · simpa only [openOn, h, ite_true] using measurable_const
  · simpa only [openOn, h, ite_false] using measurable_pi_apply i

theorem measurable_update_true (e : ι) : Measurable fun ω : ι → Bool ↦ update ω e true := by
  convert measurable_openOn {e} using 2 with ω
  rw [← insert_empty_eq, openOn_insert, openOn_empty]

theorem off_preimage (e : ι) (B : Set (ι → Bool)) : Off e ((fun ω ↦ update ω e true) ⁻¹' B) := by
  intro ω b
  simp

/-- The configurations that opening `e` maps into `B` and in which `e` is already open are in
`B`. -/
theorem measure_inter_le (e : ι) (B : Set (ι → Bool)) :
    μ ((fun ω ↦ update ω e true) ⁻¹' B ∩ {ω | ω e = true}) ≤ μ B := by
  refine measure_mono fun ω ⟨hB, he⟩ ↦ ?_
  have h : update ω e true = ω := update_eq_self_iff.mpr (Set.mem_ofPred_eq ▸ he).symm
  exact h ▸ hB

/-- Opening finitely many edges maps no event of positive probability to a null event. -/
theorem measure_openOn_eq_zero
    (hpos : ∀ e A, MeasurableSet A → Off e A → 0 < μ A → 0 < μ (A ∩ {ω | ω e = true}))
    (E : Finset ι) (hB : MeasurableSet B) (h : μ B = 0) : μ (openOn E ⁻¹' B) = 0 := by
  induction E using Finset.induction_on generalizing B with
  | empty => simpa only [Set.preimage, openOn_empty, Set.ofPred_mem_eq] using h
  | insert e E _ ih =>
    have he : openOn (insert e E) ⁻¹' B = openOn E ⁻¹' ((fun ω ↦ update ω e true) ⁻¹' B) := by
      ext ω
      simp only [Set.mem_preimage, openOn_insert]
    rw [he]
    refine ih (measurable_update_true e hB) (by_contra fun hne ↦ ?_)
    have hp := hpos e _ (measurable_update_true e hB) (off_preimage e B) (pos_iff_ne_zero.mpr hne)
    exact (hp.trans_le (measure_inter_le e B)).ne' h

/-- Opening one edge of `𝓔` is uniformly absolutely continuous. -/
theorem exists_update_bound {𝓔 : Set ι}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ e ∈ 𝓔, ∀ A, MeasurableSet A → Off e A →
      ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω e = true})) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ e ∈ 𝓔, ∀ B, MeasurableSet B → μ B ≤ δ →
      μ ((fun ω ↦ update ω e true) ⁻¹' B) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := h ε hε
  have h₀ : min δ 1 ≠ 0 := (lt_min hδ one_pos).ne'
  have h₁ : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨min δ 1 / 2, ENNReal.half_pos h₀, fun e he B hB hμ ↦ ?_⟩
  by_contra! hlt
  have hle := (h e he _ (measurable_update_true e hB) (off_preimage e B) hlt.le).trans
    (measure_inter_le e B)
  exact absurd (((min_le_left δ 1).trans hle).trans hμ) (not_le.mpr (ENNReal.half_lt_self h₀ h₁))

/-- Opening at most `N` edges of `𝓔` is uniformly absolutely continuous. -/
theorem exists_openOn_bound {𝓔 : Set ι}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ e ∈ 𝓔, ∀ A, MeasurableSet A → Off e A →
      ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω e = true})) (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Finset ι, ↑E ⊆ 𝓔 → E.card ≤ N → ∀ B, MeasurableSet B → μ B ≤ δ →
      μ (openOn E ⁻¹' B) ≤ ε := by
  induction N with
  | zero =>
    refine ⟨ε, hε, fun E _ hE B _ hB ↦ ?_⟩
    obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hE)
    simpa only [Set.preimage, openOn_empty, Set.ofPred_mem_eq] using hB
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_update_bound h hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hN B hB hμ ↦ ?_⟩
    rcases hN.lt_or_eq with hlt | heq
    · exact h₁ E hE (Nat.lt_succ_iff.mp hlt) B hB (hμ.trans (min_le_left _ _))
    · obtain ⟨e, E', -, rfl, hc⟩ := card_eq_succ.mp heq
      have he : openOn (insert e E') ⁻¹' B = openOn E' ⁻¹' ((fun ω ↦ update ω e true) ⁻¹' B) := by
        ext ω
        simp only [Set.mem_preimage, openOn_insert]
      rw [he]
      rw [coe_insert] at hE
      exact h₁ E' ((Set.subset_insert _ _).trans hE) hc.le _ (measurable_update_true e hB)
        (h₂ e (hE (Set.mem_insert _ _)) B hB (hμ.trans (min_le_right _ _)))

omit [DecidableEq ι] in
/-- An event that is determined by the edges in `Δ` contains with `ω` every configuration that
agrees with `ω` on `Δ`. -/
theorem mem_iff_of_cylinderEvents {Δ : Set ι} (hA : MeasurableSet[cylinderEvents Δ] A)
    {ω ω' : ι → Bool} (h : ∀ i ∈ Δ, ω i = ω' i) : ω ∈ A ↔ ω' ∈ A := by
  let r : (ι → Bool) → Δ → Bool := fun ω i ↦ ω i
  have hle : cylinderEvents (X := fun _ : ι ↦ Bool) Δ ≤ MeasurableSpace.comap r inferInstance :=
    iSup₂_le fun i hi ↦ measurable_iff_comap_le.mp
      ((measurable_pi_apply (⟨i, hi⟩ : Δ)).comp (comap_measurable r))
  obtain ⟨A', -, rfl⟩ := hle _ hA
  have hr : r ω = r ω' := funext fun i ↦ h i i.2
  simp only [Set.mem_preimage, hr]

end Config

/-! ## The graph of the open edges -/

section Graph

variable {V : Type*} {H G : SimpleGraph V} {F : Finset V}

/-- The graph of the open edges. -/
def openGraph (ω : H.edgeSet → Bool) : SimpleGraph V where
  Adj x y := ∃ h : H.Adj x y, ω ⟨s(x, y), h⟩ = true
  symm := ⟨fun x y ⟨h, ho⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using ho⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

theorem openGraph_le (ω : H.edgeSet → Bool) : openGraph ω ≤ H := fun _ _ h ↦ h.1

theorem measurableSet_openGraph_adj {Δ : Set H.edgeSet} (x y : V)
    (h : ∀ h : H.Adj x y, (⟨s(x, y), h⟩ : H.edgeSet) ∈ Δ) :
    MeasurableSet[cylinderEvents Δ] {ω : H.edgeSet → Bool | (openGraph ω).Adj x y} := by
  by_cases hxy : H.Adj x y
  · have he : {ω : H.edgeSet → Bool | (openGraph ω).Adj x y} =
        (fun ω ↦ ω ⟨s(x, y), hxy⟩) ⁻¹' {true} := by
      ext ω
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxy, h⟩⟩
    rw [he]
    exact measurable_cylinderEvent_apply (h hxy) (measurableSet_singleton true)
  · have he : {ω : H.edgeSet → Bool | (openGraph ω).Adj x y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ hxy h.1
    rw [he]
    exact @MeasurableSet.empty _ (cylinderEvents Δ)

theorem measurableSet_openGraph (x y : V) :
    MeasurableSet {ω : H.edgeSet → Bool | (openGraph ω).Adj x y} :=
  cylinderEvents_le_pi _ (measurableSet_openGraph_adj (Δ := Set.univ) x y fun _ ↦ Set.mem_univ _)

open scoped Classical in
/-- The edges with both ends in `F`. -/
def inner (H : SimpleGraph V) (F : Finset V) : Finset H.edgeSet := F.sym2.subtype (· ∈ H.edgeSet)

theorem mem_inner {e : H.edgeSet} : e ∈ inner H F ↔ ∀ x ∈ (e : Sym2 V), x ∈ F := by
  classical
  rw [inner, mem_subtype, mem_sym2_iff]

theorem card_inner_le (H : SimpleGraph V) (F : Finset V) :
    (inner H F).card ≤ (F.card + 1).choose 2 := by
  classical
  rw [← card_sym2, inner, card_subtype]
  exact card_filter_le _ _

open scoped Classical in
/-- The edges with at least one end in `F`. -/
def touching (H : SimpleGraph V) [H.LocallyFinite] (F : Finset V) : Finset H.edgeSet :=
  (inner H (F ∪ (boundary_finite H F).toFinset)).filter fun e ↦ ∃ x ∈ (e : Sym2 V), x ∈ F

theorem mem_touching [H.LocallyFinite] {e : H.edgeSet} :
    e ∈ touching H F ↔ ∃ x ∈ (e : Sym2 V), x ∈ F := by
  classical
  rw [touching, mem_filter, and_iff_right_iff_imp]
  rintro ⟨x, hx, hxF⟩
  refine mem_inner.mpr fun y hy ↦ mem_union.mpr (or_iff_not_imp_left.mpr fun hyF ↦ ?_)
  refine (Set.Finite.mem_toFinset _).mpr ⟨hyF, x, hxF, ?_⟩
  have hne : x ≠ y := fun h ↦ hyF (h ▸ hxF)
  have he : (e : Sym2 V) = s(x, y) := (Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩
  exact H.mem_edgeSet.mp (he ▸ e.2)

theorem inner_subset_touching [H.LocallyFinite] : inner H F ⊆ touching H F := by
  intro e he
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 V) := ⟨_, Sym2.out_fst_mem _⟩
  exact mem_touching.mpr ⟨x, hx, mem_inner.mp he x hx⟩

section Open

variable [DecidableEq V]

theorem openGraph_le_openOn (E : Finset H.edgeSet) (ω : H.edgeSet → Bool) :
    openGraph ω ≤ openGraph (openOn E ω) := by
  rintro x y ⟨h, ho⟩
  refine ⟨h, ?_⟩
  by_cases he : (⟨s(x, y), h⟩ : H.edgeSet) ∈ E
  · exact openOn_of_mem he ω
  · rw [openOn_of_notMem he, ho]

theorem exterior_openOn {E : Finset H.edgeSet} (hE : ∀ e ∈ E, ∃ x ∈ (e : Sym2 V), x ∈ F)
    (ω : H.edgeSet → Bool) : exterior (openGraph (openOn E ω)) F = exterior (openGraph ω) F := by
  ext x y
  refine and_congr_left fun ⟨hx, hy⟩ ↦ exists_congr fun h ↦ ?_
  rw [openOn_of_notMem fun he ↦ ?_]
  obtain ⟨z, hz, hzF⟩ := hE _ he
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hx hzF
  · exact hy hzF

end Open

/-- If all edges inside `F` are present, then `G` connects `F` as well as `H` does. -/
theorem connectedInside_of_inner [H.LocallyFinite] (h : ConnectedInside H F)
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

theorem connectedInside_openGraph [H.LocallyFinite] (h : ConnectedInside H F)
    {ω : H.edgeSet → Bool} (ho : ∀ e ∈ inner H F, ω e = true) :
    ConnectedInside (openGraph ω) F := by
  refine connectedInside_of_inner h fun x hx y hy hxy ↦ ⟨hxy, ho _ (mem_inner.mpr fun z hz ↦ ?_)⟩
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hx
  · exact hy

/-- If all edges at `F` are open, then the pieces next to `F` belong to one component. -/
theorem coalesces_openGraph [H.LocallyFinite] (h : ConnectedInside H F)
    {ω : H.edgeSet → Bool} (ho : ∀ e ∈ touching H F, ω e = true) :
    Coalesces H (openGraph ω) F := by
  have hF := connectedInside_openGraph h fun e he ↦ ho e (inner_subset_touching he)
  have hj {x} (hx : Boundary H F x) : ∃ y ∈ F, (openGraph ω).Reachable y x := by
    obtain ⟨y, hy, hyx⟩ := hx.2
    exact ⟨y, hy, Adj.reachable ⟨hyx, ho _ (mem_touching.mpr ⟨y, Sym2.mem_mk_left _ _, hy⟩)⟩⟩
  intro x y hx hy
  obtain ⟨u, hu, hux⟩ := hj hx.1
  obtain ⟨v, hv, hvy⟩ := hj hy.1
  exact hux.symm.trans
    (((hF u hu v hv ∅ (disjoint_empty_right _)).mono (exterior_le _ _)).trans hvy)

end Graph

end StatMech.HalfSpace
