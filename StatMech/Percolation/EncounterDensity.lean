module

public import StatMech.Percolation.EncounterDensity.Geometry
public import StatMech.Percolation.Encounter
public import StatMech.CMR.Coalescence.Measurable
public import StatMech.Percolation.InvariantTail.Graph
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A stationary random nearest-neighbour subgraph of the lattice has almost surely
no internally connected encounter box. This form of the two-ends bound suffices
when the modification in the coalescence argument fills the entire box. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory SimpleGraph StatMech.InvariantTail
namespace StatMech.CMR.BK

open Packing

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {τ : (Fin d → ℤ) → Ω → Ω}

open Classical in
/-- Expected counts on the coarse grid bound the probability of a single encounter. -/
theorem measure_eq_zero_of_packing (hμ : ∀ t, MeasurePreserving (τ t) μ μ)
    {s : Set Ω} (hs : MeasurableSet s) (r : ℕ)
    (hb : ∀ n, ∀ᵐ ω ∂μ,
      ((grid d n).filter fun a ↦ τ (shift r a) ω ∈ s).card ≤ (shell d r n).card) :
    μ s = 0 := by
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm ?_ measureReal_nonneg
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (shell_ratio d r) fun n ↦ ?_
  have hpos : 0 < ((grid d n).card : ℝ) := by rw [card_grid]; positivity
  apply (le_div_iff₀ hpos).mpr
  let X (a : Fin d → ℤ) : Ω → ℝ := (τ (shift r a) ⁻¹' s).indicator 1
  have hX (a) (_ : a ∈ grid d n) : Integrable (X a) μ :=
    (integrable_const (1 : ℝ)).indicator (hs.preimage (hμ _).measurable)
  have hE (a) : ∫ ω, X a ω ∂μ = μ.real s :=
    (integral_indicator_one (hs.preimage (hμ _).measurable)).trans
      ((hμ _).measureReal_preimage hs.nullMeasurableSet)
  calc
    _ = ∫ ω, ∑ a ∈ grid d n, X a ω ∂μ := by
      rw [integral_finsetSum _ hX]
      simp [hE, mul_comm]
    _ ≤ ∫ _ : Ω, ((shell d r n).card : ℝ) ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ hX) (integrable_const _) ?_
      filter_upwards [hb n] with ω hω
      simp only [X, Set.indicator, Set.mem_preimage, Pi.one_apply, sum_boole]
      exact Nat.cast_le.mpr hω
    _ = _ := by simp

theorem measurable_connectedInside {V : Type*} [Countable V] {G : Ω → SimpleGraph V}
    (hG : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) (B : Finset V) :
    Measurable fun ω ↦ ConnectedInside (G ω) B := by
  refine Measurable.forall fun x ↦ measurable_const.imp <|
    Measurable.forall fun y ↦ measurable_const.imp <|
    Measurable.forall fun C ↦ measurable_const.imp ?_
  exact measurable_reachable (measurableSet_exterior_adj (G := G) (B := C)
    (fun x y _ _ ↦ hG x y)) x y

section Transport

variable {G H : SimpleGraph (Fin d → ℤ)} {t : Fin d → ℤ} {B : Finset (Fin d → ℤ)}
  (ht : ∀ x y, G.Adj x y ↔ H.Adj (x + t) (y + t))

include ht

private theorem ext_iff {C D : Finset (Fin d → ℤ)} (h : ∀ x, x ∈ C ↔ x + t ∈ D)
    (x y : Fin d → ℤ) :
    (exterior G C).Adj x y ↔ (exterior H D).Adj (x + t) (y + t) :=
  and_congr (ht x y) (and_congr (not_congr (h x)) (not_congr (h y)))

theorem ConnectedInside.translate (hc : ConnectedInside G B) :
    ConnectedInside H (Packing.translate B t) := by
  intro u hu v hv C hC
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  let D := Packing.translate C (-t)
  have h (x) : x ∈ D ↔ x + t ∈ C := by
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      simpa
    · exact fun hx ↦ mem_image.mpr ⟨x + t, hx, by simp⟩
  have hd : Disjoint B D := disjoint_left.mpr fun b hb hD ↦
    disjoint_left.mp hC (mem_image_of_mem _ hb) ((h b).mp hD)
  let e := shiftIso t (ext_iff ht h)
  exact (Iso.reachable_iff (φ := e)).mpr (hc x hx y hy D hd)

theorem TwoEnds.of_translate (he : TwoEnds H (translate B t)) : TwoEnds G B := by
  have h (x) : x ∈ B ↔ x + t ∈ translate B t := by simp [translate]
  let e := shiftIso t (ext_iff ht h)
  let f := shiftIso t ht
  intro x y z hx hy hz hxy hyz
  have hr := he (e x) (e y) (e z) ((infiniteAt_iff e x).mpr hx)
    ((infiniteAt_iff e y).mpr hy) ((infiniteAt_iff e z).mpr hz)
    ((Iso.reachable_iff (φ := f)).mpr hxy) ((Iso.reachable_iff (φ := f)).mpr hyz)
  simpa only [Iso.reachable_iff] using hr

end Transport

/-- Almost surely, if a given finite box is internally connected, then it cannot
separate three infinite pieces of one component. No ergodicity assumption is needed. -/
theorem ae_twoEnds_of_connectedInside {G : Ω → SimpleGraph (Fin d → ℤ)}
    {H : SimpleGraph (Fin d → ℤ)} (hH : ∀ x y, H.Adj x y → ∀ i, |x i - y i| ≤ 1)
    (hle : ∀ᵐ ω ∂μ, G ω ≤ H) (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y})
    (hμ : ∀ t, MeasurePreserving (τ t) μ μ)
    (ht : ∀ t ω x y, (G (τ t ω)).Adj x y ↔ (G ω).Adj (x + t) (y + t))
    (B : Finset (Fin d → ℤ)) : ∀ᵐ ω ∂μ, ConnectedInside (G ω) B → TwoEnds (G ω) B := by
  classical
  obtain ⟨r, hr⟩ := bounded B
  rw [ae_iff]
  apply measure_eq_zero_of_packing hμ
    (((measurable_connectedInside hm B).imp (measurable_twoEnds hm B)).not.setOf) r
  intro n
  filter_upwards [hle] with ω hω
  let C := fun a ↦ translate B (shift r a)
  have active (s : Set Ω) {a} (ha : a ∈ (grid d n).filter fun b ↦ τ (shift r b) ω ∈ s) :
      a ∈ grid d n ∧ τ (shift r a) ω ∈ s := mem_filter.mp ha
  apply encounter_bound hω _ C (cube d r n)
  · exact fun _ ha ↦ translate_subset hr (active _ ha).1
  · rintro y ⟨hy, x, hx, hxy⟩
    exact mem_shell hx hy (hH x y hxy)
  · exact fun _ _ _ _ h ↦ translate_disjoint hr h
  · intro a ha
    exact ConnectedInside.translate (ht _ ω) (not_imp.mp (active _ ha).2).1
  · intro a ha he
    exact (not_imp.mp (active _ ha).2).2 (TwoEnds.of_translate (ht _ ω) he)

end StatMech.CMR.BK
