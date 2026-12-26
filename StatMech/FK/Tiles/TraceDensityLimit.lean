module

public import StatMech.FK.Tiles.CapDensity

/-!
# Lower collar density under local limits

For a fixed finite reading only the probabilities of two trace events and their
intersection enter the comparison. The inequality passes to the limit even when
one of these probabilities vanishes. For a reading of the plane, cylinder
convergence is required for the law used in the original normalization.
-/

@[expose] public section
noncomputable section
open Filter Finset Real Classical MeasureTheory
open scoped Topology
namespace StatMech.Tiles.Diagram
open LocalLaw PlaneTrace

variable {M : ℕ} [NeZero M] {I R : Finset (Tile M)} {c : ℝ}
  {α : Type*} {l : Filter α} [l.NeBot] {C : α → ℝ}
  {E : α → ((Tile M → Bool) → ℝ) → ℝ}

/-- A limit of lower trace comparisons retains the limiting multiplicative cost.
All real tests on this fixed finite switch space are bounded. -/
theorem TraceLower.of_tendsto {F : ((Tile M → Bool) → ℝ) → ℝ}
    (hE : ∀ X, Tendsto (fun j ↦ E j X) l (𝓝 (F X))) (hC : Tendsto C l (𝓝 c))
    (h : ∀ᶠ j in l, TraceLower (E j) I R (C j)) : TraceLower F I R c := by
  intro η ξ
  let X := fun τ ↦ if switchTrace I τ = ξ then (1 : ℝ) else 0
  let Y := fun τ ↦ if switchTrace Rᶜ τ = η then (1 : ℝ) else 0
  let Z := fun τ ↦ if switchTrace Rᶜ τ = η ∧ switchTrace I τ = ξ then (1 : ℝ) else 0
  exact le_of_tendsto_of_tendsto ((hE X).mul (hE Y)) (hC.mul (hE Z))
    (h.mono fun _ hj ↦ hj η ξ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {χ : Ω → Tile M → Bool}

/-- Transfer the comparison to the joint marginal of a measurable switch reading. -/
theorem LowerDensity.of_tendsto (hχ : Measurable χ)
    (hE : ∀ X, Tendsto (fun j ↦ E j X) l (𝓝 (∫ ω, X (χ ω) ∂μ)))
    (hC : Tendsto C l (𝓝 (exp c))) (h : ∀ᶠ j in l, TraceLower (E j) I R (C j)) :
    LowerDensity (switchMarginal μ χ) I R c := by
  refine lowerDensity_iff.mpr (TraceLower.of_tendsto (E := E) ?_ hC h)
  intro X
  simpa only [switchMarginal_integral hχ] using hE X

/-- For finite laws it suffices to know convergence of the individual pattern masses. -/
theorem LowerDensity.of_tendsto_events {w : α → (Tile M → Bool) → ℝ} (hχ : Measurable χ)
    (hw : ∀ τ, Tendsto (fun j ↦ w j τ) l (𝓝 (μ.real {ω | χ ω = τ})))
    (hC : Tendsto C l (𝓝 (exp c))) (h : ∀ᶠ j in l, TraceLower (mean (w j)) I R (C j)) :
    LowerDensity (switchMarginal μ χ) I R c := by
  refine LowerDensity.of_tendsto hχ (E := fun j ↦ mean (w j)) ?_ hC h
  intro X
  rw [switchMarginal_integral hχ]
  refine tendsto_finsetSum univ fun τ _ ↦ ?_
  rw [switchMarginal, map_measureReal_apply hχ (measurableSet_singleton τ)]
  exact (hw τ).mul_const _

variable {ν : Measure Plane} [IsProbabilityMeasure ν] {U : Finset (ℤ × ℤ)} {N : α → ℕ}

/-- Read a fixed finite set of coordinates in the periodic extensions of the tori.
The same finite reading, including its deterministic padding, is used in the limit. -/
theorem LowerDensity.of_cutoff {P : (j : α) → ((Tile (N j) → Bool) → ℝ) → ℝ}
    (hP : Converges l N P (fun f ↦ ∫ ω, f ω ∂ν)) (hC : Tendsto C l (𝓝 (exp c)))
    (h : ∀ᶠ j in l, TraceLower (fun X ↦ P j (X ∘ cutoffReading M U ∘ periodic)) I R (C j)) :
    LowerDensity (switchMarginal ν (cutoffReading M U)) I R c := by
  refine LowerDensity.of_tendsto (measurable_cutoffReading M U)
    (E := fun j X ↦ P j (X ∘ cutoffReading M U ∘ periodic)) ?_ hC h
  intro X
  apply hP (X ∘ cutoffReading M U)
  refine ⟨U, fun ω η he ↦ congrArg X ?_⟩
  exact congrArg (fun g ↦ Function.extend (fun x : ↥U ↦ tile M x.val) g (fun _ ↦ false))
    (funext fun x : ↥U ↦ he x.val x.property)

omit [NeZero M] in
private theorem cutoff_trace_eq {L b : ℕ} {J : Finset (Tile L)}
    (hu : U ⊆ box b) (hM : 2 * b < M) (h : ∀ x ∈ U, tile M x ∈ I → tile L x ∈ J)
    (τ : Tile L → Bool) :
    switchTrace I (cutoffReading M U (periodic (switchTrace J τ))) =
      switchTrace I (cutoffReading M U (periodic τ)) := by
  funext t
  by_cases ht : t ∈ I
  · simp only [switchTrace, ite_eq_left ht]
    by_cases hx : ∃ x : ↥U, tile M x.val = t
    · obtain ⟨x, rfl⟩ := hx
      rw [cutoffReading_apply hu hM _ x.property, cutoffReading_apply hu hM _ x.property]
      exact ite_eq_left (h x.val x.property ht)
    simp only [cutoffReading, Function.extend_apply' _ _ t hx]
  simp [switchTrace, ht]

variable [∀ j, NeZero (N j)] {D : ∀ j, Diagram (N j)}
  {cap : ∀ j, Flag (N j) → Flag (N j)} {lam : ℝ} {b : ℕ}

/-- A lower bound on the full capped tori passes to the original finite reading.
Only the observed coordinates on each side need to lie on that side in the larger torus. -/
theorem LowerDensity.of_cap_tori {J S : ∀ j, Finset (Tile (N j))}
    (hu : U ⊆ box b) (hM : 2 * b < M)
    (hP : Converges l N (fun j ↦ (D j).capMean lam (cap j)) (fun f ↦ ∫ ω, f ω ∂ν))
    (hC : Tendsto C l (𝓝 (exp c)))
    (hi : ∀ᶠ j in l, ∀ x ∈ U, tile M x ∈ I → tile (N j) x ∈ J j)
    (ho : ∀ᶠ j in l, ∀ x ∈ U, tile M x ∈ Rᶜ → tile (N j) x ∈ (S j)ᶜ)
    (h : ∀ᶠ j in l, TraceLower ((D j).capMean lam (cap j)) (J j) (S j) (C j)) :
    LowerDensity (switchMarginal ν (cutoffReading M U)) I R c := by
  refine LowerDensity.of_cutoff hP hC ?_
  filter_upwards [hi, ho, h] with j hi' ho' hj
  exact hj.cap_reading (cutoffReading M U ∘ periodic)
    (cutoff_trace_eq hu hM hi') (cutoff_trace_eq hu hM ho')

private theorem near_of_lifted_box {L K r : ℕ} {z x : ℤ × ℤ}
    (hz : z ∈ box b) (hx : x ∈ box b) (hL : 2 * (b + r) < L)
    (h : Near r (tile L z) (tile L x)) : Near r (tile K z) (tile K x) := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  have ex : x = (z.1 + u, z.2 + v) := by
    apply tile_injOn hL
    · simp only [mem_coe, box, mem_product, mem_Icc] at hx ⊢
      omega
    · simp only [mem_coe, box, mem_product, mem_Icc] at hz ⊢
      rw [abs_le] at hu hv
      omega
    simpa only [tile, move, Int.cast_add] using he
  exact ⟨u, v, hu, hv, by rw [ex]; simp only [tile, move, Int.cast_add]⟩

/-- At either a point or a tip, fixed cutoffs and a growing period suffice for both
coordinate inclusions. The finite comparisons concern the original capped diagrams. -/
theorem LowerDensity.of_cap_boxes {i : Tile M ⊕ Flag M} {q s : ℕ} {z : ℤ × ℤ}
    (hu : U ⊆ box b) (hz : z ∈ box b) (hi : rootCenter i = tile M z)
    (hM : 2 * (b + q) < M) (grows : Tendsto N l atTop)
    (hP : Converges l N (fun j ↦ (D j).capMean lam (cap j)) (fun f ↦ ∫ ω, f ω ∂ν))
    (hC : Tendsto C l (𝓝 (exp c)))
    (h : ∀ᶠ j in l, TraceLower ((D j).capMean lam (cap j))
      (cutoffBox q (.inl (tile (N j) z))) (pointBox s (tile (N j) z)) (C j)) :
    LowerDensity (switchMarginal ν (cutoffReading M U)) (cutoffBox q i)
      (pointBox s (rootCenter i)) c := by
  refine LowerDensity.of_cap_tori hu (by omega) hP hC ?_ ?_ h
  · refine Eventually.of_forall fun j x hx hx' ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
    have ht := (mem_filter.mp hx').2
    rw [hi] at ht
    exact near_of_lifted_box hz (hu hx) hM ht
  filter_upwards [grows.eventually (eventually_gt_atTop (2 * (b + (2 * s - 1))))] with j hj
  intro x hx hx'
  rw [mem_compl, hi] at hx'
  exact mem_compl.mpr fun ht ↦ hx' (mem_filter.mpr ⟨mem_univ _,
    near_of_lifted_box hz (hu hx) hj (near_of_pointBox ht)⟩)

end StatMech.Tiles.Diagram
