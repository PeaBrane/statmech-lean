module

public import StatMech.Percolation.Boolean.Cells

/-! Finite measurable partitions for the Poisson failure comparison, §3. Each point
records membership in two target sets and in every ball of a finite cover. -/
@[expose] public section
noncomputable section
open Classical Filter Metric
namespace StatMech.Boolean

private theorem measurable_membership {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) :
    Measurable fun x ↦ decide (x ∈ S) := by
  apply measurable_to_bool
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_iff, Set.ofPred_mem_eq] using hS

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The index type may be chosen small even if the ambient space is in a higher universe. -/
theorem exists_mesh_at_scale (hX : TotallyBounded (Set.univ : Set X))
    {A T : Set X} (hA : MeasurableSet A) (hT : MeasurableSet T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Type) (q : X → V), Finite V ∧ (∀ v, MeasurableSet {x | q x = v}) ∧
      (∀ x y, q x = q y → (x ∈ A ↔ y ∈ A)) ∧
      (∀ x y, q x = q y → (x ∈ T ↔ y ∈ T)) ∧
      ∀ x y, q x = q y → dist x y < ε := by
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hX (ε / 2) (half_pos hε)
  let := hs.fintype
  let e := Fintype.equivFin s
  let U (i : Fin (Fintype.card s)) := ball (e.symm i).val (ε / 2)
  let q (x : X) := (decide (x ∈ A), decide (x ∈ T), fun i ↦ decide (x ∈ U i))
  have hq : Measurable q := (measurable_membership hA).prodMk <|
    (measurable_membership hT).prodMk <|
      Measurable.of_eval fun i ↦ measurable_membership isOpen_ball.measurableSet
  refine ⟨_, q, inferInstance, fun v ↦ hq (measurableSet_singleton v), ?_, ?_, ?_⟩
  · exact fun x y h ↦ decide_eq_decide.mp (congrArg Prod.fst h)
  · exact fun x y h ↦ decide_eq_decide.mp (congrArg (fun u ↦ u.2.1) h)
  intro x y h
  obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
  let i := e ⟨z, hz⟩
  have hx' : x ∈ U i := by simpa [U, i] using hx
  have hy' : y ∈ U i :=
    (decide_eq_decide.mp (congrArg (fun u ↦ u.2.2 i) h)).mp hx'
  exact (dist_triangle_right x y (e.symm i).val).trans_lt
    ((add_lt_add (mem_ball.mp hx') (mem_ball.mp hy')).trans_eq (add_halves ε))

/-- A totally bounded window admits arbitrarily fine measurable partitions that resolve both
the finite relay set and the measurable target. -/
theorem exists_mesh (hX : TotallyBounded (Set.univ : Set X))
    {A T : Set X} (hA : A.Finite) (hT : MeasurableSet T) :
    ∃ (V : ℕ → Type) (q : ∀ n, X → V n), (∀ n, Finite (V n)) ∧
      (∀ n v, MeasurableSet {x | q n x = v}) ∧
      (∀ n x y, q n x = q n y → (x ∈ A ↔ y ∈ A)) ∧
      (∀ n x y, q n x = q n y → (x ∈ T ↔ y ∈ T)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y, q n x = q n y → dist x y < ε := by
  obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose V q hV hq hqA hqT hdiam using
    fun n ↦ exists_mesh_at_scale hX hA.measurableSet hT (hr n)
  refine ⟨V, q, hV, hq, hqA, hqT, fun ε hε ↦ ?_⟩
  exact (hr0.eventually_lt_const hε).mono fun n hn x y h ↦ (hdiam n x y h).trans hn

end StatMech.Boolean
