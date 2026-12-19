module

public import StatMech.CMR.LocalLimit
public import StatMech.Percolation.InvariantTail

/-! Observation σ-fields of finite windows in a random labelled graph. -/
@[expose] public section
noncomputable section
open MeasureTheory StatMech.CMR
namespace StatMech.InvariantTail

variable {Ω V : Type*} (q : Ω → V → Bool) (b : Ω → SimpleGraph V)

/-- Observe overlaps and all blue adjacencies with both endpoints in the window. -/
@[instance_reducible] def window (K : Finset V) : MeasurableSpace Ω where
  MeasurableSet' E := ∃ P, LocalOn K P ∧ E = {ω | P (q ω) (b ω)}
  measurableSet_empty := ⟨fun _ _ => False, fun _ _ _ _ _ _ => Iff.rfl, rfl⟩
  measurableSet_compl := by
    rintro E ⟨P, hP, rfl⟩
    exact ⟨fun u v => ¬ P u v, fun _ _ _ _ hu hv => not_congr (hP _ _ _ _ hu hv), rfl⟩
  measurableSet_iUnion := by
    intro E hE
    choose P hP he using hE
    refine ⟨fun u v => ∃ i, P i u v, fun _ _ _ _ hu hv => ?_, ?_⟩
    · exact exists_congr fun i => hP i _ _ _ _ hu hv
    · ext ω
      simp only [Set.mem_iUnion, he, Set.mem_ofPred_eq]

theorem window_mono : Monotone (window q b) := by
  rintro K L hKL E ⟨P, hP, rfl⟩
  exact ⟨P, fun u v u' v' hu hv => hP u v u' v' (fun x hx => hu x (hKL hx))
    (fun x hx y hy => hv x (hKL hx) y (hKL hy)), rfl⟩

variable [m : MeasurableSpace Ω] {q b}
  (hq : ∀ x, Measurable fun ω => q ω x)
  (hb : ∀ x y, MeasurableSet {ω | (b ω).Adj x y})

include hq hb in
theorem measurableSet_localOn (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop)
    (hP : LocalOn K P) : MeasurableSet {ω | P (q ω) (b ω)} := by
  classical
  let obs : Ω → (K → Bool) × (K → K → Bool) := fun ω =>
    (fun x => q ω x, fun x y => decide ((b ω).Adj x y))
  have hm : Measurable obs := by
    refine Measurable.prodMk (Measurable.of_eval fun x => hq x)
      (Measurable.of_eval fun x => Measurable.of_eval fun y => ?_)
    apply measurable_to_bool
    simpa [Set.preimage] using hb x y
  let E := {ω | P (q ω) (b ω)}
  have he : E = obs ⁻¹' (obs '' E) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hw, heq⟩
    refine (hP (q ω') (b ω') (q ω) (b ω) ?_ ?_).mp hw
    · exact fun x hx => congrFun (congrArg Prod.fst heq) ⟨x, hx⟩
    · intro x hx y hy
      simpa [obs] using congrFun (congrFun (congrArg Prod.snd heq) ⟨x, hx⟩) ⟨y, hy⟩
  change MeasurableSet E
  rw [he]
  exact hm (Set.to_countable _).measurableSet

include hq hb in
theorem window_le (K : Finset V) : window q b K ≤ m := by
  rintro E ⟨P, hP, rfl⟩
  exact measurableSet_localOn hq hb K P hP

end StatMech.InvariantTail
