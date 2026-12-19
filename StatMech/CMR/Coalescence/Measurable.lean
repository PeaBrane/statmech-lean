module

public import StatMech.CMR.Coalescence.Label
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import OAI.Probability.CriticalZ3.Basic

/-! The two exterior events in the coalescence argument depend measurably
on the exterior edge indicators alone. -/
@[expose] public section
noncomputable section
open SimpleGraph
namespace StatMech.CMR.BK

variable {V Ω α : Type*} [MeasurableSpace Ω] {G : Ω → SimpleGraph V}

theorem measurableSet_exterior_adj {B : Finset V}
    (hG : ∀ x y, x ∉ B → y ∉ B → MeasurableSet {ω | (G ω).Adj x y})
    (x y : V) : MeasurableSet {ω | (exterior (G ω) B).Adj x y} := by
  change MeasurableSet {ω | (G ω).Adj x y ∧ x ∉ B ∧ y ∉ B}
  by_cases h : x ∉ B ∧ y ∉ B
  · exact (hG x y h.1 h.2).inter (MeasurableSet.const _)
  · simp only [h, and_false]
    exact MeasurableSet.const _

theorem measurableSet_colourGraph_adj {q : Ω → V → α} {a : α}
    (hG : ∀ x y, MeasurableSet {ω | (G ω).Adj x y})
    (hq : ∀ x, MeasurableSet {ω | q ω x = a}) (x y : V) :
    MeasurableSet {ω | (colourGraph (G ω) (q ω) a).Adj x y} :=
  (hG x y).inter ((hq x).inter (hq y))

variable [Countable V] (hG : ∀ x y, MeasurableSet {ω | (G ω).Adj x y})

include hG in
theorem measurable_reachable (x y : V) : Measurable fun ω => (G ω).Reachable x y := by
  simp_rw [reachable_iff_reflTransGen]
  exact measurableSet_setOfPred.mp
    (OAI.CriticalZ3.measurableSet_rtg (fun ω => (G ω).Adj) hG x y)

include hG in
theorem measurable_infiniteAt (x : V) : Measurable fun ω => InfiniteAt (G ω) x :=
  measurableSet_setOfPred.mp (OAI.CriticalZ3.measurableSet_infinite_fiber
    (fun ω y => (G ω).Reachable x y) (fun y => (measurable_reachable hG x y).setOf))

include hG in
theorem measurable_atMostOne : Measurable fun ω => AtMostOne (G ω) :=
  Measurable.forall fun x => Measurable.forall fun y =>
    (measurable_infiniteAt hG x).imp <| (measurable_infiniteAt hG y).imp
      (measurable_reachable hG x y)

include hG in
theorem measurable_twoEnds (B : Finset V) : Measurable fun ω => TwoEnds (G ω) B := by
  have hE := measurableSet_exterior_adj (B := B) (G := G) (fun x y _ _ => hG x y)
  exact Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun z =>
    (measurable_infiniteAt hE x).imp <| (measurable_infiniteAt hE y).imp <|
    (measurable_infiniteAt hE z).imp <| (measurable_reachable hG x y).imp <|
    (measurable_reachable hG y z).imp <| (measurable_reachable hE x y).or <|
    (measurable_reachable hE y z).or (measurable_reachable hE x z)

variable (H : SimpleGraph V) {B : Finset V}
  (hExt : ∀ x y, x ∉ B → y ∉ B → MeasurableSet {ω | (G ω).Adj x y})

include hExt in
theorem measurable_arm (x : V) : Measurable fun ω => Arm H (G ω) B x :=
  measurable_const.and (measurable_infiniteAt (measurableSet_exterior_adj hExt) x)

include hExt in
theorem measurable_noThree : Measurable fun ω => NoThree H (G ω) B := by
  have hE := measurableSet_exterior_adj hExt
  exact Measurable.forall fun x => Measurable.forall fun y => Measurable.forall fun z =>
    (measurable_arm H hExt x).imp <| (measurable_arm H hExt y).imp <|
    (measurable_arm H hExt z).imp <| (measurable_reachable hE x y).or <|
    (measurable_reachable hE y z).or (measurable_reachable hE x z)

include hExt in
theorem measurable_allTouch : Measurable fun ω => AllTouch H (G ω) B := by
  have hE := measurableSet_exterior_adj hExt
  exact Measurable.forall fun x => (measurable_infiniteAt hE x).imp <|
    Measurable.exists fun y => measurable_const.and (measurable_reachable hE x y)

end StatMech.CMR.BK
