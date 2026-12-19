module

public import OAI.Probability.CriticalZ3.HyperedgeComparison
public import Mathlib.Topology.MetricSpace.Basic

/-! Site percolation and finite partitions of a bounded window.
We allow a threshold relation touching the boundary of its closed range. -/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.Boolean

variable {X V : Type*}

def hits (R : X → X → Prop) (S : Set X) (o : X) (T : Set X) : Prop :=
  ∃ y ∈ T, Relation.ReflTransGen (fun x z => x ∈ S ∧ z ∈ S ∧ R x z) o y

def site (R : V → V → Prop) (ω : V → Bool) (o : V) (T : Set V) : Prop :=
  hits R {v | ω v = true} o T

def occupied (q : X → V) (S : Set X) : V → Bool :=
  fun v => decide (v ∈ q '' S)

/-- Two cells are adjacent whenever any possible pair of occupants could be adjacent. -/
def near (q : X → V) (R : X → X → Prop) (i j : V) : Prop :=
  ∃ x y, q x = i ∧ q y = j ∧ R x y

def coarse (q : X → V) (R : X → X → Prop) (S : Set X) (o : X) (T : Set X) : Prop :=
  site (near q R) (occupied q S) (q o) (q '' T)

end StatMech.Boolean
