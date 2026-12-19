module

public import StatMech.CMR.Annealed
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Local convergence of finite CMR laws. Only observed overlaps and blue
adjacencies are needed. A finite model may identify distant lattice vertices. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
namespace StatMech.CMR

variable {V : Type*}

/-- A finite observation of a labelled graph. -/
def LocalOn (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop) : Prop :=
  ∀ q b q' b', (∀ x ∈ K, q x = q' x) →
    (∀ x ∈ K, ∀ y ∈ K, b.Adj x y ↔ b'.Adj x y) → (P q b ↔ P q' b')

/-- Finite graph with a projection from the ambient vertex set. -/
structure LocalVolume (V : Type*) where
  T : Type
  E : Type
  [ft : Fintype T]
  [fe : Fintype E]
  [dt : DecidableEq T]
  [de : DecidableEq E]
  G : Network T E
  π : V → T

attribute [instance] LocalVolume.ft LocalVolume.fe LocalVolume.dt LocalVolume.de

namespace LocalVolume
variable (F : LocalVolume V) (H : SimpleGraph V)

def Hits (x y : V) (e : F.E) : Prop :=
  (F.G.src e = F.π x ∧ F.G.dst e = F.π y) ∨ (F.G.dst e = F.π x ∧ F.G.src e = F.π y)

def graph (A : Finset F.E) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ∃ e ∈ A, F.Hits x y e
  symm := by
    constructor
    rintro x y ⟨h, e, he, hxy⟩
    exact ⟨h.symm, e, he, hxy.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

structure Faithful (K : Finset V) : Prop where
  inj : Set.InjOn F.π (K : Set V)
  edge : ∀ x ∈ K, ∀ y, H.Adj x y → ∃ e, F.Hits x y e
  lift : ∀ x ∈ K, ∀ e, (F.G.src e = F.π x ∨ F.G.dst e = F.π x) →
    ∃ y, H.Adj x y ∧ F.Hits x y e

def Bounded (D : ℕ) : Prop :=
  ∀ t : F.T, (univ.filter fun e => F.G.src e = t ∨ F.G.dst e = t).card ≤ D

def prob (β : ℝ) (P : (V → Bool) → SimpleGraph V → Prop) : ℝ := by
  classical
  exact (∑ σ, ∑ τ, ∑ η, ∑ A,
    if P (fun x => σ (F.π x) ^^ τ (F.π x)) (F.graph H A)
    then annealedMass F.G β η σ τ A else 0) / Fintype.card (F.E → Bool)

end LocalVolume

/-- Local weak limit along growing volumes with uniformly bounded degrees. -/
structure LocalLimit {Ω : Type*} [MeasurableSpace Ω] (H : SimpleGraph V) (β : ℝ) (D : ℕ)
    (μ : Measure Ω) (q : Ω → V → Bool) (b : Ω → SimpleGraph V) where
  vol : ℕ → LocalVolume V
  bounded : ∀ᶠ n in atTop, (vol n).Bounded D
  faithful : ∀ K : Finset V, ∀ᶠ n in atTop, (vol n).Faithful H K
  conv : ∀ (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop), LocalOn K P →
    Tendsto (fun n => (vol n).prob H β P) atTop (nhds (μ.real {ω | P (q ω) (b ω)}))

end StatMech.CMR
