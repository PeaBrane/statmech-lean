module

public import StatMech.Potts.Coupling

/-! A wired separator, with its bonds assigned to the outside. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} (G : Network V E)

/-- Every exterior edge misses the strict interior. Interior edges may touch the
interface. The anchor is a vertex on the exterior side of the cut. -/
structure WiredCut where
  edges : Finset E
  inside : Set V
  anchor : V
  anchor_out : anchor ∉ inside
  exterior : ∀ e, e ∉ edges → G.src e ∉ inside ∧ G.dst e ∉ inside

namespace WiredCut

variable {G} (C : G.WiredCut)

/-- Join the inside of A to the outside of B. -/
def splice (A B : Finset E) := (A ∩ C.edges) ∪ (B \ C.edges)

@[simp] theorem splice_in (A B : Finset E) :
    C.splice A B ∩ C.edges = A ∩ C.edges := by
  ext e
  by_cases h : e ∈ C.edges <;> simp [splice, h]

@[simp] theorem splice_out (A B : Finset E) :
    C.splice A B \ C.edges = B \ C.edges := by
  ext e
  by_cases h : e ∈ C.edges <;> simp [splice, h]

@[simp] theorem splice_self (A : Finset E) : C.splice A A = A := by
  ext e
  simp [splice]

@[simp] theorem splice_splice (A B D F : Finset E) :
    C.splice (C.splice A B) (C.splice D F) = C.splice A F := by
  rw [splice, splice_in, splice_out, ← splice]

/-- All interface vertices are identified by exterior open paths. -/
def Wired (A : Finset E) : Prop :=
  ∀ e ∈ C.edges,
    (G.src e ∉ C.inside → G.Linked (A \ C.edges) (G.src e) C.anchor) ∧
    (G.dst e ∉ C.inside → G.Linked (A \ C.edges) (G.dst e) C.anchor)

@[simp] theorem wired_splice (A B : Finset E) : C.Wired (C.splice A B) ↔ C.Wired B := by
  simp only [Wired, splice_out]

end WiredCut
end StatMech.Network
