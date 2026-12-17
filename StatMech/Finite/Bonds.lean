module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Logic.Relation

/-! A finite bond set in an edge-indexed graph. Parallel edges and loops are allowed. -/
@[expose] public section
noncomputable section
open Classical
namespace StatMech

structure Network (V E : Type*) where
  src : E → V
  dst : E → V

namespace Network

variable {V E C : Type*} (G : Network V E) (A : Finset E)

def step (x y : V) : Prop := ∃ e ∈ A, G.src e = x ∧ G.dst e = y

/-- Orientation is forgotten by taking the equivalence closure of the open edges. -/
def components : Setoid V :=
  ⟨Relation.EqvGen (G.step A), Relation.EqvGen.is_equivalence _⟩

abbrev Cluster := Quotient (G.components A)

def block (x : V) : G.Cluster A := Quotient.mk _ x

def Linked (x y : V) : Prop := G.block A x = G.block A y

def Compatible (σ : V → C) : Prop := ∀ e ∈ A, σ (G.src e) = σ (G.dst e)

theorem edge_linked {e : E} (he : e ∈ A) : G.Linked A (G.src e) (G.dst e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩)

theorem eq_of_compatible {σ : V → C} (h : G.Compatible A σ) {x y : V}
    (hxy : G.Linked A x y) : σ x = σ y := by
  have r : Relation.EqvGen (G.step A) x y := Quotient.exact hxy
  clear hxy
  induction r with
  | rel x y hr =>
    obtain ⟨e, he, rfl, rfl⟩ := hr
    exact h e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

theorem linked_mono {B : Finset E} (h : A ⊆ B) {x y : V}
    (hxy : G.Linked A x y) : G.Linked B x y :=
  G.eq_of_compatible A (σ := G.block B) (fun _ he => G.edge_linked B (h he)) hxy

/-- An assignment of colors to clusters, including singletons, is precisely a compatible spin. -/
def colorEquiv (C : Type*) : (G.Cluster A → C) ≃ {σ : V → C // G.Compatible A σ} where
  toFun f := ⟨fun x => f (G.block A x), fun _ h => congrArg f (G.edge_linked A h)⟩
  invFun σ := Quotient.lift σ.val (fun _ _ h =>
    G.eq_of_compatible A σ.property (Quotient.sound h))
  left_inv f := by
    funext b
    exact Quotient.inductionOn b (fun _ => rfl)
  right_inv _ := rfl

variable [Fintype V]

def count : ℕ := Fintype.card (G.Cluster A)

theorem count_compatible (C : Type*) [Fintype C] :
    Fintype.card {σ : V → C // G.Compatible A σ} = Fintype.card C ^ G.count A := by
  rw [← Fintype.card_congr (G.colorEquiv A C), Fintype.card_fun]
  rfl

theorem count_anti {B : Finset E} (h : A ⊆ B) : G.count B ≤ G.count A := by
  let f : G.Cluster A → G.Cluster B :=
    Quotient.lift (G.block B) (fun _ _ hxy => G.linked_mono A h (Quotient.sound hxy))
  apply Fintype.card_le_of_surjective f
  intro b
  refine Quotient.inductionOn b ?_
  exact fun x => ⟨G.block A x, rfl⟩

end Network
end StatMech
