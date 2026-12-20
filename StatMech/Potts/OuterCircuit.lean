module

public import StatMech.Potts.ExteriorTarget

/-!
# Outer circuit and the unique charged exterior cluster

Under global neutrality a nonzero exterior charge forces a full connection between
an inner and an outer mark. The outer circuit joins the escaping exterior components,
so every other exterior component retains its outer marks and has charge zero.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E I J C : Type*} (G : Network V E)

/-- The full cluster meets an inner mark or a different marked exterior component. -/
def ExteriorEscape (Eout : Finset E) (x : I → V) (y : J → V) (A : Finset E) (j : J) : Prop :=
  (∃ i, G.Linked A (x i) (y j)) ∨
    ∃ l, G.Linked A (y l) (y j) ∧ ¬ G.Linked (A ∩ Eout) (y l) (y j)

/-- The geometric consequence of an outer circuit needed for the charged target. -/
def OuterCircuit (Eout : Finset E) (x : I → V) (y : J → V) (A : Finset E) : Prop :=
  ∀ j l, G.ExteriorEscape Eout x y A j → G.ExteriorEscape Eout x y A l →
    G.Linked (A ∩ Eout) (y j) (y l)

variable [Fintype I] [Fintype J] [CommRing C] {Eout A : Finset E}
  {x : I → V} {a : I → C} {y : J → V} {b : J → C} {k : C} {B : Set V}

private theorem isolated_charge_zero (j : J) (hj : ¬ G.ExteriorEscape Eout x y A j)
    (hH : ∀ c : G.Cluster A, fiberCharge (G.block A ∘ x) a c +
      fiberCharge (G.block A ∘ y) b c = 0) :
    fiberCharge (G.block (A ∩ Eout) ∘ y) b (G.block (A ∩ Eout) (y j)) = 0 := by
  have hx (i : I) : G.block A (x i) ≠ G.block A (y j) :=
    fun h ↦ hj (.inl ⟨i, h⟩)
  have hy (l : J) : G.block A (y l) = G.block A (y j) ↔
      G.block (A ∩ Eout) (y l) = G.block (A ∩ Eout) (y j) :=
    ⟨fun h ↦ by_contra fun hn ↦ hj (.inr ⟨l, h, hn⟩),
      fun h ↦ congrArg (G.coarsenCluster (inter_subset_left (s₁ := A) (s₂ := Eout))) h⟩
  simpa [fiberCharge, hx, hy] using hH (G.block A (y j))

/-- An inner component with no path to the boundary cannot change its marked
fiber in the full graph when every escape must hit that boundary. -/
theorem interiorNeutral_of_separation {boundary : Set V}
    (hsep : ∀ j, G.ExteriorEscape Eout x y A j →
      ∃ z ∈ boundary, G.Linked (A ∩ Eout) (y j) z)
    (hH : ∀ c : G.Cluster A, fiberCharge (G.block A ∘ x) a c +
      fiberCharge (G.block A ∘ y) b c = 0) :
    G.interiorNeutral y b Eout boundary A := by
  intro c hc
  by_cases h : ∃ j, G.block (A ∩ Eout) (y j) = c
  · obtain ⟨j, rfl⟩ := h
    apply G.isolated_charge_zero j _ hH
    intro he
    obtain ⟨z, hz, heq⟩ := hsep j he
    exact hc z hz (Eq.symm heq)
  push Not at h
  simp [fiberCharge, h]

variable [Fintype V]

/-- Global neutrality and the outer circuit imply a connection from the inner box to
the unique exterior cluster of nonzero charge. -/
theorem hitsExteriorTarget_of_outerCircuit (hx : ∀ i, x i ∈ B) (hb : ∑ j, b j = k)
    (hk : k ≠ 0) (hc : G.OuterCircuit Eout x y A)
    (hH : ∀ c : G.Cluster A, fiberCharge (G.block A ∘ x) a c +
      fiberCharge (G.block A ∘ y) b c = 0) :
    G.hitsExteriorTarget Eout y b k B A := by
  obtain ⟨d, hd⟩ : ∃ d, fiberCharge (G.block A ∘ y) b d ≠ 0 := by
    by_contra! he
    apply hk
    rw [← hb, ← sum_fiberwise univ (G.block A ∘ y) b]
    exact sum_eq_zero fun d _ ↦ he d
  obtain ⟨i, hi⟩ : ∃ i, G.block A (x i) = d := by
    by_contra! he
    exact hd (by simpa [fiberCharge, he] using hH d)
  obtain ⟨j, hj⟩ : ∃ j, G.block A (y j) = d := by
    by_contra! he
    exact hd (by simp [fiberCharge, he])
  have hij : G.Linked A (x i) (y j) := hi.trans hj.symm
  refine ⟨x i, hx i, y j, ?_, hij⟩
  have hzero (c : G.Cluster (A ∩ Eout)) (hne : G.block (A ∩ Eout) (y j) ≠ c) :
      fiberCharge (G.block (A ∩ Eout) ∘ y) b c = 0 := by
    by_cases hm : ∃ l, G.block (A ∩ Eout) (y l) = c
    · obtain ⟨l, rfl⟩ := hm
      exact G.isolated_charge_zero l (fun hl ↦ hne (hc j l (.inl ⟨i, hij⟩) hl)) hH
    push Not at hm
    simp [fiberCharge, hm]
  rw [G.mem_exteriorTarget_iff Eout y b k hb]
  refine ⟨fun hz ↦ hk ?_, hzero⟩
  rw [← hb, ← sum_fiberwise univ (G.block (A ∩ Eout) ∘ y) b]
  refine sum_eq_zero fun c _ ↦ ?_
  rcases eq_or_ne (G.block (A ∩ Eout) (y j)) c with rfl | hne
  · exact hz
  · exact hzero c hne

end StatMech.Network
