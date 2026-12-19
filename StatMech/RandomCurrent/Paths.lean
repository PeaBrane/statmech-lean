module

public import StatMech.RandomCurrent.Common

/-! A pair of sources can be switched along open bonds precisely when they are connected.
The path gives one implication. A coloring constant on each cluster gives the converse. -/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.RandomCurrent

variable {V E : Type*}

theorem bit_add_self (a : Bit) : a + a = 0 := ZModModule.add_self a

@[simp] theorem pair_self (x : V) : pair x x = 0 := by
  funext σ
  exact bit_add_self (σ x)

theorem pair_comm (x y : V) : pair x y = pair y x := by
  funext σ
  exact add_comm (σ x) (σ y)

theorem pair_add_pair (x y z : V) : pair x y + pair y z = pair x z := by
  funext σ
  exact ZModModule.add_add_add_cancel (σ x) (σ y) (σ z)

@[simp] theorem pair_add_self (x y : V) : pair x y + pair x y = 0 := by
  funext σ
  exact bit_add_self (pair x y σ)

variable [Fintype E] (G : Network V E)

@[simp] theorem flux_zero : flux G 0 = 0 := by
  funext σ
  simp [flux]

theorem flux_add (p q : E → Bit) : flux G (p + q) = flux G p + flux G q := by
  funext σ
  simp only [flux, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem flux_single [DecidableEq E] (e : E) :
    flux G (Pi.single e 1) = pair (G.src e) (G.dst e) := by
  funext σ
  simp [flux, Pi.single_apply, ite_mul, pair]

variable (A : Finset E)

/-- A coloring constant on each cluster detects no source from a flow supported on the bonds. -/
theorem flux_apply_eq_zero {p : E → Bit} (hp : ∀ e, e ∉ A → p e = 0)
    {σ : V → Bit} (hσ : G.Compatible A σ) : flux G p σ = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ A
  · rw [hσ e he, bit_add_self, mul_zero]
  · rw [hp e he, zero_mul]

theorem linked_of_flux {p : E → Bit} {x y : V} (hp : flux G p = pair x y)
    (hs : ∀ e, e ∉ A → p e = 0) : G.Linked A x y := by
  by_contra hxy
  let σ : V → Bit := fun v ↦ if G.block A x = G.block A v then 0 else 1
  have hσ : G.Compatible A σ := by
    intro e he
    have h : G.block A (G.src e) = G.block A (G.dst e) := G.edge_linked A he
    simp only [σ, h]
  have h := flux_apply_eq_zero G A hs hσ
  rw [hp] at h
  simp [pair, σ, show G.block A x ≠ G.block A y from hxy] at h

theorem exists_flux_of_linked {x y : V} (hxy : G.Linked A x y) :
    ∃ p, flux G p = pair x y ∧ ∀ e, e ∉ A → p e = 0 := by
  have h : Relation.EqvGen (G.step A) x y := Quotient.exact hxy
  clear hxy
  induction h with
  | rel x y h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    refine ⟨Pi.single e 1, flux_single G e, ?_⟩
    intro f hf
    have hne : f ≠ e := fun h ↦ hf (h.symm ▸ he)
    simp [hne]
  | refl x => exact ⟨0, by rw [flux_zero, pair_self], fun _ _ ↦ rfl⟩
  | symm x y _ ih => rwa [pair_comm y x]
  | trans x y z _ _ ih hj =>
    obtain ⟨p, hp, hs⟩ := ih
    obtain ⟨q, hq, ht⟩ := hj
    refine ⟨p + q, by rw [flux_add, hp, hq, pair_add_pair], ?_⟩
    intro e he
    rw [Pi.add_apply, hs e he, ht e he, add_zero]

/-- The path criterion for switching the sources at two vertices in a finite network. -/
theorem linked_iff_exists_flux (x y : V) :
    G.Linked A x y ↔ ∃ p, flux G p = pair x y ∧ ∀ e, e ∉ A → p e = 0 :=
  ⟨exists_flux_of_linked G A, fun ⟨_, hp, hs⟩ ↦ linked_of_flux G A hp hs⟩

end StatMech.RandomCurrent
