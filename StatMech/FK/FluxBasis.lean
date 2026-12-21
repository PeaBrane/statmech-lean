module

public import StatMech.RandomCurrent.Paths
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Zero flux and dual gradients

For two connected networks on a common edge set, Euler's identity upgrades the inclusion
of dual gradients in the space of zero-flux currents to equality.
-/

public section
noncomputable section
open StatMech.RandomCurrent
namespace StatMech.Network

private def bitGradient {V E : Type*} (G : Network V E) : (V → Bit) →ₗ[Bit] (E → Bit) :=
  let eval : V → (V → Bit) →ₗ[Bit] Bit := LinearMap.proj
  LinearMap.pi fun e ↦ eval (G.src e) + eval (G.dst e)

private theorem finrank_bitGradient {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (hg : ∀ x y, G.Linked Finset.univ x y) :
    Module.finrank Bit (LinearMap.range (bitGradient G)) + 1 = Fintype.card V := by
  have hk : LinearMap.ker (bitGradient G) = Submodule.span Bit {(1 : V → Bit)} := by
    apply le_antisymm
    · intro σ hσ
      have hc : G.Compatible Finset.univ σ := by
        intro e _
        have h : σ (G.src e) + σ (G.dst e) = 0 := congrFun (LinearMap.mem_ker.mp hσ) e
        exact add_right_cancel (h.trans (bit_add_self _).symm)
      obtain ⟨v⟩ := ‹Nonempty V›
      refine Submodule.mem_span_singleton.mpr ⟨σ v, ?_⟩
      funext w
      simpa using G.eq_of_compatible _ hc (hg v w)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      funext e
      exact bit_add_self 1
  have hr := (bitGradient G).finrank_range_add_finrank_ker
  rwa [hk, finrank_span_singleton one_ne_zero, Module.finrank_pi] at hr

/-- A binary current with zero flux is a dual gradient whenever all dual gradients have
zero flux, both networks are connected and their sizes satisfy Euler's identity. -/
theorem flux_basis {V F E : Type*} [Fintype V] [Fintype F] [Fintype E] [Nonempty V] [Nonempty F]
    (G : Network V E) (D : Network F E) (hg : ∀ x y, G.Linked Finset.univ x y)
    (hd : ∀ x y, D.Linked Finset.univ x y)
    (he : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (ho : ∀ ψ : F → Bit, flux G (fun e ↦ ψ (D.src e) + ψ (D.dst e)) = 0)
    (p : E → Bit) (h : flux G p = 0) : ∃ ψ : F → Bit, ∀ e, p e = ψ (D.src e) + ψ (D.dst e) := by
  classical
  let L := dotProductEquiv Bit E
  let S := LinearMap.range (bitGradient G)
  let T := LinearMap.range (bitGradient D)
  have hac {q : E → Bit} (hq : flux G q = 0) : L q ∈ S.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨σ, rfl⟩
    exact congrFun hq σ
  have heq : T.map L.toLinearMap = S.dualAnnihilator := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
      exact hac (ho ψ)
    · rw [LinearEquiv.finrank_map_eq]
      have hs : Module.finrank Bit S + 1 = Fintype.card V := finrank_bitGradient G hg
      have ht : Module.finrank Bit T + 1 = Fintype.card F := finrank_bitGradient D hd
      have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq S
      rw [Module.finrank_pi] at ha
      omega
  have hp := hac h
  rw [← heq] at hp
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := hp
  exact ⟨ψ, congrFun (L.injective hψ).symm⟩

end StatMech.Network
