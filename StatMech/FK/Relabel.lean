module

public import StatMech.Potts.ExteriorResponse
public import Mathlib.Data.Finset.BooleanAlgebra

/-! Relabelling a free FK domain inside a fixed ambient box. -/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.ThreeState.SquareBox

private theorem fkMass_permute {V E : Type*} [Fintype V] (G : Network V E) (v : ℝ)
    (A : Finset E) (f : Equiv.Perm V) (g : Equiv.Perm E)
    (hs : ∀ e ∈ A, G.src (g e) = f (G.src e)) (ht : ∀ e ∈ A, G.dst (g e) = f (G.dst e)) :
    G.fkMass (fun _ ↦ v) 3 (A.map g.toEmbedding) = G.fkMass (fun _ ↦ v) 3 A := by
  have hj (σ : V → Fin 3) :
      G.joint (fun _ ↦ v) σ (A.map g.toEmbedding) = G.joint (fun _ ↦ v) (σ ∘ f) A := by
    have hc : G.Compatible (A.map g.toEmbedding) σ ↔ G.Compatible A (σ ∘ f) := by
      simp only [Network.Compatible, forall_mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
      exact forall_congr' fun e ↦ forall_congr' fun he ↦ by rw [hs e he, ht e he]
    simp only [Network.joint, hc, Network.bondMass, prod_map]
  let p := f.symm.arrowCongr (Equiv.refl (Fin 3))
  have h := p.sum_comp (fun σ ↦ G.joint (fun _ ↦ v) σ A)
  change (∑ σ : V → Fin 3, G.joint (fun _ ↦ v) (σ ∘ f) A) = _ at h
  simpa only [← hj, Network.sum_spins, Fintype.card_fin, Nat.cast_ofNat] using h

/-- Only edges in the free domain must respect endpoints. The event implication
is also needed only on configurations supported in that domain. -/
theorem shutLaw_permute {m : ℕ} (D : Finset (Edge m)) (f : Equiv.Perm (Vertex m))
    (g : Equiv.Perm (Edge m)) (hs : ∀ e ∈ D, (net m).src (g e) = f ((net m).src e))
    (ht : ∀ e ∈ D, (net m).dst (g e) = f ((net m).dst e)) (P Q : Finset (Edge m) → Prop)
    (h : ∀ A ⊆ D, P A → Q (A.map g.toEmbedding)) :
    Reveal.event (shutLaw Dᶜ) P ≤ Reveal.event (shutLaw (D.map g.toEmbedding)ᶜ) Q := by
  let μ := shutLaw Dᶜ
  let ν := shutLaw (D.map g.toEmbedding)ᶜ
  have support (B A : Finset (Edge m)) : shut Bᶜ A ↔ A ⊆ B :=
    disjoint_iff_inter_eq_empty.symm.trans disjoint_compl_right_iff
  have hm (A : Finset (Edge m)) : ν.mass (A.map g.toEmbedding) = μ.mass A := by
    simp only [ν, μ, shutLaw, Reveal.condition, support, map_subset_map]
    by_cases ha : A ⊆ D
    · rw [ite_eq_left ha, ite_eq_left ha, Weight.prob, Weight.prob]
      exact congrArg ((squareFK m).total⁻¹ * ·) (fkMass_permute (net m) (Real.sqrt 3) A f g
        (fun e he ↦ hs e (ha he)) (fun e he ↦ ht e (ha he)))
    · rw [ite_eq_right ha, ite_eq_right ha]
  have ht' : μ.total = ν.total :=
    Fintype.sum_equiv g.finsetCongr μ.mass ν.mass fun A ↦ (hm A).symm
  change Reveal.event μ P ≤ Reveal.event ν Q
  rw [Reveal.event_sum, Reveal.event_sum, ← g.finsetCongr.sum_comp
    (fun A ↦ if Q A then ν.prob A else 0)]
  refine sum_le_sum fun A _ ↦ ?_
  rw [Equiv.finsetCongr_apply, Weight.prob, Weight.prob, ht', hm]
  by_cases ha : A ⊆ D
  · by_cases hp : P A
    · rw [ite_eq_left hp, ite_eq_left (h A ha hp)]
    rw [ite_eq_right hp]
    split
    · exact mul_nonneg (inv_nonneg.mpr ν.total_pos.le) (μ.nonneg A)
    · exact le_rfl
  have hz : μ.mass A = 0 := by simp [μ, shutLaw, Reveal.condition, support, ha]
  simp [hz]

end StatMech.ThreeState.SquareBox
