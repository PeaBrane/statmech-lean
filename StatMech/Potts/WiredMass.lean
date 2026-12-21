module

public import StatMech.Potts.WiredCut

/-! Exchanging interiors across a wired cut preserves the product of two FK masses. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network.WiredCut

variable {V E : Type*} {G : Network V E} (C : G.WiredCut)

-- Relabel the interior so its anchor color agrees with the new exterior.
private def spliceColor (σ τ : V → Fin 2) (x : V) : Fin 2 :=
  if x ∈ C.inside then Equiv.swap (σ C.anchor) (τ C.anchor) (σ x) else τ x

private theorem spliceColor_twice (σ τ : V → Fin 2) :
    C.spliceColor (C.spliceColor σ τ) (C.spliceColor τ σ) = σ := by
  funext x
  by_cases hx : x ∈ C.inside
  · simp only [spliceColor, ite_eq_left hx, ite_eq_right C.anchor_out]
    rw [Equiv.swap_comm, Equiv.swap_apply_self]
  · simp [spliceColor, hx]

private theorem compatible_spliceColor {A B : Finset E} (hA : C.Wired A) (hB : C.Wired B)
    {σ τ : V → Fin 2} (hσ : G.Compatible A σ) (hτ : G.Compatible B τ) :
    G.Compatible (C.splice A B) (C.spliceColor σ τ) := by
  have endpoint (x : V)
      (ha : x ∉ C.inside → G.Linked (A \ C.edges) x C.anchor)
      (hb : x ∉ C.inside → G.Linked (B \ C.edges) x C.anchor) :
      C.spliceColor σ τ x = Equiv.swap (σ C.anchor) (τ C.anchor) (σ x) := by
    by_cases hx : x ∈ C.inside
    · exact ite_eq_left hx
    rw [spliceColor, ite_eq_right hx,
      G.eq_of_compatible A hσ (G.linked_mono _ sdiff_subset (ha hx)),
      G.eq_of_compatible B hτ (G.linked_mono _ sdiff_subset (hb hx)), Equiv.swap_apply_left]
  intro e he
  rcases mem_union.mp he with ha | hb
  · obtain ⟨heA, heC⟩ := mem_inter.mp ha
    rw [endpoint _ (hA e heC).1 (hB e heC).1, endpoint _ (hA e heC).2 (hB e heC).2,
      hσ e heA]
  · obtain ⟨heB, heC⟩ := mem_sdiff.mp hb
    obtain ⟨hs, hd⟩ := C.exterior e heC
    simp only [spliceColor, ite_eq_right hs, ite_eq_right hd, hτ e heB]

variable [Fintype V]

/-- Splicing two wired configurations preserves their total number of components. -/
theorem count_splice {A B : Finset E} (hA : C.Wired A) (hB : C.Wired B) :
    G.count (C.splice A B) + G.count (C.splice B A) = G.count A + G.count B := by
  let S := fun D ↦ {σ : V → Fin 2 // G.Compatible D σ}
  have hab := (C.wired_splice A B).mpr hB
  have hba := (C.wired_splice B A).mpr hA
  let e : S A × S B ≃ S (C.splice A B) × S (C.splice B A) :=
    { toFun := fun p ↦
        (⟨C.spliceColor p.1 p.2, C.compatible_spliceColor hA hB p.1.property p.2.property⟩,
         ⟨C.spliceColor p.2 p.1, C.compatible_spliceColor hB hA p.2.property p.1.property⟩)
      invFun := fun p ↦
        (⟨C.spliceColor p.1 p.2, by
          simpa only [splice_splice, splice_self] using
            C.compatible_spliceColor hab hba p.1.property p.2.property⟩,
         ⟨C.spliceColor p.2 p.1, by
          simpa only [splice_splice, splice_self] using
            C.compatible_spliceColor hba hab p.2.property p.1.property⟩)
      left_inv := fun _ ↦ Prod.ext (Subtype.ext (C.spliceColor_twice _ _))
        (Subtype.ext (C.spliceColor_twice _ _))
      right_inv := fun _ ↦ Prod.ext (Subtype.ext (C.spliceColor_twice _ _))
        (Subtype.ext (C.spliceColor_twice _ _)) }
  apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
  simpa only [Fintype.card_prod, S, count_compatible, Fintype.card_fin, ← pow_add] using
    (Fintype.card_congr e).symm

/-- Two wired exteriors can be exchanged at arbitrary real activities and cluster weight. -/
theorem fkMass_splice (v : E → ℝ) (q : ℝ) {A B : Finset E} (hA : C.Wired A) (hB : C.Wired B) :
    G.fkMass v q (C.splice A B) * G.fkMass v q (C.splice B A) =
      G.fkMass v q A * G.fkMass v q B := by
  have factor (D : Finset E) :
      bondMass v D = bondMass v (D ∩ C.edges) * bondMass v (D \ C.edges) :=
    (prod_inter_mul_prod_sdiff D C.edges v).symm
  unfold fkMass
  rw [mul_mul_mul_comm, mul_mul_mul_comm (bondMass v A), ← pow_add, C.count_splice hA hB,
    pow_add, factor (C.splice A B), factor (C.splice B A), factor A, factor B,
    splice_in, splice_in, splice_out, splice_out]
  ac_rfl

end StatMech.Network.WiredCut
