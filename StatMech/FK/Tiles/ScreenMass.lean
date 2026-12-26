module

public import StatMech.FK.Tiles.Screening

/-!
# Factorization of FK mass across a vertex cut

An edge on one side merges the same clusters whether or not the other side is open.
The empty configuration accounts for the isolated vertices counted on both sides.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.Occupation

private theorem cut_count {E V : Type} [DecidableEq E] {G : Network V E} [Fintype V]
    {P X : Finset E} (h : Cut G P X) :
    G.count (P ∪ X) + G.count ∅ = G.count P + G.count X := by
  obtain ⟨U, hP, hX⟩ := h
  induction X using Finset.induction_on with
  | empty => rw [union_empty]
  | insert e X _ ih =>
    obtain ⟨hs, ht⟩ := hX e (mem_insert_self _ _)
    have hout := fun f (hf : f ∈ X) ↦ hX f (mem_insert_of_mem hf)
    specialize ih hout
    -- Collapse the P side to a single color and keep the X cluster labels elsewhere.
    let color := fun x ↦ if x ∈ U then G.block X (G.src e) else G.block X x
    have hc : G.Compatible (P ∪ X) color := by
      intro f hf
      rcases mem_union.mp hf with hp | hx
      · simp only [color, ite_eq_left (hP f hp).1, ite_eq_left (hP f hp).2]
      · simp only [color, ite_eq_right (hout f hx).1, ite_eq_right (hout f hx).2]
        exact G.edge_linked X hx
    have hl : G.Linked (P ∪ X) (G.src e) (G.dst e) ↔ G.Linked X (G.src e) (G.dst e) := by
      refine ⟨fun he ↦ ?_, G.linked_mono X subset_union_right⟩
      simpa only [color, ite_eq_right hs, ite_eq_right ht, Network.Linked]
        using G.eq_of_compatible _ hc he
    have h₁ := G.count_insert (P ∪ X) e
    have h₂ := G.count_insert X e
    rw [hl] at h₁
    rw [union_insert]
    omega

/-- FK masses factor across a vertex cut for arbitrary real activities and cluster weight. -/
theorem cut_factor {E V : Type} [Fintype E] [DecidableEq E] {G : Network V E} [Fintype V]
    {P X : Finset E} (v : E → ℝ) (q : ℝ) (h : Cut G P X) :
    G.fkMass v q (P ∪ X) * G.fkMass v q ∅ = G.fkMass v q P * G.fkMass v q X := by
  have hd : Disjoint P X := by
    obtain ⟨_, hP, hX⟩ := h
    exact disjoint_left.mpr fun e hp hx ↦ (hX e hx).1 (hP e hp).1
  unfold Network.fkMass Network.bondMass
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ e ∈ P, v e), prod_empty, mul_one, prod_union hd,
    ← pow_add, cut_count h, pow_add]

end StatMech.Tiles.Occupation
