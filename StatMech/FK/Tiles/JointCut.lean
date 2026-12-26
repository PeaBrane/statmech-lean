module

public import StatMech.FK.Tiles.ScreenCluster

/-!
# FK factorization at a single vertex

Two sets of open bonds may meet at the same wired vertex. Excursions into either side
return to that vertex, so they cannot merge distinct clusters of the other side.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Tiles.Occupation

private theorem joint_count {E V : Type} [DecidableEq E] {G : Network V E} [Fintype V]
    {P X : Finset E} (z : V) (h : ∀ y, y ∈ bondEnds G P → y ∈ bondEnds G X → y = z) :
    G.count (P ∪ X) + G.count ∅ = G.count P + G.count X := by
  induction X using Finset.induction_on with
  | empty => rw [union_empty]
  | insert e X _ ih =>
    specialize ih fun y hy ⟨f, hf, hf'⟩ ↦ h y hy ⟨f, mem_insert_of_mem hf, hf'⟩
    -- Collapse P to the X-cluster of z, keeping all labels on the other side.
    let color := fun y ↦ if y ∈ bondEnds G P then G.block X z else G.block X y
    have keep (y) (hy : y ∈ bondEnds G (insert e X)) : color y = G.block X y := by
      unfold color
      split
      · exact congrArg (G.block X) (h y ‹_› hy).symm
      · rfl
    have hc : G.Compatible (P ∪ X) color := by
      intro f hf
      rcases mem_union.mp hf with hp | hx
      · have hs : G.src f ∈ bondEnds G P := ⟨f, hp, .inl rfl⟩
        have ht : G.dst f ∈ bondEnds G P := ⟨f, hp, .inr rfl⟩
        simp only [color, ite_eq_left hs, ite_eq_left ht]
      rw [keep (G.src f) ⟨f, mem_insert_of_mem hx, .inl rfl⟩,
        keep (G.dst f) ⟨f, mem_insert_of_mem hx, .inr rfl⟩]
      exact G.edge_linked X hx
    have hl : G.Linked (P ∪ X) (G.src e) (G.dst e) ↔ G.Linked X (G.src e) (G.dst e) := by
      refine ⟨fun he ↦ ?_, G.linked_mono X subset_union_right⟩
      have he' := G.eq_of_compatible _ hc he
      rw [keep (G.src e) ⟨e, mem_insert_self _ _, .inl rfl⟩,
        keep (G.dst e) ⟨e, mem_insert_self _ _, .inr rfl⟩] at he'
      exact he'
    have h₁ := G.count_insert (P ∪ X) e
    have h₂ := G.count_insert X e
    rw [hl] at h₁
    rw [union_insert]
    omega

/-- Disjoint bond sets with at most one shared vertex factor for arbitrary real weights.
The empty configuration accounts for isolated vertices counted on both sides. -/
theorem joint_factor {E V : Type} [Fintype E] [DecidableEq E] {G : Network V E} [Fintype V]
    {P X : Finset E} (v : E → ℝ) (q : ℝ) (z : V) (hd : Disjoint P X)
    (h : ∀ y, y ∈ bondEnds G P → y ∈ bondEnds G X → y = z) :
    G.fkMass v q (P ∪ X) * G.fkMass v q ∅ = G.fkMass v q P * G.fkMass v q X := by
  unfold Network.fkMass Network.bondMass
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ e ∈ P, v e), prod_empty, mul_one, prod_union hd,
    ← pow_add, joint_count z h, pow_add]

end StatMech.Tiles.Occupation
