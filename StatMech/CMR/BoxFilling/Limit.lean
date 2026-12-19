module

public import StatMech.CMR.BoxFilling
public import StatMech.CMR.BoxFilling.Coalescence
public import StatMech.CMR.LocalLimit

/-! Box filling for local limits of finite CMR volumes.
The lower bound is uniform over exterior cylinders, including tests on
both overlap signs and blue bonds. -/
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace StatMech.CMR

variable {V : Type*} {H : SimpleGraph V} {B K : Finset V}
  {C : (V → Bool) → SimpleGraph V → Prop} {F : LocalVolume V} {D : ℕ} {β : ℝ}

/-- A box and its neighbours determine the filling event. -/
theorem filledAt_local (H : SimpleGraph V) [H.LocallyFinite] (B : Finset V) (s : Bool) :
    LocalOn (B ∪ B.biUnion (fun x => H.neighborFinset x)) (FilledAt H B s) := by
  intro q b q' b' hq hb
  have hB : B ⊆ B ∪ B.biUnion (fun x => H.neighborFinset x) := subset_union_left
  have hN {x y : V} (hx : x ∈ B) (hxy : H.Adj x y) :
      y ∈ B ∪ B.biUnion (fun x => H.neighborFinset x) :=
    mem_union_right _ (mem_biUnion.mpr ⟨x, hx, (H.mem_neighborFinset x y).mpr hxy⟩)
  constructor
  · intro h
    refine ⟨fun x hx => (hq x (hB hx)).symm.trans (h.1 x hx), fun x hx y hxy => ?_⟩
    rw [← hb x (hB hx) y (hN hx hxy), ← hq y (hN hx hxy)]
    exact h.2 x hx y hxy
  · intro h
    refine ⟨fun x hx => (hq x (hB hx)).trans (h.1 x hx), fun x hx y hxy => ?_⟩
    rw [hb x (hB hx) y (hN hx hxy), hq y (hN hx hxy)]
    exact h.2 x hx y hxy

namespace LocalVolume

private theorem boxEdges_card (hd : F.Bounded D) (B : Finset V) :
    (boxEdges F.G (B.image F.π)).card ≤ B.card * D := by
  let star := fun x => univ.filter fun e => F.G.src e = F.π x ∨ F.G.dst e = F.π x
  have h : boxEdges F.G (B.image F.π) ⊆ B.biUnion star := by
    intro e he
    rw [mem_boxEdges, mem_image, mem_image] at he
    rcases he with ⟨x, hx, hs⟩ | ⟨x, hx, ht⟩
    · exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ e, Or.inl hs.symm⟩⟩
    · exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ e, Or.inr ht.symm⟩⟩
  calc
    _ ≤ _ := card_le_card h
    _ ≤ ∑ x ∈ B, (star x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ B, D := sum_le_sum fun _ _ => hd _
    _ = _ := sum_const_nat fun _ _ => rfl

private theorem filled_of_projection (hf : F.Faithful H (B ∪ K)) {s : Bool}
    {q : F.T → Bool} {A : Finset F.E} (h : BoxFilled F.G (B.image F.π) s q A) :
    FilledAt H B s (fun x => q (F.π x)) (F.graph H A) := by
  refine ⟨fun x hx => h.1 _ (mem_image_of_mem _ hx), ?_⟩
  intro x hx y hxy
  have hx' : F.π x ∈ B.image F.π := mem_image_of_mem _ hx
  have he (e : F.E) (hh : F.Hits x y e) : e ∈ A ↔ q (F.π y) = s := by
    rcases hh with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have ht := h.2 e ((mem_boxEdges ..).mpr (.inl (hu.symm ▸ hx')))
      rwa [hu, hv, h.1 _ hx', eq_comm (a := s)] at ht
    · have ht := h.2 e ((mem_boxEdges ..).mpr (.inr (hu.symm ▸ hx')))
      rwa [hu, hv, h.1 _ hx'] at ht
  constructor
  · rintro ⟨_, e, heA, hh⟩
    exact (he e hh).mp heA
  · intro hy
    obtain ⟨e, hh⟩ := hf.edge x (mem_union_left _ hx) y hxy
    exact ⟨hxy, e, (he e hh).mpr hy, hh⟩

private theorem projection_exterior (hf : F.Faithful H (B ∪ K)) (hC : LocalOn K C)
    (hd : Disjoint B K) :
    BoxExterior F.G (B.image F.π)
      (fun σ τ _ A => if C (fun i => σ (F.π i) ^^ τ (F.π i)) (F.graph H A) then 1 else 0) := by
  intro σ τ η A σ' τ' η' A' hspin hedge
  have ho (x : V) (hx : x ∈ K) : F.π x ∉ B.image F.π := by
    intro he
    obtain ⟨y, hy, heq⟩ := mem_image.mp he
    have hyx := hf.inj (mem_union_left K hy) (mem_union_right B hx) heq
    exact disjoint_left.mp hd hy (hyx.symm ▸ hx)
  have h := hC (fun i => σ (F.π i) ^^ τ (F.π i)) (F.graph H A)
    (fun i => σ' (F.π i) ^^ τ' (F.π i)) (F.graph H A')
  suffices heq : C (fun i => σ (F.π i) ^^ τ (F.π i)) (F.graph H A) ↔
      C (fun i => σ' (F.π i) ^^ τ' (F.π i)) (F.graph H A') by
    simp only [heq]
  apply h
  · intro x hx
    obtain ⟨hs, ht⟩ := hspin _ (ho x hx)
    rw [hs, ht]
  intro x hx y hy
  have hA (e : F.E) (hh : F.Hits x y e) : e ∈ A ↔ e ∈ A' := by
    have he : e ∉ boxEdges F.G (B.image F.π) := by
      rw [mem_boxEdges, not_or]
      rcases hh with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        exact ⟨ho x hx, ho y hy⟩
      · rw [hu, hv]
        exact ⟨ho y hy, ho x hx⟩
    exact (hedge e he).2
  constructor
  · rintro ⟨hxy, e, he, hh⟩
    exact ⟨hxy, e, (hA e hh).mp he, hh⟩
  · rintro ⟨hxy, e, he, hh⟩
    exact ⟨hxy, e, (hA e hh).mpr he, hh⟩


/-- Faithfulness on the observed box and the exterior test suffices, even
when the finite volume identifies faraway vertices. -/
theorem prob_filled_inter (hβ : 0 < β) (s : Bool) (hf : F.Faithful H (B ∪ K))
    (hD : F.Bounded D) (hC : LocalOn K C) (hd : Disjoint B K) :
    boxFillingFloor β B.card (B.card * D) * F.prob H β C ≤
      F.prob H β (fun q g => FilledAt H B s q g ∧ C q g) := by
  let f := fun (σ τ : F.T → Bool) (_ : F.E → Bool) (A : Finset F.E) =>
    if C (fun i => σ (F.π i) ^^ τ (F.π i)) (F.graph H A) then (1 : ℝ) else 0
  have hnn (σ τ η A) : 0 ≤ f σ τ η A := by
    unfold f
    split <;> norm_num
  have hfill := box_filling F.G β hβ (B.image F.π) s f hnn
    (projection_exterior hf hC hd)
  have hfloor := boxFillingFloor_antitone hβ.le (card_image_le (s := B) (f := F.π))
    (boxEdges_card hD B)
  rw [prob, prob, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hw : 0 ≤ ∑ σ, ∑ τ, ∑ η, ∑ A, annealedMass F.G β η σ τ A * f σ τ η A :=
    sum_nonneg fun σ _ => sum_nonneg fun τ _ => sum_nonneg fun η _ => sum_nonneg fun A _ =>
      mul_nonneg (annealedMass_nonneg F.G β hβ.le η σ τ A) (hnn σ τ η A)
  have h := (mul_le_mul_of_nonneg_right hfloor hw).trans hfill
  simp only [f, mul_ite, mul_one, mul_zero] at h
  refine h.trans (sum_le_sum fun σ _ => sum_le_sum fun τ _ => sum_le_sum fun η _ =>
    sum_le_sum fun A _ => ?_)
  have hn := annealedMass_nonneg F.G β hβ.le η σ τ A
  by_cases hh : BoxFilled F.G (B.image F.π) s (fun i => σ i ^^ τ i) A
  · simp only [ite_eq_left hh, filled_of_projection hf hh, true_and, le_refl]
  · rw [ite_eq_right hh]
    split
    · exact hn
    · exact le_rfl

end LocalVolume

/-- Positive conditional probability of filling against every exterior
cylinder, with the same lower bound for all sizes of the cylinder. -/
theorem LocalLimit.filled_inter {Ω : Type*} [MeasurableSpace Ω] [H.LocallyFinite]
    {μ : Measure Ω} {q : Ω → V → Bool} {b : Ω → SimpleGraph V}
    (L : LocalLimit H β D μ q b) (hβ : 0 < β) (B : Finset V) (s : Bool)
    {K : Finset V} {C : (V → Bool) → SimpleGraph V → Prop}
    (hC : LocalOn K C) (hdis : Disjoint B K) :
    boxFillingFloor β B.card (B.card * D) * μ.real {ω | C (q ω) (b ω)} ≤
      μ.real ({ω | FilledAt H B s (q ω) (b ω)} ∩ {ω | C (q ω) (b ω)}) := by
  let W := B ∪ B.biUnion (fun x => H.neighborFinset x)
  have hlocal : LocalOn (W ∪ K) (fun u g => FilledAt H B s u g ∧ C u g) := by
    intro u g u' g' hq hg
    have h₁ : W ⊆ W ∪ K := subset_union_left
    have h₂ : K ⊆ W ∪ K := subset_union_right
    exact and_congr (filledAt_local H B s u g u' g' (fun x hx => hq x (h₁ hx))
      (fun x hx y hy => hg x (h₁ hx) y (h₁ hy)))
      (hC u g u' g' (fun x hx => hq x (h₂ hx)) (fun x hx y hy => hg x (h₂ hx) y (h₂ hy)))
  refine le_of_tendsto_of_tendsto
    ((L.conv K C hC).const_mul (boxFillingFloor β B.card (B.card * D)))
    (L.conv _ _ hlocal) ?_
  exact ((L.faithful (B ∪ K)).and L.bounded).mono fun _ h =>
    LocalVolume.prob_filled_inter hβ s h.1 h.2 hC hdis

end StatMech.CMR
