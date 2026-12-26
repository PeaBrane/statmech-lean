module

public import StatMech.FK.Separation.Lump
import StatMech.Potts.Cubic.Volume.Compare

/-!
# Domination after revealing edges of a finite FK network

Keep the reference edge set fixed, even when exploration has removed part of the graph.
An observable sees only the remaining sampled edges. Frozen open edges contribute to
the ambient component count, but never enter the observable. The comparison uses a
vertex map into the reference network, which may already have wired vertices.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Occupation
open Network

variable {E F V W : Type} {G : Network V F} {H : Network W E}
  {R : Finset E} {B : Finset F} {g : E → F} {f : V → W}

/-- The remaining edges `R` embed in the ambient network via `g`. The map `f` collapses
the frozen open edges `B` and respects the remaining edges up to orientation. There is
no incidence requirement on frozen closed edges or on edges of the reference outside `R`. -/
structure ResidualMap (G : Network V F) (H : Network W E) (R : Finset E) (B : Finset F)
    (g : E → F) (f : V → W) : Prop where
  inj : Set.InjOn g R
  collapse : ∀ b ∈ B, f (G.src b) = f (G.dst b)
  ends : ∀ e ∈ R, (f (G.src (g e)) = H.src e ∧ f (G.dst (g e)) = H.dst e) ∨
    (f (G.src (g e)) = H.dst e ∧ f (G.dst (g e)) = H.src e)

variable [Fintype E] [DecidableEq E] [DecidableEq F] [Fintype V] [Fintype W]
  {v : E → ℝ} {u : F → ℝ} {q : ℝ} {U : Finset E → ℝ}

/-- The residual law on all reference coordinates. Coordinates outside `R` are closed.
The common activity factor of the frozen open edges has been removed. -/
def residualLaw (G : Network V F) (R : Finset E) (B : Finset F) (g : E → F)
    (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) : Weight (Finset E) where
  mass S := if S ⊆ R then bondMass v S * q ^ G.count (B ∪ S.image g) else 0
  nonneg S := ite_nonneg (mul_nonneg (bondMass_nonneg hv S) (pow_nonneg hq.le _)) le_rfl
  pos := by
    refine sum_pos' (fun S _ ↦ ite_nonneg
      (mul_nonneg (bondMass_nonneg hv S) (pow_nonneg hq.le _)) le_rfl) ⟨∅, mem_univ _, ?_⟩
    rw [ite_eq_left (empty_subset _), bondMass, prod_empty, one_mul]
    exact pow_pos hq _

namespace ResidualMap

variable (h : ResidualMap G H R B g f)
include h

private theorem count_le {S : Finset E} (hS : S ⊆ R) (T : Finset E) :
    G.count (B ∪ S.image g) + H.count T ≤
      G.count (B ∪ (S ∩ T).image g) + H.count (S ∪ T) := by
  -- Orient the remaining reference edges as their ambient images for `count_hom`.
  let K : Network W E :=
    ⟨fun e ↦ if e ∈ R then f (G.src (g e)) else H.src e,
     fun e ↦ if e ∈ R then f (G.dst (g e)) else H.dst e⟩
  have hk : Lumps K H id some := by
    refine ⟨Function.injective_id, by simp, ?_⟩
    intro e e' he
    obtain rfl := Option.some.inj he
    by_cases hr : e ∈ R
    · simpa [K, hr] using h.ends e hr
    · simp [K, hr]
  have heq (A : Finset E) : H.count A = K.count A := by
    have ha : lump some A = A := by ext; simp [mem_lump]
    simpa [ha] using hk.count_eq (A := A)
  rw [heq, heq]
  refine Cubic.Volume.count_hom G K f (fun b hb ↦ ?_) fun e he ↦ ?_
  · rcases mem_union.mp hb with hb | hb
    · exact ⟨mem_union_left _ hb, congrArg (K.block T) (h.collapse b hb)⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    obtain ⟨hs, ht⟩ := mem_inter.mp he
    refine ⟨mem_union_right _ (mem_image_of_mem g hs), ?_⟩
    simpa only [K, ite_eq_left (hS hs)] using K.edge_linked T ht
  rcases mem_union.mp he with hs | ht
  · exact .inr ⟨g e, mem_union_right _ (mem_image_of_mem g hs),
      (ite_eq_left (hS hs)).symm, (ite_eq_left (hS hs)).symm⟩
  · exact .inl ht

/-- Any increasing observable of the remaining bonds is dominated by its expectation
under the full reference law. The reference may keep all edges between wired vertices. -/
theorem expect_le (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (hU : Monotone U) :
    (residualLaw G R B g hv (zero_lt_one.trans_le hq)).expect U ≤
      (H.fk v hv q (zero_lt_one.trans_le hq)).expect U := by
  refine Weight.expect_holley _ _ (fun S T ↦ ?_) hU
  by_cases hs : S ⊆ R
  · change (if S ⊆ R then _ else 0) * (bondMass v T * q ^ H.count T) ≤
      (if S ∩ T ⊆ R then _ else 0) * (bondMass v (S ∪ T) * q ^ H.count (S ∪ T))
    have hb : bondMass v (S ∩ T) * bondMass v (S ∪ T) = bondMass v S * bondMass v T := by
      rw [mul_comm]
      exact prod_union_inter
    rw [ite_eq_left hs, ite_eq_left (inter_subset_left.trans hs), mul_mul_mul_comm,
      mul_mul_mul_comm (bondMass v (S ∩ T)), hb, ← pow_add, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (h.count_le hs T))
      (mul_nonneg (bondMass_nonneg hv _) (bondMass_nonneg hv _))
  · change (if S ⊆ R then _ else 0) * _ ≤ _
    rw [ite_eq_right hs, zero_mul]
    exact mul_nonneg (Weight.nonneg _ _) (Weight.nonneg _ _)

variable [Fintype F]

omit [Fintype W] in
private theorem fiber_sum (hd : Disjoint B (R.image g)) (hv : ∀ e, 0 ≤ v e)
    (huv : ∀ e ∈ R, u (g e) = v e) (hq : 0 < q) (U : Finset E → ℝ) :
    (∑ A with A \ R.image g = B, G.fkMass u q A * U (R.filter fun e ↦ g e ∈ A)) =
      bondMass u B * ∑ S, (residualLaw G R B g hv hq).mass S * U S := by
  let read (A : Finset F) := R.filter fun e ↦ g e ∈ A
  let fill (S : Finset E) := B ∪ S.image g
  have left (S : Finset E) (hs : S ⊆ R) : read (fill S) = S := by
    ext e
    constructor
    · intro he
      obtain ⟨hr, hb⟩ := mem_filter.mp he
      have hn := disjoint_right.mp hd (mem_image_of_mem g hr)
      obtain ⟨i, hi, heq⟩ := mem_image.mp ((mem_union.mp hb).resolve_left hn)
      exact h.inj (hs hi) hr heq ▸ hi
    · exact fun he ↦ mem_filter.mpr ⟨hs he, mem_union_right _ (mem_image_of_mem g he)⟩
  have right (A : Finset F) (ha : A \ R.image g = B) : fill (read A) = A := by
    have heq : (read A).image g = A ∩ R.image g := by
      ext b
      constructor
      · intro hb
        obtain ⟨e, he, rfl⟩ := mem_image.mp hb
        obtain ⟨hr, hg⟩ := mem_filter.mp he
        exact mem_inter.mpr ⟨hg, mem_image_of_mem g hr⟩
      · intro hb
        obtain ⟨ha, hr⟩ := mem_inter.mp hb
        obtain ⟨e, he, rfl⟩ := mem_image.mp hr
        exact mem_image_of_mem g (mem_filter.mpr ⟨he, ha⟩)
    unfold fill
    rw [heq, ← ha, sdiff_union_inter]
  rw [mul_sum]
  refine Eq.trans ?_ (sum_subset (subset_univ R.powerset) ?_)
  · refine sum_nbij' read fill (fun _ _ ↦ mem_powerset.mpr (filter_subset _ _)) ?_
      (fun A ha ↦ right A (mem_filter.mp ha).2) (fun S hs ↦ left S (mem_powerset.mp hs)) ?_
    · intro S hs
      have hs := image_mono g (mem_powerset.mp hs)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext b
      simp only [fill, mem_sdiff, mem_union]
      exact ⟨fun ⟨hb, hn⟩ ↦ hb.resolve_right (fun he ↦ hn (hs he)),
        fun hb ↦ ⟨.inl hb, disjoint_left.mp hd hb⟩⟩
    intro A ha
    have hs : read A ⊆ R := filter_subset _ _
    have hb : bondMass u A = bondMass u B * bondMass v (read A) := by
      have hg : Set.InjOn g (read A) := h.inj.mono hs
      conv_lhs => rw [← right A (mem_filter.mp ha).2]
      unfold fill
      rw [bondMass, prod_union (hd.mono_right (image_mono g hs)), prod_image hg]
      exact congrArg (bondMass u B * ·) (prod_congr rfl fun e he ↦ huv e (hs he))
    change G.fkMass u q A * U (read A) = bondMass u B * ((if read A ⊆ R then _ else 0) * _)
    have heq : B ∪ (read A).image g = A := right A (mem_filter.mp ha).2
    rw [ite_eq_left hs, fkMass, hb, heq, mul_assoc (bondMass u B), mul_assoc (bondMass u B)]
  intro S _ hs
  change bondMass u B * ((if S ⊆ R then _ else 0) * _) = 0
  rw [ite_eq_right (mt mem_powerset.mpr hs), zero_mul, mul_zero]

/-- Comparison on one exact exterior record, without dividing by its mass. The test
uses only sampled remaining edges, even if the frozen edges create connections in `G`. -/
theorem fiber_le (hd : Disjoint B (R.image g)) (hu : ∀ e, 0 ≤ u e) (hv : ∀ e, 0 ≤ v e)
    (huv : ∀ e ∈ R, u (g e) = v e) (hq : 1 ≤ q) (hU : Monotone U) :
    (∑ A with A \ R.image g = B, G.fkMass u q A * U (R.filter fun e ↦ g e ∈ A)) ≤
      (H.fk v hv q (zero_lt_one.trans_le hq)).expect U *
        ∑ A with A \ R.image g = B, G.fkMass u q A := by
  have hq₀ := zero_lt_one.trans_le hq
  have ht := h.fiber_sum hd hv huv hq₀ (fun _ ↦ 1)
  simp only [mul_one] at ht
  rw [h.fiber_sum hd hv huv hq₀ U, ht, mul_left_comm _ (bondMass u B)]
  refine mul_le_mul_of_nonneg_left ?_ (bondMass_nonneg hu B)
  have key := h.expect_le hv hq hU
  rw [Weight.expect, smul_eq_mul, inv_mul_eq_div,
    div_le_iff₀ (residualLaw G R B g hv hq₀).total_pos] at key
  simpa only [smul_eq_mul, Weight.total] using key

end ResidualMap

/-- An arbitrary exterior event may leave some coordinates unspecified. It suffices
to have a collapse map separately on each exact exterior state in the event. The
comparison still holds if the event has probability zero. -/
theorem residual_joint_le [Fintype F] (hu : ∀ e, 0 ≤ u e) (hv : ∀ e, 0 ≤ v e)
    (huv : ∀ e ∈ R, u (g e) = v e) (hq : 1 ≤ q) {P : Finset E → Prop} (hP : Monotone P)
    (Q : Finset F → Prop)
    (maps : ∀ B, Disjoint B (R.image g) → Q B → ∃ f, ResidualMap G H R B g f) :
    let μ := G.fk u hu q (zero_lt_one.trans_le hq)
    chance μ (fun A ↦ P (R.filter fun e ↦ g e ∈ A) ∧ Q (A \ R.image g)) ≤
      chance (H.fk v hv q (zero_lt_one.trans_le hq)) P *
        chance μ (fun A ↦ Q (A \ R.image g)) := by
  intro μ
  let read (A : Finset F) := A \ R.image g
  have out (A : Finset F) (_ : A ∈ univ) : read A ∈ (R.image g)ᶜ.powerset :=
    mem_powerset.mpr fun _ he ↦ mem_compl.mpr (mem_sdiff.mp he).2
  rw [chance_eq μ, chance_eq μ, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ μ.pos.le
  rw [← sum_fiberwise_of_maps_to out, ← sum_fiberwise_of_maps_to out, mul_sum]
  refine sum_le_sum fun B hb ↦ ?_
  have hd : Disjoint B (R.image g) :=
    disjoint_left.mpr fun _ he ↦ mem_compl.mp (mem_powerset.mp hb he)
  have split (A : Finset F) (ha : A ∈ univ.filter fun A ↦ read A = B) :
      A \ R.image g = B := (mem_filter.mp ha).2
  by_cases hq' : Q B
  · obtain ⟨f, h⟩ := maps B hd hq'
    refine le_trans (le_of_eq (sum_congr rfl fun A ha ↦ ?_))
      ((h.fiber_le hd hu hv huv hq (monotone_indicator hP)).trans_eq ?_)
    · rw [split A ha, and_iff_left hq']
      rfl
    · refine congrArg (chance (H.fk v hv q (zero_lt_one.trans_le hq)) P * ·)
        (sum_congr rfl fun A ha ↦ ?_)
      rw [split A ha, ite_eq_left hq', mul_one]
      rfl
  have zero (A : Finset F) (ha : A ∈ univ.filter fun A ↦ read A = B) :
      ¬ Q (A \ R.image g) := (split A ha).symm ▸ hq'
  rw [sum_eq_zero (fun A ha ↦ by simp [zero A ha]),
    sum_eq_zero (fun A ha ↦ by simp [zero A ha]), mul_zero]

end StatMech.Tiles.Occupation
