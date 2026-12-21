module

public import StatMech.Potts.LocalGluing
public import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Amplification in disjoint edge bands

Test each increasing event on the edges of its own band. For its lower bound
close every edge outside that band. Joining such a configuration to another
one preserves all earlier failures, even though these are decreasing events.
Holley comparison therefore gives a uniform trial bound on the remaining mass.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Reveal

variable {E ι : Type*} [DecidableEq E] {s : Finset ι} {D : ι → Finset E}
  {P : ι → Finset E → Prop}

/-- Restricting before testing makes the required support explicit. -/
def missBands (s : Finset ι) (D : ι → Finset E) (P : ι → Finset E → Prop)
    (A : Finset E) : Prop :=
  ∀ i ∈ s, ¬ P i (A ∩ D i)

variable [Fintype E] {μ ν : Weight (Finset E)} {F : Finset E} {H Q : Finset E → Prop}

private theorem subset_of_shut_compl {A : Finset E} (ha : shutEdges Fᶜ A) : A ⊆ F :=
  disjoint_compl_right_iff.mp (disjoint_iff_inter_eq_empty.mpr ha)

/-- No monotonicity is required of the earlier tests. -/
theorem OrderedHistories.shut_missBands (hd : ∀ i ∈ s, Disjoint F (D i)) :
    OrderedHistories (shutEdges Fᶜ) (missBands s D P) := by
  intro A B ha hb
  constructor
  · change (A ∩ B) ∩ Fᶜ = ∅
    rw [inter_right_comm, show A ∩ Fᶜ = ∅ from ha, empty_inter]
  intro i hi
  have h : Disjoint A (D i) := (hd i hi).mono_left (subset_of_shut_compl ha)
  change ¬ P i ((A ∪ B) ∩ D i)
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp h, empty_union]
  exact hb i hi

omit [DecidableEq E] in
private theorem event_not_eq (μ : Weight (Finset E)) (Q : Finset E → Prop) :
    event μ (fun A ↦ ¬ Q A) = 1 - event μ Q := by
  rw [eq_sub_iff_add_eq, event_sum, event_sum, ← sum_add_distrib, ← μ.sum_prob]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases ha : Q A <;> simp [ha]

/-- A trial given any positive history preserved by opening edges of its band. -/
theorem Holley.band_le_after_history (h : Holley μ ν)
    (ho : OrderedHistories (shutEdges Fᶜ) H) (hq : Monotone Q)
    (hf : 0 < event μ (shutEdges Fᶜ)) (hh : 0 < event ν H) :
    event (condition μ _ hf) Q ≤ event (condition ν _ hh) (fun A ↦ Q (A ∩ F)) := by
  have he : event (condition μ _ hf) Q =
      event (condition μ _ hf) (fun A ↦ Q (A ∩ F)) := by
    rw [condition_event, condition_event]
    refine congrArg (fun K ↦ event μ K / event μ (shutEdges Fᶜ)) ?_
    funext A
    apply propext
    exact and_congr_right fun ha ↦ by rw [inter_eq_left.mpr (subset_of_shut_compl ha)]
  rw [he]
  exact (h.under ho hf hh).event_le fun _ _ hab ↦ hq (inter_subset_inter_right hab)

/-- Nonuniform bounds, including the case of a null history. The sampled law
may itself be above the reference law in Holley's order. -/
theorem Holley.missBands_le_prod (h : Holley μ ν) (hd : (s : Set ι).PairwiseDisjoint D)
    (hm : ∀ i ∈ s, Monotone (P i)) {δ : ι → ℝ}
    (hl : ∀ i ∈ s, ∃ hf : 0 < event μ (shutEdges (D i)ᶜ), δ i ≤ event (condition μ _ hf) (P i)) :
    event ν (missBands s D P) ≤ ∏ i ∈ s, (1 - δ i) := by
  induction s using Finset.induction_on with
  | empty => simp [missBands, event]
  | @insert i s hi ih =>
    have hi' : i ∈ insert i s := mem_insert_self _ _
    have hs : s ⊆ insert i s := subset_insert _ _
    have prev := ih (hd.subset hs) (fun j hj ↦ hm j (hs hj)) (fun j hj ↦ hl j (hs hj))
    obtain ⟨hf, hlower⟩ := hl i hi'
    have hnonneg : 0 ≤ 1 - δ i := by
      refine le_trans ?_ (sub_le_sub_left hlower 1)
      rw [← event_not_eq]
      exact event_nonneg _ _
    let H := missBands s D P
    let Q := fun A ↦ P i (A ∩ D i)
    have he : missBands (insert i s) D P = fun A ↦ H A ∧ ¬ Q A := by
      funext A
      simp only [H, Q, missBands, forall_mem_insert, and_comm]
    rw [he, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left prev hnonneg)
    rcases (event_nonneg ν H).eq_or_lt with hz | hh
    · change joint ν H (fun A ↦ ¬ Q A) ≤ (1 - δ i) * event ν H
      rw [joint_zero ν hz.symm, ← hz, mul_zero]
    have ho : OrderedHistories (shutEdges (D i)ᶜ) H :=
      OrderedHistories.shut_missBands fun j hj ↦
        hd hi' (hs hj) (fun hij ↦ hi (hij.symm ▸ hj))
    have hq : δ i ≤ event (condition ν H hh) Q :=
      hlower.trans (h.band_le_after_history ho (hm i hi') hf hh)
    have hb := sub_le_sub_left hq 1
    rw [← event_not_eq, condition_event, div_le_iff₀ hh] at hb
    exact hb

variable {δ : ℝ}

theorem Holley.missBands_le_pow (h : Holley μ ν) (hd : (s : Set ι).PairwiseDisjoint D)
    (hm : ∀ i ∈ s, Monotone (P i))
    (hl : ∀ i ∈ s, ∃ hf : 0 < event μ (shutEdges (D i)ᶜ), δ ≤ event (condition μ _ hf) (P i)) :
    event ν (missBands s D P) ≤ (1 - δ) ^ s.card := by
  simpa only [prod_const] using h.missBands_le_prod hd hm (δ := fun _ ↦ δ) hl

omit [DecidableEq E] in
private theorem event_le_of_imp (h : ∀ A, H A → Q A) : event ν H ≤ event ν Q := by
  apply ν.expect_mono
  intro A
  by_cases hh : H A
  · simp [hh, h A hh]
  simp only [ite_eq_right hh]
  split <;> norm_num

/-- One successful band suffices. The tree may query edges in any order. -/
theorem Tree.failureProbability_le_of_bands (T : Tree E) (h : Holley μ ν)
    (hd : (s : Set ι).PairwiseDisjoint D) (hm : ∀ i ∈ s, Monotone (P i))
    (hl : ∀ i ∈ s, ∃ hf : 0 < event μ (shutEdges (D i)ᶜ), δ ≤ event (condition μ _ hf) (P i))
    (hit : ∀ i ∈ s, ∀ A, P i (A ∩ D i) → T.success A) :
    T.failureProbability ν ≤ (1 - δ) ^ s.card := by
  refine le_trans ?_ (h.missBands_le_pow hd hm hl)
  exact event_le_of_imp fun A ht i hi hp ↦ ht (hit i hi A hp)

end StatMech.Reveal

namespace StatMech.Network
open Reveal

variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) {q : ℝ}

/-- The empty configuration witnesses positivity, even for vanishing activities. -/
theorem fk_shut_pos (hq : 0 < q) (F : Finset E) :
    0 < event (G.fk v hv q hq) (shutEdges F) := by
  rw [event_sum]
  apply sum_pos'
  · intro A _
    split
    · exact Weight.prob_nonneg _ _
    exact le_rfl
  refine ⟨∅, mem_univ _, ?_⟩
  rw [ite_eq_left (by simp [shutEdges]), Weight.prob]
  apply mul_pos (inv_pos.mpr (G.fk v hv q hq).total_pos)
  simpa [fk, fkMass, bondMass] using pow_pos hq (G.count ∅)

/-- Missing all the original tests implies missing all the restricted ones.
Only the lower probabilities on isolated bands are needed. -/
theorem fk_miss_le_pow (hq : 1 ≤ q) {s : Finset ι} {D : ι → Finset E}
    {P : ι → Finset E → Prop} {δ : ℝ} (hd : (s : Set ι).PairwiseDisjoint D)
    (hm : ∀ i ∈ s, Monotone (P i))
    (hl : ∀ i ∈ s,
      δ ≤ event (condition _ _ (G.fk_shut_pos hv (zero_lt_one.trans_le hq) (D i)ᶜ)) (P i)) :
    event (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ ∀ i ∈ s, ¬ P i A) ≤
      (1 - δ) ^ s.card := by
  have h := G.fk_holley hv le_rfl hq le_rfl
  refine le_trans ?_ (h.missBands_le_pow hd hm (δ := δ) fun i hi ↦ ⟨_, hl i hi⟩)
  exact event_le_of_imp fun _ ha i hi hp ↦ ha i hi (hm i hi inter_subset_left hp)

end StatMech.Network

namespace StatMech.ThreeState.SquareBox
open Reveal

variable {m : ℕ} {ι : Type*} {s : Finset ι} {D : ι → Finset (Edge m)}
  {P : ι → Finset (Edge m) → Prop} {δ u v R S ε a : ℝ}

private theorem square_holley (m : ℕ) : Holley (squareFK m) (squareFK m) :=
  (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)

theorem failureProbability_le_of_bands (T : Reveal.Tree (Edge m))
    (hd : (s : Set ι).PairwiseDisjoint D) (hm : ∀ i ∈ s, Monotone (P i))
    (hl : ∀ i ∈ s, δ ≤ event (shutLaw (D i)ᶜ) (P i))
    (hit : ∀ i ∈ s, ∀ A, P i (A ∩ D i) → T.success A) :
    T.failureProbability (squareFK m) ≤ (1 - δ) ^ s.card :=
  T.failureProbability_le_of_bands (square_holley m) hd hm
    (fun i hi ↦ ⟨shut_pos _, hl i hi⟩) hit

namespace Increasing

/-- Edges missing one disc and touching the next one. The smaller endpoint
radius determines the band, even if the edge crosses several radii. -/
def ringEdges (m : ℕ) (r : ℕ → ℝ) (i : ℕ) : Finset (Edge m) :=
  beyond (r i) m \ beyond (r (i + 1)) m

theorem ringEdges_disjoint (m : ℕ) {r : ℕ → ℝ} (hr : Monotone r) (s : Set ℕ) :
    s.PairwiseDisjoint (ringEdges m r) := by
  have aux {i j : ℕ} (h : i < j) : Disjoint (ringEdges m r i) (ringEdges m r j) :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2
      (beyond_anti m (hr (Nat.succ_le_of_lt h)) (mem_sdiff.mp hj).1)
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim aux fun h ↦ (aux h).symm

/-- Any band witness which joins the two arms gives the bridge. -/
theorem Bridge.of_bands (hd : (s : Set ι).PairwiseDisjoint D)
    (hm : ∀ i ∈ s, Monotone (P i)) (hl : ∀ i ∈ s, δ ≤ event (shutLaw (D i)ᶜ) (P i))
    (join : ∀ i ∈ s, ∀ A, (point v).atBox m A → (cross u R).atBox m A →
      P i (A ∩ D i) → (point R).atBox m A)
    (cost : (1 - δ) ^ s.card ≤ ε) : Bridge u v R ε m := by
  have hb := (square_holley m).missBands_le_pow hd hm (δ := δ)
    fun i hi ↦ ⟨shut_pos _, hl i hi⟩
  refine ⟨fun A ↦ ¬ missBands s D P A, ?_, ?_, ?_⟩
  · intro A B hab ha hb
    exact ha fun i hi hp ↦ hb i hi (hm i hi (inter_subset_inter_right hab) hp)
  · rw [event_not_eq]
    exact sub_le_sub_left (hb.trans cost) 1
  intro A hx hy ha
  by_contra hn
  exact ha fun i hi hp ↦ hn (join i hi A hx hy hp)

/-- Convert the band bounds into the relative failure budget of local gluing.
The trace and cover hypotheses concern the two targets, whereas the ring
probabilities are under fixed free boundary conditions. -/
theorem Glued.of_bands (L : LocalGluing m u v a) (T : Reveal.Tree (Edge m)) (cut : CutRule m)
    (tr : Traces u v cut L.failure T (fun _ ↦ True) ((cross u R).atBox m))
    (ts : Traces u v cut L.failure T (fun _ ↦ True) ((cross u S).atBox m))
    (cover : L.root.Covers ((cross u R).atBox m) (((cross u R).both (point v)).atBox m))
    (hs : s.Nonempty) (hd : (s : Set ι).PairwiseDisjoint D)
    (hm : ∀ i ∈ s, Monotone (P i)) (hδ : 0 < δ)
    (hl : ∀ i ∈ s, δ ≤ event (shutLaw (D i)ᶜ) (P i))
    (hit : ∀ i ∈ s, ∀ A, P i (A ∩ D i) → T.success A)
    (cost : (1 - δ) ^ s.card * a ^ 2 ≤ ε) : Glued u v R S ε m := by
  refine ⟨a, (1 - δ) ^ s.card, L, T, cut, tr, ts, cover, ?_,
    failureProbability_le_of_bands T hd hm hl hit, cost⟩
  obtain ⟨i, hi⟩ := hs
  have hn : 0 ≤ 1 - δ := by
    refine le_trans ?_ (sub_le_sub_left (hl i hi) 1)
    rw [← event_not_eq]
    exact event_nonneg _ _
  exact pow_lt_one₀ hn (sub_lt_self _ hδ) (card_ne_zero.mpr ⟨i, hi⟩)

variable {c : ℝ}

/-- Bands at a fixed scale ratio, starting at radius `u`. -/
def geometricRings (m : ℕ) (u c : ℝ) := ringEdges m (fun i ↦ c ^ i * u)

/-- Pack full bands up to radius `R`. Dropping the incomplete last band costs
at most one factor of `(1 - δ)⁻¹`. -/
theorem geometricRings_pack (m : ℕ) (hu : 0 < u) (hur : u ≤ R) (hc : 1 < c)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ k : ℕ, (∀ i ∈ range k, c ^ (i + 1) * u ≤ R) ∧
      (range k : Set ℕ).PairwiseDisjoint (geometricRings m u c) ∧
      (1 - δ) ^ k ≤ (u / R) ^ (-Real.log (1 - δ) / Real.log c) / (1 - δ) := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hur) hc
  refine ⟨k, ?_, ?_, ?_⟩
  · intro i hi
    exact (le_div_iff₀ hu).mp ((pow_le_pow_right₀ hc.le (mem_range.mp hi)).trans hk)
  · exact ringEdges_disjoint m (fun _ _ hij ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc.le hij) hu.le) _
  have hc₀ := zero_lt_one.trans hc
  have hd := sub_pos.mpr hδ'
  have hlog := Real.log_pos hc
  let β := -Real.log (1 - δ) / Real.log c
  have hβ : 0 < β := div_pos (neg_pos.mpr (Real.log_neg hd (sub_lt_self _ hδ))) hlog
  have hb : (c⁻¹) ^ β = 1 - δ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hc₀), Real.log_inv, neg_mul]
    unfold β
    rw [mul_div_cancel₀ _ hlog.ne', neg_neg, Real.exp_log hd]
  have ht : (c⁻¹) ^ (k + 1) ≤ u / R := by
    rw [inv_pow, ← inv_div]
    exact inv_anti₀ (div_pos (hu.trans_le hur) hu) hk'.le
  rw [le_div_iff₀ hd, ← pow_succ]
  calc
    _ = ((c⁻¹) ^ (k + 1)) ^ β := by
      rw [← Real.rpow_natCast_mul (inv_nonneg.mpr hc₀.le), mul_comm,
        Real.rpow_mul_natCast (inv_nonneg.mpr hc₀.le), hb]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hc₀.le) _) ht hβ.le

/-- A scale-independent lower bound on every complete free ring yields
power decay in the ratio of the inner radius to the outer radius. -/
theorem failureProbability_le_rpow (T : Reveal.Tree (Edge m))
    (hu : 0 < u) (hur : u ≤ R) (hc : 1 < c) (hδ : 0 < δ) (hδ' : δ < 1)
    {Q : ℕ → Finset (Edge m) → Prop}
    (hm : ∀ i : ℕ, c ^ (i + 1) * u ≤ R → Monotone (Q i))
    (hl : ∀ i : ℕ, c ^ (i + 1) * u ≤ R →
      δ ≤ event (shutLaw (geometricRings m u c i)ᶜ) (Q i))
    (hit : ∀ i : ℕ, c ^ (i + 1) * u ≤ R → ∀ A,
      Q i (A ∩ geometricRings m u c i) → T.success A) :
    T.failureProbability (squareFK m) ≤
      (u / R) ^ (-Real.log (1 - δ) / Real.log c) / (1 - δ) := by
  obtain ⟨k, hk, hd, hb⟩ := geometricRings_pack m hu hur hc hδ hδ'
  rw [← card_range k] at hb
  exact (failureProbability_le_of_bands T hd (fun i hi ↦ hm i (hk i hi))
    (fun i hi ↦ hl i (hk i hi)) (fun i hi ↦ hit i (hk i hi))).trans hb

end Increasing
end StatMech.ThreeState.SquareBox
