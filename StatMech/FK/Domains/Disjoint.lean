module

public import StatMech.FK.Domains.Law
public import StatMech.FK.Continuity.Resample

/-!
# Increasing events in disjoint sets

Let `D i` be disjoint subsets of `D`, and let `𝓕 i` be increasing events. Under the free law on `D`
the probability that no `𝓕 i` occurs is at most the product of the probabilities that `𝓕 i` does not
occur in the free law on `D i` (`pr_forall_not_le`).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain
open StatMech.Network

section Network
variable {W E : Type*} [Fintype W] [Fintype E] {G : Network W E} {v w : E → ℝ} {q : ℝ}

/-- Given the edges outside `R`, an increasing event for the edges in `R` is at least as likely as
in the law without the edges outside `R`. -/
theorem chance_and_not_le (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hq : 1 ≤ q) {R : Finset E}
    (h₁ : ∀ e ∈ R, w e = v e) (h₀ : ∀ e ∉ R, w e = 0) {F : Finset E → Prop} (hF : Monotone F)
    (H : Finset E → Prop) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ H (A \ R) ∧ ¬ F (A ∩ R)) ≤
      chance (G.fk w hw q (zero_lt_one.trans_le hq)) (fun A ↦ ¬ F A) *
        chance (G.fk v hv q (zero_lt_one.trans_le hq)) fun A ↦ H (A \ R) := by
  have hq₀ := zero_lt_one.trans_le hq
  set p := chance (G.fk w hw q hq₀) fun A ↦ ¬ F A
  have hm (A : Finset E) : 0 ≤ G.fkMass v q A := G.fkMass_nonneg v hv hq₀.le A
  have key : ∀ B ⊆ Rᶜ, ∑ S ∈ R.powerset, G.fkMass v q (B ∪ S) * (if ¬ F S then 1 else 0) ≤
      p * ∑ S ∈ R.powerset, G.fkMass v q (B ∪ S) := by
    intro B hB
    have hsum : ∀ f : Finset E → ℝ, ∑ S, (if S ⊆ R then G.fkMass v q (B ∪ S) else 0) * f S =
        ∑ S ∈ R.powerset, G.fkMass v q (B ∪ S) * f S := by
      intro f
      rw [show (R.powerset : Finset (Finset E)) = univ.filter (· ⊆ R) by ext S; simp, sum_filter]
      refine sum_congr rfl fun S _ ↦ ?_
      split_ifs
      exacts [rfl, zero_mul _]
    have h₁' := hsum fun _ ↦ 1
    simp only [mul_one] at h₁'
    rcases (sum_nonneg fun S (_ : S ∈ R.powerset) ↦ hm (B ∪ S)).eq_or_lt with h | h
    · refine (sum_le_sum (g := fun S ↦ G.fkMass v q (B ∪ S)) fun S _ ↦ ?_).trans_eq
        (by rw [← h, mul_zero])
      refine mul_le_of_le_one_right (hm _) ?_
      split_ifs <;> norm_num
    let ν : Weight (Finset E) :=
      { mass := fun S ↦ if S ⊆ R then G.fkMass v q (B ∪ S) else 0
        nonneg := fun S ↦ by
          split_ifs
          exacts [hm _, le_rfl]
        pos := h₁'.symm ▸ h }
    have hν : chance (G.fk w hw q hq₀) F ≤ chance ν F := by
      refine Weight.expect_holley _ _ (fun S S' ↦ ?_) (monotone_indicator hF)
      change G.fkMass w q S * (if S' ⊆ R then G.fkMass v q (B ∪ S') else 0) ≤
        G.fkMass w q (S ∩ S') * (if S ∪ S' ⊆ R then G.fkMass v q (B ∪ (S ∪ S')) else 0)
      have hr : 0 ≤ G.fkMass w q (S ∩ S') *
          (if S ∪ S' ⊆ R then G.fkMass v q (B ∪ (S ∪ S')) else 0) := by
        refine mul_nonneg (G.fkMass_nonneg w hw hq₀.le _) ?_
        split_ifs
        exacts [hm _, le_rfl]
      have heq : ∀ T ⊆ R, G.fkMass w q T = G.fkMass v q T := fun T hT ↦ by
        rw [fkMass, fkMass, bondMass, bondMass, prod_congr rfl fun e he ↦ h₁ e (hT he)]
      by_cases hS : S ⊆ R
      swap
      · obtain ⟨e, he, heR⟩ := not_subset.mp hS
        rw [show G.fkMass w q S = 0 by
          rw [fkMass, bondMass, prod_eq_zero he (h₀ e heR), zero_mul], zero_mul]
        exact hr
      by_cases hS' : S' ⊆ R
      swap
      · rw [ite_eq_right hS', mul_zero]
        exact hr
      rw [ite_eq_left hS', ite_eq_left (union_subset hS hS'), heq S hS,
        heq _ (inter_subset_left.trans hS)]
      have h := G.fkMass_fkg hv hq S (B ∪ S')
      have h₂ : S ∩ (B ∪ S') = S ∩ S' := by
        ext e
        have := fun he : e ∈ B ↦ mem_compl.mp (hB he)
        have := fun he : e ∈ S ↦ hS he
        simp only [mem_inter, mem_union]
        tauto
      rwa [h₂, union_left_comm] at h
    have h₂ := chance_not ν F
    have h₃ : p = 1 - chance (G.fk w hw q hq₀) F := chance_not _ F
    have h₄ : chance ν (fun S ↦ ¬ F S) ≤ p := by linarith
    rw [chance_eq, div_le_iff₀ ν.pos] at h₄
    have h₅ := hsum fun S ↦ if ¬ F S then 1 else 0
    rw [← h₅, ← h₁']
    convert h₄
  rw [chance_eq (G.fk v hv q hq₀), chance_eq (G.fk v hv q hq₀), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (G.fk v hv q hq₀).pos.le
  suffices h : ∑ A, G.fkMass v q A * (if H (A \ R) ∧ ¬ F (A ∩ R) then 1 else 0) ≤
      p * ∑ A, G.fkMass v q A * (if H (A \ R) then 1 else 0) by convert h <;> rfl
  rw [sum_univ_split R, sum_univ_split R, mul_sum]
  refine sum_le_sum fun B hB ↦ ?_
  have hB := mem_powerset.mp hB
  have hsplit : ∀ S ∈ R.powerset, (B ∪ S) \ R = B ∧ (B ∪ S) ∩ R = S := by
    intro S hS
    have hS := mem_powerset.mp hS
    constructor <;> ext e <;> have h₁ := fun he : e ∈ B ↦ mem_compl.mp (hB he) <;>
      have h₂ := fun he : e ∈ S ↦ hS he <;> simp only [mem_sdiff, mem_inter, mem_union] <;> tauto
  by_cases hH : H B
  · refine le_of_eq_of_le (sum_congr rfl fun S hS ↦ ?_) ((key B hB).trans_eq ?_)
    · rw [(hsplit S hS).1, (hsplit S hS).2]
      simp only [hH, true_and]
    · refine congrArg _ (sum_congr rfl fun S hS ↦ ?_)
      rw [(hsplit S hS).1, ite_eq_left hH, mul_one]
  · rw [sum_eq_zero fun S hS ↦ ?_, sum_eq_zero fun S hS ↦ ?_, mul_zero]
    · rw [(hsplit S hS).1, ite_eq_right hH, mul_zero]
    · rw [(hsplit S hS).1, ite_eq_right fun h ↦ hH h.1, mul_zero]

/-- The version for several disjoint sets of edges. -/
theorem chance_forall_not_inter_le {ι : Type*} (s : Finset ι) (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    {R : ι → Finset E} (hR : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j)) {w : ι → E → ℝ}
    (hw : ∀ i e, 0 ≤ w i e) (h₁ : ∀ i, ∀ e ∈ R i, w i e = v e) (h₀ : ∀ i, ∀ e ∉ R i, w i e = 0)
    {F : ι → Finset E → Prop} (hF : ∀ i, Monotone (F i)) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ ∀ i ∈ s, ¬ F i (A ∩ R i)) ≤
      ∏ i ∈ s, chance (G.fk (w i) (hw i) q (zero_lt_one.trans_le hq)) fun A ↦ ¬ F i A := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact chance_le_one _ _
  | insert j s hj ih =>
    rw [prod_insert hj]
    refine le_trans ?_ ((chance_and_not_le hv (hw j) hq (h₁ j) (h₀ j) (hF j)
      fun A ↦ ∀ i ∈ s, ¬ F i (A ∩ R i)).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (ih
        fun i hi k hk ↦ hR i (mem_insert_of_mem hi) k (mem_insert_of_mem hk))) (chance_nonneg _ _)))
    · refine chance_mono _ fun A hA ↦ ⟨fun i hi h ↦ ?_, hA j (mem_insert_self _ _)⟩
      exact hA i (mem_insert_of_mem hi) (hF i (inter_subset_inter_right sdiff_subset) h)
    · refine chance_mono _ fun A hA i hi h ↦ hA i hi (hF i (fun e he ↦ ?_) h)
      obtain ⟨he, heR⟩ := mem_inter.mp he
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨he, fun he' ↦ ?_⟩, heR⟩
      exact disjoint_left.mp (hR i (mem_insert_of_mem hi) j (mem_insert_self _ _)
        fun h ↦ hj (h ▸ hi)) heR he'

theorem chance_forall_not_le {ι : Type*} (s : Finset ι) (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q)
    {R : ι → Finset E} (hR : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j)) {w : ι → E → ℝ}
    (hw : ∀ i e, 0 ≤ w i e) (h₁ : ∀ i, ∀ e ∈ R i, w i e = v e) (h₀ : ∀ i, ∀ e ∉ R i, w i e = 0)
    {F : ι → Finset E → Prop} (hF : ∀ i, Monotone (F i)) :
    chance (G.fk v hv q (zero_lt_one.trans_le hq)) (fun A ↦ ∀ i ∈ s, ¬ F i A) ≤
      ∏ i ∈ s, chance (G.fk (w i) (hw i) q (zero_lt_one.trans_le hq)) fun A ↦ ¬ F i A :=
  (chance_mono _ fun _ hA i hi h ↦ hA i hi (hF i inter_subset_left h)).trans
    (chance_forall_not_inter_le s hv hq hR hw h₁ h₀ hF)

end Network

variable {V : Type*} {J : Sym2 V → ℝ≥0} {q : ℝ} {hq : 1 ≤ q}

/-- **Increasing events in disjoint sets** are at least as likely as if they were independent. -/
theorem pr_forall_not_le {ι : Type*} (s : Finset ι) {D : Finset V} {D' : ι → Finset V}
    (hD : ∀ i, D' i ⊆ D) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D' i) (D' j))
    {𝓕 : ι → Finset (Sym2 V) → Prop} (hF : ∀ i, Monotone (𝓕 i)) :
    pr J hq D (fun ω ↦ ∀ i ∈ s, ¬ 𝓕 i ω) ≤ ∏ i ∈ s, (1 - pr J hq (D' i) (𝓕 i)) := by
  let R (i : ι) : Finset D.sym2 := {e | e.val ∈ (D' i).sym2}
  have hR (i : ι) (e : D.sym2) : e ∈ R i ↔ e.val ∈ (D' i).sym2 := by simp [R]
  have hi (i : ι) (e : D.sym2) : (∃ e' ∈ (D' i).sym2, Sym2.map (Function.Embedding.refl V) e' =
      e.val) ↔ e ∈ R i := by
    rw [hR]
    simp
  refine (chance_forall_not_le (G := boxNet D) s (fun e ↦ act_nonneg J e) hq (R := R)
    (fun i hi j hj hij ↦ disjoint_left.mpr fun e he he' ↦ ?_)
    (w := fun i ↦ imageAct J (.refl V) (D' i) D) (fun i ↦ imageAct_nonneg _)
    (fun i e he ↦ ite_eq_left ((hi i e).mpr he)) (fun i e he ↦ ite_eq_right fun h ↦
      he ((hi i e).mp h)) (F := fun i A ↦ 𝓕 i (toPairs A))
    fun i A B h ↦ hF i (toPairs_mono h)).trans_eq ?_
  · obtain ⟨e, h⟩ := e
    rw [hR] at he he'
    induction e with
    | _ x y =>
      exact disjoint_left.mp (hdisj i hi j hj hij) (mk_mem_sym2_iff.mp he).1
        (mk_mem_sym2_iff.mp he').1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [pr_eq_of_subset (hD i)]
    exact chance_not _ _

end StatMech.FKDomain
