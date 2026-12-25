module

public import StatMech.FK.Separation.Lump
import StatMech.FK.DualWeight

/-!
# Opening the edges of a tile

Let `T` be a set of edges. Given the edges outside `T`, the conditional probability that all edges
of `T` are open is `tileProb`. It increases with the edges outside `T` and has a lower bound that
does not depend on them. The difference between this probability and the indicator of the event
has conditional mean zero. Its product with an observable `g` has the mean of
`tileProb T A * (g A - g (A ∪ T))`, and this takes the place of a conditional FKG inequality.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

/-- A sum over all sets, split into the parts outside and inside `T`. -/
theorem sum_univ_split {E : Type*} [Fintype E] (T : Finset E) (f : Finset E → ℝ) :
    ∑ A, f A = ∑ B ∈ Tᶜ.powerset, ∑ S ∈ T.powerset, f (B ∪ S) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun A ↦ (A \ T, A ∩ T)) (fun _ _ ↦ mem_univ _)
    (fun A _ ↦ ?_) (fun p hp ↦ ?_) (fun A _ ↦ sdiff_union_inter A T) fun _ _ ↦ rfl
  · simp only [mem_product, mem_powerset]
    exact ⟨fun e he ↦ mem_compl.mpr (mem_sdiff.mp he).2, inter_subset_right⟩
  · simp only [mem_product, mem_powerset] at hp
    have h : ∀ e ∈ p.1, e ∉ T := fun e he ↦ mem_compl.mp (hp.1 he)
    refine Prod.ext ?_ ?_
    · ext e
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨he, hT⟩ ↦ he.resolve_right fun h' ↦ hT (hp.2 h'), fun he ↦ ⟨.inl he, h e he⟩⟩
    · ext e
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨he, hT⟩ ↦ he.resolve_left fun h' ↦ h e h' hT, fun he ↦ ⟨.inr he, hp.2 he⟩⟩

variable {V E : Type*} [Fintype V] (G : Network V E)

/-- One more open edge removes at most one cluster. -/
theorem count_le_add_card (A X : Finset E) : G.count A ≤ G.count (A ∪ X) + #X := by
  induction X using Finset.induction_on with
  | empty => rw [union_empty, card_empty, add_zero]
  | insert e X he ih =>
    have h := G.count_insert (A ∪ X) e
    rw [union_insert, card_insert_of_notMem he]
    split_ifs at h <;> omega

variable (v : E → ℝ) (q : ℝ)

/-- The total weight of the edges inside `T`, given the edges of `A` outside `T`. -/
def innerSum (T A : Finset E) : ℝ := ∑ S ∈ T.powerset, bondMass v S * q ^ G.count (A \ T ∪ S)

/-- The conditional probability that all edges of `T` are open, given the edges of `A` outside
`T`. -/
def tileProb (T A : Finset E) : ℝ := bondMass v T * q ^ G.count (A ∪ T) / G.innerSum v q T A

/-- The conditional probability minus the indicator of the event. -/
def excess (T A : Finset E) : ℝ := G.tileProb v q T A - if T ⊆ A then 1 else 0

variable {v q} {T A B : Finset E}

theorem innerSum_pos (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) (T A : Finset E) :
    0 < G.innerSum v q T A :=
  sum_pos' (fun S _ ↦ mul_nonneg (bondMass_nonneg hv S) (pow_nonneg hq.le _))
    ⟨∅, empty_mem_powerset T, by
      rw [bondMass, prod_empty, one_mul]
      exact pow_pos hq _⟩

theorem tileProb_congr (h : A \ T = B \ T) : G.tileProb v q T A = G.tileProb v q T B := by
  rw [tileProb, tileProb, innerSum, innerSum, h, ← sdiff_union_self_eq_union (s := A),
    ← sdiff_union_self_eq_union (s := B), h]

theorem tileProb_nonneg (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) (T A : Finset E) :
    0 ≤ G.tileProb v q T A :=
  div_nonneg (mul_nonneg (bondMass_nonneg hv T) (pow_nonneg hq.le _)) (G.innerSum_pos hv hq T A).le

theorem tileProb_le_one (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) (T A : Finset E) :
    G.tileProb v q T A ≤ 1 := by
  refine (div_le_one (G.innerSum_pos hv hq T A)).mpr ?_
  have := single_le_sum (f := fun S ↦ bondMass v S * q ^ G.count (A \ T ∪ S))
    (fun S _ ↦ mul_nonneg (bondMass_nonneg hv S) (pow_nonneg hq.le _)) (mem_powerset_self T)
  simpa only [sdiff_union_self_eq_union, innerSum] using this

/-- A lower bound that does not depend on the other edges. -/
theorem le_tileProb (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (T A : Finset E) :
    ∏ e ∈ T, v e / (v e + q) ≤ G.tileProb v q T A := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hden : 0 < ∏ e ∈ T, (v e + q) := prod_pos fun e _ ↦ add_pos_of_nonneg_of_pos (hv e) hq₀
  rw [prod_div_distrib, tileProb, div_le_div_iff₀ hden (G.innerSum_pos hv hq₀ T A), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bondMass_nonneg hv T)
  rw [prod_add, mul_sum]
  refine sum_le_sum fun S hS ↦ ?_
  have hc := G.count_le_add_card (A \ T ∪ S) (T \ S)
  have hu : A \ T ∪ S ∪ T \ S = A ∪ T := by
    have := mem_powerset.mp hS
    ext e
    simp only [mem_union, mem_sdiff]
    have : e ∈ S → e ∈ T := fun h ↦ this h
    tauto
  rw [hu] at hc
  rw [prod_const]
  calc bondMass v S * q ^ G.count (A \ T ∪ S)
      ≤ bondMass v S * q ^ (G.count (A ∪ T) + #(T \ S)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hc) (bondMass_nonneg hv S)
    _ = _ := by
        rw [pow_add, bondMass]
        ring

/-- The conditional probability increases with the other edges. -/
theorem tileProb_mono (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (h : A ⊆ B) :
    G.tileProb v q T A ≤ G.tileProb v q T B := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  rw [tileProb, tileProb, div_le_div_iff₀ (G.innerSum_pos hv hq₀ T A) (G.innerSum_pos hv hq₀ T B),
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bondMass_nonneg hv T)
  rw [innerSum, innerSum, mul_sum, mul_sum]
  refine sum_le_sum fun S hS ↦ ?_
  have hS := mem_powerset.mp hS
  have hi : (A ∪ T) ∩ (B \ T ∪ S) = A \ T ∪ S := by
    ext e
    have h₁ : e ∈ S → e ∈ T := fun h ↦ hS h
    have h₂ : e ∈ A → e ∈ B := fun h' ↦ h h'
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hu : A ∪ T ∪ (B \ T ∪ S) = B ∪ T := by
    ext e
    have h₁ : e ∈ S → e ∈ T := fun h ↦ hS h
    have h₂ : e ∈ A → e ∈ B := fun h' ↦ h h'
    simp only [mem_union, mem_sdiff]
    tauto
  have hc := G.count_supermodular (A ∪ T) (B \ T ∪ S)
  rw [hi, hu] at hc
  calc q ^ G.count (A ∪ T) * (bondMass v S * q ^ G.count (B \ T ∪ S))
      = bondMass v S * q ^ (G.count (A ∪ T) + G.count (B \ T ∪ S)) := by rw [pow_add]; ring
    _ ≤ bondMass v S * q ^ (G.count (A \ T ∪ S) + G.count (B ∪ T)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hc) (bondMass_nonneg hv S)
    _ = _ := by rw [pow_add]; ring

theorem excess_sq_le (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) (T A : Finset E) :
    G.excess v q T A ^ 2 ≤ 1 := by
  have h₀ := G.tileProb_nonneg hv hq T A
  have h₁ := G.tileProb_le_one hv hq T A
  unfold excess
  split_ifs <;> nlinarith

/-- The excess of `T` increases if edges outside `T` are opened. -/
theorem excess_mono (hv : ∀ e, 0 ≤ v e) (hq : 1 ≤ q) (h : Disjoint T B) :
    G.excess v q T A ≤ G.excess v q T (A ∪ B) := by
  have h₁ := G.tileProb_mono (T := T) hv hq (subset_union_left : A ⊆ A ∪ B)
  have h₂ : T ⊆ A ∪ B ↔ T ⊆ A :=
    ⟨fun hT e he ↦ (mem_union.mp (hT he)).resolve_right (Finset.disjoint_left.mp h he),
      fun hT ↦ hT.trans subset_union_left⟩
  simp only [excess, h₂]
  linarith

variable [Fintype E]

/-- Opening the edges of `T` has the conditional probability `tileProb`. -/
theorem sum_open (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) (T : Finset E) (g : Finset E → ℝ) :
    ∑ A, G.fkMass v q A * (if T ⊆ A then g A else 0) =
      ∑ A, G.fkMass v q A * (G.tileProb v q T A * g (A ∪ T)) := by
  rw [sum_univ_split T, sum_univ_split T]
  refine sum_congr rfl fun B hB ↦ ?_
  have hB : ∀ e ∈ B, e ∉ T := fun e he ↦ mem_compl.mp (mem_powerset.mp hB he)
  have hBT : B \ T = B := sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr hB)
  have hm : ∀ S ∈ T.powerset, G.fkMass v q (B ∪ S) =
      bondMass v B * (bondMass v S * q ^ G.count (B ∪ S)) := by
    intro S hS
    rw [fkMass, bondMass, prod_union (Finset.disjoint_left.mpr fun e he he' ↦
      hB e he (mem_powerset.mp hS he')), mul_assoc]
    rfl
  rw [sum_eq_single_of_mem T (mem_powerset_self T) fun S hS hne ↦ ?_]
  · rw [ite_eq_left subset_union_right, hm T (mem_powerset_self T)]
    have hr : ∀ S ∈ T.powerset, G.fkMass v q (B ∪ S) *
        (G.tileProb v q T (B ∪ S) * g (B ∪ S ∪ T)) =
          bondMass v B * (bondMass v S * q ^ G.count (B \ T ∪ S)) *
            (G.tileProb v q T B * g (B ∪ T)) := by
      intro S hS
      have hS' := mem_powerset.mp hS
      rw [hm S hS, union_assoc, union_eq_right.mpr hS', hBT, G.tileProb_congr (B := B)]
      ext e
      have : e ∈ S → e ∈ T := fun h ↦ hS' h
      simp only [mem_sdiff, mem_union]
      tauto
    rw [sum_congr rfl hr, ← sum_mul, ← mul_sum, ← innerSum, tileProb]
    have := (G.innerSum_pos hv hq T B).ne'
    field_simp
  · rw [ite_eq_right, mul_zero]
    intro h
    exact hne ((mem_powerset.mp hS).antisymm fun e he ↦
      (mem_union.mp (h he)).resolve_left fun h' ↦ hB e h' he)

/-- The excess of `T` has conditional mean zero. Its product with `g` sees only the change of `g`
when `T` is opened. -/
theorem expect_excess (hv : ∀ e, 0 ≤ v e) (hq : 0 < q) (T : Finset E) (g : Finset E → ℝ) :
    (G.fk v hv q hq).expect (fun A ↦ G.excess v q T A * g A) =
      (G.fk v hv q hq).expect fun A ↦ G.tileProb v q T A * (g A - g (A ∪ T)) := by
  have h := G.sum_open hv hq T g
  unfold Weight.expect
  congr 1
  change ∑ A, G.fkMass v q A * (G.excess v q T A * g A) =
    ∑ A, G.fkMass v q A * (G.tileProb v q T A * (g A - g (A ∪ T)))
  simp only [excess, sub_mul, mul_sub, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [h]

end StatMech.Network
