module

public import StatMech.FK.Separation.Clusters
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Comparison of the part outside some clusters with the full graph

Sums over the undecided edges `R`, where the edges of `C` are open in any case. Given some of the
clusters, the other edges form a random-cluster configuration on the remaining vertices. The four
functions theorem compares it with the configuration on the full graph. Both the exploration of
the large clusters and the exploration of the clusters joined to the ghost are of this form.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped FinsetFamily
namespace StatMech.Network

variable {V E : Type*} {v : E → ℝ}

/-- The sum over all sets of open edges in `R`, if the edges of `C` are also open. -/
def total (v : E → ℝ) (C R : Finset E) (F : Finset E → ℝ) : ℝ :=
  ∑ A ∈ R.powerset, bondMass v A * F (C ∪ A)

section Total
variable {C R : Finset E} {F F' : Finset E → ℝ}

theorem bondMass_nonneg (hv : ∀ e, 0 ≤ v e) (A : Finset E) : 0 ≤ bondMass v A :=
  prod_nonneg fun e _ ↦ hv e

theorem total_mono (hv : ∀ e, 0 ≤ v e) (h : ∀ X, C ⊆ X → F X ≤ F' X) :
    total v C R F ≤ total v C R F' :=
  sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (h _ subset_union_left) (bondMass_nonneg hv _)

theorem total_nonneg (hv : ∀ e, 0 ≤ v e) (h : ∀ X, C ⊆ X → 0 ≤ F X) : 0 ≤ total v C R F :=
  sum_nonneg fun _ _ ↦ mul_nonneg (bondMass_nonneg hv _) (h _ subset_union_left)

theorem total_pos (hv : ∀ e, 0 ≤ v e) (h : ∀ X, C ⊆ X → 0 < F X) : 0 < total v C R F := by
  refine sum_pos' (fun _ _ ↦ mul_nonneg (bondMass_nonneg hv _) (h _ subset_union_left).le)
    ⟨∅, empty_mem_powerset R, ?_⟩
  simpa [bondMass] using h (C ∪ ∅) subset_union_left

theorem total_congr (h : ∀ X, C ⊆ X → F X = F' X) : total v C R F = total v C R F' :=
  sum_congr rfl fun _ _ ↦ by rw [h _ subset_union_left]

theorem total_add : total v C R (fun X ↦ F X + F' X) = total v C R F + total v C R F' := by
  simp only [total, mul_add, sum_add_distrib]

theorem total_const_mul (a : ℝ) : total v C R (fun X ↦ a * F X) = a * total v C R F := by
  simp only [total, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem total_sum {ι : Type*} (s : Finset ι) (f : ι → Finset E → ℝ) :
    total v C R (fun X ↦ ∑ i ∈ s, f i X) = ∑ i ∈ s, total v C R (f i) := by
  simp only [total, mul_sum]
  exact sum_comm

/-- The edge `e` is closed, or it is open. -/
theorem total_insert {e : E} (he : e ∉ R) :
    total v C (insert e R) F = total v C R F + v e * total v (insert e C) R F := by
  rw [total, sum_powerset_insert he, total, total, mul_sum]
  congr 1
  refine sum_congr rfl fun A hA ↦ ?_
  have heA : e ∉ A := fun h ↦ he (mem_powerset.mp hA h)
  rw [bondMass, prod_insert heA, union_insert, insert_union, bondMass, mul_assoc]

end Total

variable [Fintype V] {G : Network V E}

theorem closed_of_mem {A : Finset E} {K : Finset V} (hK : K ∈ G.clusters A) : G.Closed K A := by
  intro e he
  have hc := G.isCells A
  have hl := cluster_eq (G.edge_linked A he)
  constructor
  · intro h
    rw [← hc.uniq K hK _ h, hl]
    exact hc.self _
  · intro h
    rw [← hc.uniq K hK _ h, ← hl]
    exact hc.self _

/-- Edges that do not touch the clusters in `U` play no role for them. -/
theorem subset_clusters_iff {U : Finset (Finset V)} {X D : Finset E}
    (hD : ∀ e ∈ D, G.src e ∈ (U.biUnion id)ᶜ ∧ G.dst e ∈ (U.biUnion id)ᶜ) :
    U ⊆ G.clusters (X ∪ D) ↔ U ⊆ G.clusters X := by
  have hout : ∀ K ∈ U, ∀ e ∈ D, G.src e ∉ K ∧ G.dst e ∉ K := fun K hK e he ↦
    ⟨fun h ↦ mem_compl.mp (hD e he).1 (mem_biUnion.mpr ⟨K, hK, h⟩),
      fun h ↦ mem_compl.mp (hD e he).2 (mem_biUnion.mpr ⟨K, hK, h⟩)⟩
  have hinner : ∀ K ∈ U, G.inner K (X ∪ D) = G.inner K X := by
    intro K hK
    rw [inner, filter_union, filter_eq_empty_iff.mpr fun e he h ↦ (hout K hK e he).1 h.1,
      union_empty]
    rfl
  constructor
  · intro h K hK
    obtain ⟨x, hx⟩ := (G.isCells _).nonempty K (h hK)
    have h₁ := closed_of_mem (h hK)
    have h₂ : G.Closed K X := fun e he ↦ h₁ e (mem_union_left _ he)
    rw [← (G.isCells _).uniq K (h hK) x hx, ← cluster_inner h₁ hx, hinner K hK,
      cluster_inner h₂ hx]
    exact (G.isCells _).mem x
  · intro h K hK
    obtain ⟨x, hx⟩ := (G.isCells _).nonempty K (h hK)
    have h₂ := closed_of_mem (h hK)
    have h₁ : G.Closed K (X ∪ D) := fun e he ↦ (mem_union.mp he).elim (h₂ e) fun he ↦
      iff_of_false (hout K hK e he).1 (hout K hK e he).2
    rw [← (G.isCells _).uniq K (h hK) x hx, ← cluster_inner h₂ hx, ← hinner K hK,
      cluster_inner h₁ hx]
    exact (G.isCells _).mem x

/-- A sum over sets of clusters, with weight `a` for the set and factors `c` for the others. -/
def peel (a : Finset (Finset V) → ℝ) (c : Finset V → ℝ) (C : Finset (Finset V)) : ℝ :=
  ∑ U ∈ C.powerset, a U * ∏ K ∈ C \ U, c K

private def fiber (v : E → ℝ) (G : Network V E) (C R : Finset E) (U : Finset (Finset V))
    (c : Finset V → ℝ) : ℝ :=
  total v C R fun X ↦ if U ⊆ G.clusters X then ∏ K ∈ G.clusters X \ U, c K else 0

private theorem total_peel (C R : Finset E) (a : Finset (Finset V) → ℝ) (c : Finset V → ℝ) :
    total v C R (fun X ↦ peel a c (G.clusters X)) = ∑ U, a U * fiber v G C R U c := by
  simp only [fiber, ← total_const_mul]
  rw [← total_sum]
  refine total_congr fun X _ ↦ ?_
  simp only [peel, mul_ite, mul_zero, ← sum_filter]
  exact sum_congr (by ext U; simp) fun _ _ ↦ rfl

/-- The sum factorizes over the edges inside the remaining vertices and the other edges. -/
private theorem fiber_eq (C R : Finset E) (U : Finset (Finset V)) (c : Finset V → ℝ) :
    c ∅ ^ #(U.biUnion id) * fiber v G C R U c =
      total v C (R.filter fun e ↦ ¬ (G.src e ∈ (U.biUnion id)ᶜ ∧ G.dst e ∈ (U.biUnion id)ᶜ))
          (fun X ↦ if U ⊆ G.clusters X then 1 else 0) *
        total v (G.inner (U.biUnion id)ᶜ C) (G.inner (U.biUnion id)ᶜ R)
          (fun X ↦ ∏ K ∈ G.clusters X, c (K ∩ (U.biUnion id)ᶜ)) := by
  set W := (U.biUnion id)ᶜ with hW
  rw [fiber, ← total_const_mul, total, total, total, sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun A ↦ (A.filter fun e ↦ ¬ (G.src e ∈ W ∧ G.dst e ∈ W), G.inner W A))
    (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hA)),
      mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hA))⟩
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp h₁).trans (filter_subset _ _))
      ((mem_powerset.mp h₂).trans (filter_subset _ _)))
  · intro A _
    rw [union_comm]
    exact filter_union_filter_not_eq _ A
  · intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have h₁' : ∀ e ∈ p.1, ¬ (G.src e ∈ W ∧ G.dst e ∈ W) := fun e he ↦
      (mem_filter.mp (mem_powerset.mp h₁ he)).2
    have h₂' : ∀ e ∈ p.2, G.src e ∈ W ∧ G.dst e ∈ W := fun e he ↦
      (mem_filter.mp (mem_powerset.mp h₂ he)).2
    refine Prod.ext ?_ ?_
    · change (p.1 ∪ p.2).filter _ = p.1
      rw [filter_union, filter_true_of_mem h₁',
        filter_eq_empty_iff.mpr fun e he h ↦ h (h₂' e he), union_empty]
    · change (p.1 ∪ p.2).filter _ = p.2
      rw [filter_union, filter_true_of_mem h₂', filter_eq_empty_iff.mpr h₁', empty_union]
  · intro A _
    set l := A.filter fun e ↦ ¬ (G.src e ∈ W ∧ G.dst e ∈ W) with hl
    set r := G.inner W A with hr
    have hA : A = l ∪ r := by
      rw [union_comm]
      exact (filter_union_filter_not_eq _ A).symm
    have hdis : Disjoint l r := (disjoint_filter_filter_not A A _).symm
    have hrW : ∀ e ∈ r, G.src e ∈ W ∧ G.dst e ∈ W := fun e he ↦ (mem_filter.mp he).2
    have hiff : U ⊆ G.clusters (C ∪ A) ↔ U ⊆ G.clusters (C ∪ l) := by
      rw [hA, ← union_assoc]
      exact subset_clusters_iff hrW
    have hmass : bondMass v A = bondMass v l * bondMass v r := by
      conv_lhs => rw [hA]
      exact prod_union hdis
    have hin : G.inner W (C ∪ A) = G.inner W C ∪ r := filter_union _ _ _
    rw [hmass]
    simp only [hiff]
    split_ifs with h
    · rw [← prod_inner (hiff.mpr h) c, ← hW, hin]
      ring
    · ring

/-- Two sums with fixed clusters `U` are compared by the four functions theorem. -/
private theorem fiber_mul_le (hv : ∀ e, 0 ≤ v e) {C C₁ R : Finset E} (hC : C ⊆ C₁)
    {U : Finset (Finset V)} {c₁ c₃ : Finset V → ℝ} (h₁ : ∀ K, 0 ≤ c₁ K) (h₃ : ∀ K, 0 ≤ c₃ K)
    (h0 : c₁ ∅ = c₃ ∅) (hpos : 0 < c₃ ∅) {Φ₂ Φ₄ : Finset E → ℝ} (h₂ : ∀ X, 0 ≤ Φ₂ X)
    (h₄ : ∀ X, 0 ≤ Φ₄ X)
    (hU : ∀ A, U ⊆ G.clusters (C₁ ∪ A) → ∀ e ∈ C₁ \ C,
      G.src e ∈ (U.biUnion id)ᶜ ∧ G.dst e ∈ (U.biUnion id)ᶜ)
    (h : ∀ (W : Finset V) (X X' Y : Finset E), X' ⊆ X → X' ⊆ Y →
      (∏ K ∈ G.clusters X, c₁ (K ∩ W)) * Φ₂ Y ≤
        (∏ K ∈ G.clusters X', c₃ (K ∩ W)) * Φ₄ (X ∪ Y)) :
    fiber v G C₁ R U c₁ * total v C R Φ₂ ≤ fiber v G C R U c₃ * total v C₁ R Φ₄ := by
  have hf₃ : 0 ≤ fiber v G C R U c₃ := total_nonneg hv fun X _ ↦ by
    split_ifs
    · exact prod_nonneg fun K _ ↦ h₃ K
    · exact le_rfl
  have ht₄ : 0 ≤ total v C₁ R Φ₄ := total_nonneg hv fun X _ ↦ h₄ X
  by_cases hex : ∃ A, U ⊆ G.clusters (C₁ ∪ A)
  swap
  · have : fiber v G C₁ R U c₁ = 0 :=
      sum_eq_zero fun A _ ↦ by
        beta_reduce
        rw [ite_eq_right fun h ↦ hex ⟨A, h⟩, mul_zero]
    rw [this, zero_mul]
    exact mul_nonneg hf₃ ht₄
  obtain ⟨A₀, hA₀⟩ := hex
  have hD := hU A₀ hA₀
  have e₁ := fiber_eq (v := v) (G := G) C₁ R U c₁
  have e₃ := fiber_eq (v := v) (G := G) C R U c₃
  set W := (U.biUnion id)ᶜ with hW
  set R' := R.filter fun e ↦ ¬ (G.src e ∈ W ∧ G.dst e ∈ W)
  have hL : total v C₁ R' (fun X ↦ if U ⊆ G.clusters X then 1 else 0) =
      total v C R' (fun X ↦ if U ⊆ G.clusters X then 1 else 0) := by
    refine sum_congr rfl fun A _ ↦ ?_
    have : C₁ ∪ A = (C ∪ A) ∪ (C₁ \ C) := by
      rw [union_right_comm, union_sdiff_of_subset hC]
    rw [this]
    simp only [subset_clusters_iff hD]
  have key : total v (G.inner W C₁) (G.inner W R) (fun X ↦ ∏ K ∈ G.clusters X, c₁ (K ∩ W)) *
        total v C R Φ₂ ≤
      total v (G.inner W C) (G.inner W R) (fun X ↦ ∏ K ∈ G.clusters X, c₃ (K ∩ W)) *
        total v C₁ R Φ₄ := by
    have hm := bondMass_nonneg hv
    refine (Finset.four_functions_theorem R
      (f₁ := fun r ↦ bondMass v r * ∏ K ∈ G.clusters (G.inner W C₁ ∪ r), c₁ (K ∩ W))
      (f₂ := fun b ↦ bondMass v b * Φ₂ (C ∪ b))
      (f₃ := fun r ↦ bondMass v r * ∏ K ∈ G.clusters (G.inner W C ∪ r), c₃ (K ∩ W))
      (f₄ := fun b ↦ bondMass v b * Φ₄ (C₁ ∪ b))
      (fun r ↦ mul_nonneg (hm r) (prod_nonneg fun K _ ↦ h₁ _))
      (fun b ↦ mul_nonneg (hm b) (h₂ _))
      (fun r ↦ mul_nonneg (hm r) (prod_nonneg fun K _ ↦ h₃ _))
      (fun b ↦ mul_nonneg (hm b) (h₄ _)) (fun r _ b _ ↦ ?_)
      (powerset_mono.mpr (inner_subset W)) subset_rfl).trans ?_
    · have hX : (G.inner W C₁ ∪ r) ∪ (C ∪ b) = C₁ ∪ (r ∪ b) := by
        ext e
        simp only [mem_union]
        constructor
        · rintro ((h | h) | (h | h))
          · exact .inl (inner_subset W h)
          · exact .inr (.inl h)
          · exact .inl (hC h)
          · exact .inr (.inr h)
        · rintro (h | (h | h))
          · by_cases heC : e ∈ C
            · exact .inr (.inl heC)
            · exact .inl (.inl (mem_filter.mpr ⟨h, hD e (mem_sdiff.mpr ⟨h, heC⟩)⟩))
          · exact .inl (.inr h)
          · exact .inr (.inr h)
      have hp := h W (G.inner W C₁ ∪ r) (G.inner W C ∪ (r ∩ b)) (C ∪ b)
        (union_subset_union (filter_subset_filter _ hC) inter_subset_left)
        (union_subset_union (inner_subset W) inter_subset_right)
      rw [hX] at hp
      have hmm : bondMass v r * bondMass v b = bondMass v (r ∩ b) * bondMass v (r ∪ b) := by
        rw [mul_comm (bondMass v (r ∩ b))]
        exact (prod_union_inter).symm
      calc _ = bondMass v r * bondMass v b *
            ((∏ K ∈ G.clusters (G.inner W C₁ ∪ r), c₁ (K ∩ W)) * Φ₂ (C ∪ b)) := by ring
        _ ≤ bondMass v r * bondMass v b *
            ((∏ K ∈ G.clusters (G.inner W C ∪ (r ∩ b)), c₃ (K ∩ W)) * Φ₄ (C₁ ∪ (r ∪ b))) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (hm r) (hm b))
        _ = _ := by rw [hmm]; ring
    · refine mul_le_mul (sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦
        mul_nonneg (hm r) (prod_nonneg fun K _ ↦ h₃ _)) (sum_le_sum_of_subset_of_nonneg ?_
        fun b _ _ ↦ mul_nonneg (hm b) (h₄ _)) (sum_nonneg fun b _ ↦ mul_nonneg (hm b) (h₄ _))
        (sum_nonneg fun r _ ↦ mul_nonneg (hm r) (prod_nonneg fun K _ ↦ h₃ _))
      · intro s hs
        obtain ⟨r, hr, b, -, rfl⟩ := mem_infs.mp hs
        exact mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hr))
      · intro s hs
        obtain ⟨r, hr, b, hb, rfl⟩ := mem_sups.mp hs
        exact mem_powerset.mpr (union_subset ((mem_powerset.mp hr).trans (inner_subset W))
          (mem_powerset.mp hb))
  have hL0 : 0 ≤ total v C R' (fun X ↦ if U ⊆ G.clusters X then 1 else 0) :=
    total_nonneg hv fun X _ ↦ by split_ifs <;> norm_num
  refine le_of_mul_le_mul_left ?_ (pow_pos hpos #(U.biUnion id))
  calc _ = c₁ ∅ ^ #(U.biUnion id) * fiber v G C₁ R U c₁ * total v C R Φ₂ := by rw [h0]; ring
    _ ≤ c₃ ∅ ^ #(U.biUnion id) * fiber v G C R U c₃ * total v C₁ R Φ₄ := by
      rw [e₁, e₃, hL, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left key hL0
    _ = _ := by ring

/-- The comparison, summed over the explored clusters. -/
theorem peel_mul_le (hv : ∀ e, 0 ≤ v e) {C C₁ R : Finset E} (hC : C ⊆ C₁)
    {a : Finset (Finset V) → ℝ} (ha : ∀ U, 0 ≤ a U)
    {c₁ c₃ : Finset V → ℝ} (h₁ : ∀ K, 0 ≤ c₁ K) (h₃ : ∀ K, 0 ≤ c₃ K)
    (h0 : c₁ ∅ = c₃ ∅) (hpos : 0 < c₃ ∅) {Φ₂ Φ₄ : Finset E → ℝ} (h₂ : ∀ X, 0 ≤ Φ₂ X)
    (h₄ : ∀ X, 0 ≤ Φ₄ X)
    (hU : ∀ U, a U ≠ 0 → ∀ A, U ⊆ G.clusters (C₁ ∪ A) → ∀ e ∈ C₁ \ C,
      G.src e ∈ (U.biUnion id)ᶜ ∧ G.dst e ∈ (U.biUnion id)ᶜ)
    (h : ∀ (W : Finset V) (X X' Y : Finset E), X' ⊆ X → X' ⊆ Y →
      (∏ K ∈ G.clusters X, c₁ (K ∩ W)) * Φ₂ Y ≤
        (∏ K ∈ G.clusters X', c₃ (K ∩ W)) * Φ₄ (X ∪ Y)) :
    total v C₁ R (fun X ↦ peel a c₁ (G.clusters X)) * total v C R Φ₂ ≤
      total v C R (fun X ↦ peel a c₃ (G.clusters X)) * total v C₁ R Φ₄ := by
  rw [total_peel, total_peel, sum_mul, sum_mul]
  refine sum_le_sum fun U _ ↦ ?_
  by_cases haU : a U = 0
  · simp [haU]
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (fiber_mul_le hv hC h₁ h₃ h0 hpos h₂ h₄ (hU U haU) h) (ha U)

/-- Supermodularity of the number of clusters, as an inequality between the factors `q`. -/
theorem pow_count_mul_le {q : ℝ} (hq : 1 ≤ q) {X X' Y : Finset E} (hX : X' ⊆ X) (hY : X' ⊆ Y) :
    q ^ #(G.clusters X) * q ^ #(G.clusters Y) ≤
      q ^ #(G.clusters X') * q ^ #(G.clusters (X ∪ Y)) := by
  rw [← pow_add, ← pow_add]
  refine pow_le_pow_right₀ hq ?_
  simp only [card_clusters]
  have h₁ := G.count_supermodular X Y
  have h₂ := G.count_anti X' (B := X ∩ Y) (subset_inter hX hY)
  omega

/-- The comparison for factors that contain the weight `q` of a cluster. -/
theorem peel_mul_le_of_weight (hv : ∀ e, 0 ≤ v e) {q : ℝ} (hq : 1 ≤ q) {C C₁ R : Finset E}
    (hC : C ⊆ C₁) {a : Finset (Finset V) → ℝ} (ha : ∀ U, 0 ≤ a U) {g₁ g₃ u₂ u₄ : Finset V → ℝ}
    (h₁ : ∀ K, 0 ≤ g₁ K) (h₃ : ∀ K, 0 ≤ g₃ K) (h0 : g₁ ∅ = 1) (h0' : g₃ ∅ = 1)
    (h₂ : ∀ K, 0 ≤ u₂ K) (h₄ : ∀ K, 0 ≤ u₄ K)
    (hU : ∀ U, a U ≠ 0 → ∀ A, U ⊆ G.clusters (C₁ ∪ A) → ∀ e ∈ C₁ \ C,
      G.src e ∈ (U.biUnion id)ᶜ ∧ G.dst e ∈ (U.biUnion id)ᶜ)
    (h : ∀ (W : Finset V) (X X' Y : Finset E), X' ⊆ X → X' ⊆ Y →
      (∏ K ∈ G.clusters X, g₁ (K ∩ W)) * ∏ K ∈ G.clusters Y, u₂ K ≤
        (∏ K ∈ G.clusters X', g₃ (K ∩ W)) * ∏ K ∈ G.clusters (X ∪ Y), u₄ K) :
    total v C₁ R (fun X ↦ peel a (fun K ↦ q * g₁ K) (G.clusters X)) *
        total v C R (fun X ↦ ∏ K ∈ G.clusters X, (q * u₂ K)) ≤
      total v C R (fun X ↦ peel a (fun K ↦ q * g₃ K) (G.clusters X)) *
        total v C₁ R (fun X ↦ ∏ K ∈ G.clusters X, (q * u₄ K)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine peel_mul_le hv hC ha (fun K ↦ mul_nonneg hq0.le (h₁ K))
    (fun K ↦ mul_nonneg hq0.le (h₃ K)) (by rw [h0, h0']) (by rw [h0', mul_one]; exact hq0)
    (fun X ↦ prod_nonneg fun K _ ↦ mul_nonneg hq0.le (h₂ K))
    (fun X ↦ prod_nonneg fun K _ ↦ mul_nonneg hq0.le (h₄ K)) hU fun W X X' Y hX hY ↦ ?_
  simp only [prod_mul_distrib, prod_const]
  calc _ = q ^ #(G.clusters X) * q ^ #(G.clusters Y) *
        ((∏ K ∈ G.clusters X, g₁ (K ∩ W)) * ∏ K ∈ G.clusters Y, u₂ K) := by ring
    _ ≤ q ^ #(G.clusters X') * q ^ #(G.clusters (X ∪ Y)) *
        ((∏ K ∈ G.clusters X', g₃ (K ∩ W)) * ∏ K ∈ G.clusters (X ∪ Y), u₄ K) :=
      mul_le_mul (pow_count_mul_le hq hX hY) (h W X X' Y hX hY)
        (mul_nonneg (prod_nonneg fun K _ ↦ h₁ _) (prod_nonneg fun K _ ↦ h₂ K)) (by positivity)
    _ = _ := by ring

end StatMech.Network
