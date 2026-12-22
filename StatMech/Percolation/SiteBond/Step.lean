module

public import StatMech.Percolation.SiteBond.Alternatives
public import StatMech.Percolation.SiteBond.Closing

/-!
# One renormalization step

If every block of half-length `K` fails to be good at density `τ` with probability at most `u`, then
every block of half-length `C * K` fails at density `τ - s₀ / C` with probability at most
`4 * C ^ 2 * u ^ 2 + 2 * δ * u`, where `δ` is small when `s₀` is large, uniformly in `C`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical Finset
open OAI.ProductCylinder (law DeterminedBy)
namespace StatMech.SiteBond

variable {η η' : Sym2 ℤ → Bool} {x : ℤ} {t : ℝ} {C K i s₀ : ℕ}

theorem good_congr {B : Finset ℤ} (h : ∀ e ∈ B.sym2, η' e = η e) (t : ℝ) :
    Good η' B t ↔ Good η B t := by rw [Good, Good, big_congr h]

private theorem disjoint_sym2 {A B : Finset ℤ} (h : Disjoint A B) : Disjoint A.sym2 B.sym2 := by
  rw [disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ y w => exact disjoint_left.mp h (mk_mem_sym2_iff.mp h1).1 (mk_mem_sym2_iff.mp h2).1

/-- The bits inside the sub-blocks of `block x (C * K)`. -/
def inner (x : ℤ) (K C : ℕ) : Finset (Sym2 ℤ) :=
  (range (2 * C - 1)).biUnion fun j ↦ (sub x K j).sym2

theorem inner_congr (h : ∀ e ∈ inner x K C, η' e = η e) {j : ℕ} (hj : j + 2 ≤ 2 * C) :
    ∀ e ∈ (sub x K j).sym2, η' e = η e :=
  fun e he ↦ h e (mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), he⟩)

/-- The pairs between the large components on the two sides of the gap at `i`. -/
def crossing (η : Sym2 ℤ → Bool) (x : ℤ) (K : ℕ) (t : ℝ) (C i : ℕ) : Finset (Sym2 ℤ) :=
  (leftBigs η x K t i ×ˢ rightBigs η x K t C i).image fun z ↦ s(z.1, z.2)

theorem crossing_congr (hi : i + 2 ≤ 2 * C) (h : ∀ e ∈ inner x K C, η' e = η e) :
    crossing η' x K t C i = crossing η x K t C i := by
  have h1 : leftBigs η' x K t i = leftBigs η x K t i :=
    biUnion_congr rfl fun b hb ↦ big_congr
      (inner_congr h (by have := mem_range.mp hb; dsimp only; omega)) t
  have h2 : rightBigs η' x K t C i = rightBigs η x K t C i :=
    biUnion_congr rfl fun c hc ↦ big_congr
      (inner_congr h (by have := mem_range.mp hc; dsimp only; omega)) t
  rw [crossing, crossing, h1, h2]

/-- No sub-block contains a pair that crosses the gap. -/
theorem disjoint_crossing (η : Sym2 ℤ → Bool) : Disjoint (inner x K C) (crossing η x K t C i) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨j, -, he⟩ := mem_biUnion.mp he
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp he'
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  obtain ⟨hu', hv'⟩ := mk_mem_sym2_iff.mp he
  have h1 := lt_of_mem_leftBigs hu
  have h2 := le_of_mem_rightBigs hv
  have h3 := (mem_block.mp hu').1
  have h4 := (mem_block.mp hv').2
  have hK : (0 : ℤ) ≤ K := by positivity
  have h5 : (j : ℤ) < i + 1 := lt_of_mul_lt_mul_right (by linarith) hK
  have h6 : (i : ℤ) < j := by
    have : ((i : ℤ) + 2) < j + 2 := lt_of_mul_lt_mul_right (by linarith) hK
    omega
  omega

/-- The probability that all pairs between two separated sets are closed. -/
theorem prod_closed_le (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) {a : ℝ}
    (hr : ∀ x y : ℤ, 2 ≤ |x - y| → 1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ r s(x, y))
    {L R : Finset ℤ} (hLR : ∀ u ∈ L, ∀ v ∈ R, u + 2 ≤ v) :
    ∏ e ∈ (L ×ˢ R).image (fun z ↦ s(z.1, z.2)), (1 - (r e : ℝ)) ≤
      Real.exp (-(a * ∑ u ∈ L, ∑ v ∈ R, 1 / (|(u : ℝ) - v| + 1) ^ 2)) := by
  rw [prod_image]
  · calc ∏ z ∈ L ×ˢ R, (1 - (r s(z.1, z.2) : ℝ))
        ≤ ∏ z ∈ L ×ˢ R, Real.exp (-(a * (1 / (|(z.1 : ℝ) - z.2| + 1) ^ 2))) := by
          refine prod_le_prod₀ (fun z _ ↦ sub_nonneg.mpr (r _).2.2) fun z hz ↦ ?_
          obtain ⟨hu, hv⟩ := mem_product.mp hz
          have h1 := hLR _ hu _ hv
          have h2 := hr z.1 z.2 (by rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega)
          have h3 : -(a * (1 / (|(z.1 : ℝ) - z.2| + 1) ^ 2)) =
              -a / (((|z.1 - z.2| : ℤ) : ℝ) + 1) ^ 2 := by push_cast; ring
          rw [h3]
          linarith
      _ = _ := by rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum, sum_product]
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' he
    obtain ⟨hu, hv⟩ := mem_product.mp h
    obtain ⟨hu', hv'⟩ := mem_product.mp h'
    have h1 := hLR _ hu _ hv
    have h2 := hLR _ hu' _ hv'
    simp only at h1 h2 hu hv hu' hv'
    rcases Sym2.eq_iff.mp he with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · simp only at h3 h4
      omega

/-- The sub-block `i` is bad, and every other one except possibly `i + 1` is good. -/
def gapEvent (x : ℤ) (K : ℕ) (t : ℝ) (C i : ℕ) : Set (Sym2 ℤ → Bool) :=
  {η | ¬ Good η (sub x K i) t ∧ ∀ j, j + 2 ≤ 2 * C → j ≠ i → j ≠ i + 1 → Good η (sub x K j) t}

/-- The failure probability with a gap at `i` and no open pair across it. -/
theorem gap_probability_le (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) {a α τ u : ℝ} (ha : 0 ≤ a)
    (hr : ∀ x y : ℤ, 2 ≤ |x - y| → 1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ r s(x, y))
    (hα : 0 < α) (hτ : 0 ≤ τ) (hατ : α ≤ a * τ ^ 2) (hK : 1 ≤ K) (hi : i + 2 ≤ 2 * C)
    (hu : (law r).real {η | ¬ Good η (sub x K i) (2 * τ * K)} ≤ u) :
    (law r).real (gapEvent x K (2 * τ * K) C i ∩
      {η | ∀ e ∈ crossing η x K (2 * τ * K) C i, η e = false}) ≤
      u * (endWeight α i + endWeight α (2 * C - 2 - i)) := by
  have hdet : DeterminedBy (F := Prop) (inner x K C) fun η ↦ η ∈ gapEvent x K (2 * τ * K) C i := by
    intro η η' h
    refine propext (and_congr (not_congr (good_congr (inner_congr h hi) _)) ?_)
    exact forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      good_congr (inner_congr h hj) _
  have hw : 0 ≤ endWeight α i + endWeight α (2 * C - 2 - i) :=
    add_nonneg (endWeight_nonneg _ _) (endWeight_nonneg _ _)
  refine (closed_probability_le r (inner x K C) hdet (F := fun η ↦ crossing η x K (2 * τ * K) C i)
    (fun η η' h ↦ crossing_congr hi h) (fun η _ ↦ disjoint_crossing η)
    (δ := endWeight α i + endWeight α (2 * C - 2 - i)) fun η hη ↦ ?_).trans
    (mul_le_mul_of_nonneg_right
      ((measureReal_mono fun η (hη : η ∈ gapEvent x K _ C i) ↦ hη.1).trans hu) hw)
  have hsep : ∀ u ∈ leftBigs η x K (2 * τ * K) i, ∀ v ∈ rightBigs η x K (2 * τ * K) C i,
      u + 2 ≤ v := by
    intro u hu v hv
    have h1 := lt_of_mem_leftBigs hu
    have h2 := le_of_mem_rightBigs hv
    have h3 : (1 : ℤ) ≤ K := by exact_mod_cast hK
    linarith
  refine (prod_closed_le r hr hsep).trans ?_
  have hsum {n : ℕ} (hn : n ≤ (i + 1) / 2) (hn' : n ≤ (2 * C - 2 - i) / 2) :
      Real.exp (-(a * ∑ u ∈ leftBigs η x K (2 * τ * K) i, ∑ v ∈ rightBigs η x K (2 * τ * K) C i,
        1 / (|(u : ℝ) - v| + 1) ^ 2)) ≤ Real.exp (-(α * doubleSum n)) := by
    have h1 := le_sum_weights (x := x) hK hτ hn hn' (fun j hj ↦ hη.2 j (by omega) (by omega)
      (by omega)) (fun j h1 h2 ↦ hη.2 j h2 (by omega) (by omega))
    have h2 : 0 ≤ doubleSum n := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc α * doubleSum n ≤ a * τ ^ 2 * doubleSum n := mul_le_mul_of_nonneg_right hατ h2
      _ = a * (τ ^ 2 * doubleSum n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 ha
  rcases le_total ((i + 1) / 2) ((2 * C - 2 - i) / 2) with h | h
  · refine ((hsum le_rfl h).trans (exp_doubleSum_le hα (k := i) (by omega))).trans ?_
    linarith [endWeight_nonneg α (2 * C - 2 - i)]
  · refine ((hsum h le_rfl).trans (exp_doubleSum_le hα (k := 2 * C - 2 - i) (by omega))).trans ?_
    linarith [endWeight_nonneg α i]

/-- **One renormalization step.** The bound holds for all blocks at once, so no translation
invariance is needed. -/
theorem one_step (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) {a α τ u δ : ℝ} (ha : 0 ≤ a)
    (hr : ∀ x y : ℤ, 2 ≤ |x - y| → 1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ r s(x, y))
    (hα : 0 < α) (hτ : 3 / 4 < τ) (hτ1 : τ ≤ 1) (hατ : α ≤ a * τ ^ 2) (hK : 1 ≤ K)
    (hs : 1 ≤ s₀) (hC : s₀ < C)
    (hδ : ∀ s : Finset ℕ, (∀ k ∈ s, s₀ ≤ k) → ∑ k ∈ s, endWeight α k ≤ δ)
    (hu : ∀ x, (law r).real {η | ¬ Good η (block x K) (2 * τ * K)} ≤ u) (x : ℤ) :
    (law r).real {η | ¬ Good η (block x (C * K)) (2 * (τ - s₀ / C) * (C * K : ℕ))} ≤
      4 * C ^ 2 * u ^ 2 + 2 * δ * u := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hC' : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hu0 : 0 ≤ u := measureReal_nonneg.trans (hu 0)
  set t : ℝ := 2 * τ * K with ht
  let P := ((range (2 * C)) ×ˢ (range (2 * C))).filter fun z ↦ z.1 + 2 ≤ z.2 ∧ z.2 + 2 ≤ 2 * C
  let I := (range (2 * C)).filter fun i ↦
    i + 2 ≤ 2 * C ∧ s₀ ≤ (i + 1) / 2 ∧ s₀ ≤ (2 * C - 2 - i) / 2
  have hsub : {η | ¬ Good η (block x (C * K)) (2 * (τ - s₀ / C) * (C * K : ℕ))} ⊆
      (⋃ z ∈ P, {η | ¬ Good η (sub x K z.1) t} ∩ {η | ¬ Good η (sub x K z.2) t}) ∪
      ⋃ i ∈ I, gapEvent x K t C i ∩ {η | ∀ e ∈ crossing η x K t C i, η e = false} := by
    intro η hη
    have hlevel : 2 * (τ - s₀ / C) * (C * K : ℕ) ≤ ((C : ℝ) - s₀) * t := by
      have h1 : 2 * (τ - s₀ / C) * (C * K : ℕ) = 2 * τ * C * K - 2 * s₀ * K := by
        push_cast; field_simp
      have h2 : (0 : ℝ) ≤ s₀ * K * (1 - τ) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hτ1)
      rw [h1, ht]
      nlinarith
    rcases alternatives hK (by rw [ht]; nlinarith) hs hC hlevel hη with
      ⟨j, k, hjk, hk, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4, h5⟩
    · refine Or.inl (Set.mem_biUnion (x := (j, k)) ?_ ⟨h1, h2⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by simp only; omega),
        mem_range.mpr (by simp only; omega)⟩, hjk, hk⟩
    · refine Or.inr (Set.mem_biUnion (x := i)
        (mem_filter.mpr ⟨mem_range.mpr (by omega), hi, h1, h2⟩) ⟨⟨h3, h4⟩, fun e he ↦ ?_⟩)
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp he
      exact h5 u (mem_product.mp huv).1 v (mem_product.mp huv).2
  have hpairs : ∑ z ∈ P, (law r).real
      ({η | ¬ Good η (sub x K z.1) t} ∩ {η | ¬ Good η (sub x K z.2) t}) ≤ 4 * C ^ 2 * u ^ 2 := by
    calc _ ≤ ∑ _z ∈ P, u ^ 2 := by
          refine sum_le_sum fun z hz ↦ ?_
          have hz' := (mem_filter.mp hz).2.1
          rw [inter_probability r (disjoint_sym2 (disjoint_sub hz'))
            (fun η η' h ↦ propext (not_congr (good_congr h t)))
            (fun η η' h ↦ propext (not_congr (good_congr h t))), sq]
          exact mul_le_mul (hu _) (hu _) measureReal_nonneg hu0
      _ = P.card * u ^ 2 := by simp
      _ ≤ ((2 * C * (2 * C) : ℕ) : ℝ) * u ^ 2 := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (sq_nonneg u)
          exact (card_filter_le _ _).trans_eq (by simp)
      _ = _ := by push_cast; ring
  have hgaps : ∑ i ∈ I, (law r).real (gapEvent x K t C i ∩
      {η | ∀ e ∈ crossing η x K t C i, η e = false}) ≤ 2 * δ * u := by
    calc _ ≤ ∑ i ∈ I, u * (endWeight α i + endWeight α (2 * C - 2 - i)) :=
          sum_le_sum fun i hi ↦ gap_probability_le r ha hr hα (by linarith) hατ hK
            (mem_filter.mp hi).2.1 (hu _)
      _ = u * (∑ i ∈ I, endWeight α i + ∑ i ∈ I.image (fun i ↦ 2 * C - 2 - i),
            endWeight α i) := by
          rw [← mul_sum, sum_add_distrib, sum_image]
          intro i hi j hj h
          have := (mem_filter.mp hi).2.1
          have := (mem_filter.mp hj).2.1
          simp only at h
          omega
      _ ≤ u * (δ + δ) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add (hδ _ fun k hk ↦ ?_) (hδ _ fun k hk ↦ ?_)) hu0
          · have := (mem_filter.mp hk).2.2.1
            omega
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
            have := (mem_filter.mp hi).2.2.2
            omega
      _ = _ := by ring
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (measureReal_biUnion_finset_le _ _).trans hpairs
  · exact (measureReal_biUnion_finset_le _ _).trans hgaps

end StatMech.SiteBond
