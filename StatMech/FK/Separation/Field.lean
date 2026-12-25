module

public import StatMech.FK.Separation.Step

/-!
# The partition function in an external field

At `B = 0` the rooted inequality bounds the penalized sum over the event `D` by the probability
that the root is not joined to the ghost. This gives the unrooted inequality at `B = 0` and an
estimate for every single vertex. The last theorem compares the clusters that are not joined to
the ghost with all clusters.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Separation
open Network

variable {V E : Type*} [Fintype V] {v : E → ℝ} {G : Network V E}

/-- The product over clusters with the field `T`, after the sum over colors. -/
def fieldProd (q : ℝ) (T : V → ℝ) (C : Finset (Finset V)) : ℝ :=
  ∏ K ∈ C, (q - 1 + Real.exp (∑ x ∈ K, T x))

/-- The same if the cluster of `x` is joined to the ghost. -/
def fieldMark (q : ℝ) (T : V → ℝ) (x : V) (C : Finset (Finset V)) : ℝ :=
  ∏ K ∈ C, if x ∈ K then Real.exp (∑ x ∈ K, T x) - 1 else q - 1 + Real.exp (∑ x ∈ K, T x)

/-- The weight of a partition on the event `D`. -/
def Data.sepWeight (d : Data V) (C : Finset (Finset V)) : ℝ := if d.sep C then d.q ^ #C else 0

omit [Fintype V] in
/-- A product in which the factor of the cell of `x` is different. -/
theorem prod_mark {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) (x : V)
    (f g : Finset V → ℝ) :
    ∏ K ∈ C, (if x ∈ K then f K else g K) = f (c x) * ∏ K ∈ C.erase (c x), g K := by
  rw [← mul_prod_erase _ _ (hc.mem x), ite_eq_left (hc.self x)]
  congr 1
  refine prod_congr rfl fun K hK ↦ ite_eq_right fun hx ↦ ?_
  exact (mem_erase.mp hK).1 (hc.uniq K (mem_erase.mp hK).2 x hx).symm

omit [Fintype V] in
theorem prod_eq_mark {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) (x : V)
    (g : Finset V → ℝ) : ∏ K ∈ C, g K = g (c x) * ∏ K ∈ C.erase (c x), g K :=
  (mul_prod_erase _ _ (hc.mem x)).symm

section Positivity
variable {q : ℝ} (hq : 1 ≤ q) {T : V → ℝ} (hT : ∀ x, 0 ≤ T x)
include hq

omit [Fintype V] in
theorem fieldProd_pos (T : V → ℝ) (C : Finset (Finset V)) : 0 < fieldProd q T C :=
  prod_pos fun K _ ↦ by linarith [Real.exp_pos (∑ x ∈ K, T x)]

include hT

omit [Fintype V] in
theorem fieldMark_nonneg (x : V) (C : Finset (Finset V)) : 0 ≤ fieldMark q T x C :=
  prod_nonneg fun K _ ↦ by
    have := Real.one_le_exp (sum_nonneg fun x (_ : x ∈ K) ↦ hT x)
    split_ifs <;> linarith

omit [Fintype V] in
theorem fieldMark_le (x : V) (C : Finset (Finset V)) :
    fieldMark q T x C ≤ fieldProd q T C := by
  refine prod_le_prod₀ (fun K _ ↦ ?_) fun K _ ↦ ?_ <;>
  · have := Real.one_le_exp (sum_nonneg fun x (_ : x ∈ K) ↦ hT x)
    split_ifs <;> linarith

end Positivity

variable {d : Data V}

/-- The data with another set, another field, no field `B`, and a root. -/
def Data.atRoot (d : Data V) (S : Set V) (T : V → ℝ) (s : V) : Data V :=
  { d with S := S, H := T, B := fun _ ↦ 0, root := some s }

/-- The same without a root. -/
def Data.withField (d : Data V) (S : Set V) (T : V → ℝ) : Data V := { d with S := S, H := T }

omit [Fintype V] in
theorem Data.Valid.withField (h : d.Valid) (S : Set V) {T : V → ℝ}
    (hT : ∀ x, 0 ≤ T x) : (d.withField S T).Valid where
  one_le := h.one_le
  t_pos := h.t_pos
  t_le := h.t_le
  t_le' := h.t_le'
  n_pos := h.n_pos
  ν_nonneg := h.ν_nonneg
  H_nonneg := hT
  B_nonneg := h.B_nonneg

section AtRoot
variable {S : Set V} {T : V → ℝ} {s : V}

omit [Fintype V] in
theorem bSum_atRoot (K : Finset V) : (d.atRoot S T s).bSum K = 0 := sum_const_zero

omit [Fintype V] in
theorem rooted_atRoot (K : Finset V) : (d.atRoot S T s).rooted K ↔ s ∈ K := rooted_iff rfl K

omit [Fintype V] in
theorem plus_atRoot {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) :
    (d.atRoot S T s).plus C = fieldProd d.q T C + (d.q - 1) * fieldMark d.q T s C := by
  have e : (d.atRoot S T s).plus C = ∏ K ∈ C, if s ∈ K then d.q * Real.exp (∑ x ∈ K, T x)
      else d.q - 1 + Real.exp (∑ x ∈ K, T x) := by
    refine prod_congr rfl fun K _ ↦ ?_
    simp only [Data.plusFactor, bSum_atRoot, rooted_atRoot, add_zero]
    rfl
  rw [e, fieldProd, fieldMark, prod_mark hc, prod_mark hc, prod_eq_mark hc s]
  ring

omit [Fintype V] in
theorem prod_missMark {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) :
    (∏ K ∈ C, if s ∈ K then d.q else d.q - 1 + Real.exp (∑ x ∈ K, T x)) =
      fieldProd d.q T C - fieldMark d.q T s C := by
  rw [fieldProd, fieldMark, prod_mark hc s (fun _ ↦ d.q), prod_mark hc, prod_eq_mark hc s]
  ring

omit [Fintype V] in
theorem minus_atRoot {C : Finset (Finset V)} {c : V → Finset V} (hc : IsCells C c) :
    (d.atRoot S T s).minus C = fieldProd d.q T C - fieldMark d.q T s C := by
  rw [← prod_missMark hc]
  refine prod_congr rfl fun K _ ↦ ?_
  simp only [Data.minusFactor, bSum_atRoot, rooted_atRoot, neg_zero, Real.exp_zero, mul_one]
  split_ifs
  · rfl
  · change Real.exp (∑ x ∈ K, T x) + (d.q - 2) + 1 = _
    ring

omit [Fintype V] in
theorem freeFactor_atRoot (r : ℝ) (K : Finset V) : (d.atRoot S T s).freeFactor r K = d.q := by
  simp only [Data.freeFactor, bSum_atRoot, mul_zero, Real.exp_zero]
  split_ifs
  · exact mul_one _
  · exact sub_add_cancel _ _

omit [Fintype V] in
theorem sepWeight_nonneg (hq : 0 ≤ d.q) (C : Finset (Finset V)) : 0 ≤ d.sepWeight C := by
  unfold Data.sepWeight
  split_ifs <;> positivity

omit [Fintype V] in
theorem plusT_atRoot_le (hq : 0 ≤ d.q) (C : Finset (Finset V)) :
    (d.atRoot S T s).plusT C ≤ d.sepWeight C := by
  refine Real.iSup_le (fun K ↦ ?_) (sepWeight_nonneg hq C)
  obtain ⟨K, hK, hw⟩ := K
  have hs : d.sep C := ⟨K, hK, hw⟩
  rw [Data.sepWeight, ite_eq_left hs]
  unfold Data.plusValue
  split_ifs
  · positivity
  · simp only [freeFactor_atRoot, prod_const]
    change d.q * _ ≤ _
    rw [← pow_succ', card_erase_add_one hK]

omit [Fintype V] in
theorem minusT_atRoot_le (hq : 0 ≤ d.q) (C : Finset (Finset V)) :
    (d.atRoot S T s).minusT C ≤ d.sepWeight C := by
  unfold Data.minusT Data.sepWeight
  change (if d.sep C then _ else _) ≤ _
  split_ifs
  · rw [← prod_const]
    refine prod_le_prod₀ (fun K _ ↦ ?_) fun K _ ↦ ?_ <;>
    · unfold Data.smallFactor
      rw [freeFactor_atRoot]
      split_ifs <;> first | exact le_rfl | exact hq
  · exact le_rfl

end AtRoot

section Consequences
variable (h : d.Valid) (hv : ∀ e, 0 ≤ v e) {C R : Finset E} {T : V → ℝ} (hT : ∀ x, 0 ≤ T x)
include h hv

theorem fieldSum_pos (T : V → ℝ) : 0 < cellSum v G C R (fieldProd d.q T) :=
  total_pos hv fun _ _ ↦ fieldProd_pos h.one_le T _

theorem sepSum_nonneg : 0 ≤ cellSum v G C R d.sepWeight :=
  total_nonneg hv fun _ _ ↦ sepWeight_nonneg h.q_pos.le _

include hT

/-- The rooted inequality at `B = 0` in terms of the probability that the root is joined to the
ghost. -/
theorem rooted_zero {S : Set V} {s : V} (hr : (d.atRoot S T s).Holds v G C R) :
    cellSum v G C R (d.withField S T).pen *
        (cellSum v G C R (fieldProd d.q T) +
          (d.q - 1) * cellSum v G C R (fieldMark d.q T s)) ^ d.a ≤
      cellSum v G C R d.sepWeight *
        (cellSum v G C R (fieldProd d.q T) - cellSum v G C R (fieldMark d.q T s)) ^ d.b *
        cellSum v G C R (d.withField S T).miss ^ (d.t ^ 2) := by
  have hq := h.q_pos.le
  have hc := fun X ↦ G.isCells X
  have e₁ : cellSum v G C R (d.atRoot S T s).plus = cellSum v G C R (fieldProd d.q T) +
      (d.q - 1) * cellSum v G C R (fieldMark d.q T s) := by
    rw [cellSum, cellSum, cellSum, ← total_const_mul, ← total_add]
    exact total_congr fun X _ ↦ plus_atRoot (hc X)
  have e₂ : cellSum v G C R (d.atRoot S T s).minus = cellSum v G C R (fieldProd d.q T) -
      cellSum v G C R (fieldMark d.q T s) := by
    rw [eq_sub_iff_add_eq, cellSum, cellSum, cellSum, ← total_add]
    exact total_congr fun X _ ↦ by rw [minus_atRoot (hc X), sub_add_cancel]
  have hrv : (d.atRoot S T s).Valid :=
    { one_le := h.one_le, t_pos := h.t_pos, t_le := h.t_le, t_le' := h.t_le', n_pos := h.n_pos
      ν_nonneg := h.ν_nonneg, H_nonneg := hT, B_nonneg := fun _ ↦ le_rfl }
  have b₁ : cellSum v G C R (d.atRoot S T s).plusT ≤ cellSum v G C R d.sepWeight :=
    total_mono hv fun X _ ↦ plusT_atRoot_le hq _
  have b₂ : cellSum v G C R (d.atRoot S T s).minusT ≤ cellSum v G C R d.sepWeight :=
    total_mono hv fun X _ ↦ minusT_atRoot_le hq _
  have p₁ : 0 ≤ cellSum v G C R (d.atRoot S T s).plusT :=
    total_nonneg hv fun X _ ↦ hrv.plusT_nonneg _
  have p₂ : 0 ≤ cellSum v G C R (d.atRoot S T s).minusT :=
    total_nonneg hv fun X _ ↦ hrv.minusT_nonneg _
  have p₃ : 0 ≤ cellSum v G C R (d.atRoot S T s).minus :=
    total_nonneg hv fun X _ ↦ (hrv.minus_pos _).le
  have p₄ : 0 ≤ cellSum v G C R (d.withField S T).miss :=
    total_nonneg hv fun X _ ↦ (h.withField S hT).miss_nonneg _
  have hD := sepSum_nonneg (G := G) (C := C) (R := R) h hv
  have hr' : cellSum v G C R (d.withField S T).pen *
        cellSum v G C R (d.atRoot S T s).plus ^ d.a ≤
      cellSum v G C R (d.atRoot S T s).plusT ^ (3 / 5 : ℝ) *
        cellSum v G C R (d.atRoot S T s).minusT ^ (2 / 5 : ℝ) *
        cellSum v G C R (d.atRoot S T s).minus ^ d.b *
        cellSum v G C R (d.withField S T).miss ^ (d.t ^ 2) := hr
  rw [← e₁, ← e₂]
  refine hr'.trans ?_
  have hpow : cellSum v G C R d.sepWeight =
      cellSum v G C R d.sepWeight ^ (3 / 5 : ℝ) * cellSum v G C R d.sepWeight ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hD (by norm_num) (by norm_num)]
    norm_num
  rw [hpow]
  gcongr

/-- The unrooted inequality at `B = 0`. -/
theorem pen_mul_le {S : Set V} (hr : ∀ s ∈ S, (d.atRoot S T s).Holds v G C R) :
    cellSum v G C R (d.withField S T).pen * cellSum v G C R (fieldProd d.q T) ^ (d.t ^ 2) ≤
      cellSum v G C R d.sepWeight * cellSum v G C R (d.withField S T).miss ^ (d.t ^ 2) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · have hh : ∀ K, ¬ (d.withField ∅ T).hits K := fun K ⟨x, _, hx⟩ ↦ hx
    have e₁ : (d.withField ∅ T).pen = d.sepWeight := by
      funext C
      unfold Data.pen Data.sepWeight
      have : (d.withField ∅ T).clear C := fun K _ _ ↦ hh K
      simp only [this, and_true, Data.penFactor, hh, ite_false, Real.exp_zero, mul_one,
        prod_const]
      rfl
    have e₂ : (d.withField ∅ T).miss = fieldProd d.q T := by
      funext C
      have : (d.withField ∅ T).clear C := fun K _ _ ↦ hh K
      simp only [Data.miss, this, ite_true, Data.missFactor, hh, ite_false]
      rfl
    rw [e₁, e₂]
  have key := rooted_zero (S := S) h hv hT (hr s hs)
  have hZ := fieldSum_pos (G := G) (C := C) (R := R) h hv T
  have hM : 0 ≤ cellSum v G C R (fieldMark d.q T s) :=
    total_nonneg hv fun X _ ↦ fieldMark_nonneg h.one_le hT s _
  have hMZ : cellSum v G C R (fieldMark d.q T s) ≤ cellSum v G C R (fieldProd d.q T) :=
    total_mono hv fun X _ ↦ fieldMark_le h.one_le hT s _
  have hD := sepSum_nonneg (G := G) (C := C) (R := R) h hv
  have p₁ : 0 ≤ cellSum v G C R (d.withField S T).pen :=
    total_nonneg hv fun X _ ↦ (h.withField S hT).pen_nonneg _
  have p₂ : 0 ≤ cellSum v G C R (d.withField S T).miss :=
    total_nonneg hv fun X _ ↦ (h.withField S hT).miss_nonneg _
  set Z := cellSum v G C R (fieldProd d.q T)
  set M := cellSum v G C R (fieldMark d.q T s)
  have hq₁ : 0 ≤ (d.q - 1) * M := mul_nonneg (by linarith [h.one_le]) hM
  have ha := h.a_pos
  have hb := h.b_pos
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hZ d.b)
  calc _ = cellSum v G C R (d.withField S T).pen * Z ^ d.a := by
        rw [d.a_eq, add_comm d.b, Real.rpow_add hZ]
        ring
    _ ≤ cellSum v G C R (d.withField S T).pen * (Z + (d.q - 1) * M) ^ d.a := by
        gcongr
        linarith
    _ ≤ _ := key
    _ ≤ cellSum v G C R d.sepWeight * Z ^ d.b *
        cellSum v G C R (d.withField S T).miss ^ (d.t ^ 2) := by
        have := Real.rpow_le_rpow (by linarith) (by linarith : Z - M ≤ Z) hb.le
        gcongr
    _ = _ := by ring

/-- The estimate for one vertex: on `D`, a cluster that is small and has a small field is
unlikely if the vertex is often joined to the ghost. -/
theorem vertex_estimate {i : V} (hr : (d.atRoot {i} T i).Holds v G C R) :
    cellSum v G C R (d.withField {i} T).pen ≤ cellSum v G C R d.sepWeight *
      (1 - d.q * d.a * (cellSum v G C R (fieldMark d.q T i) /
        cellSum v G C R (fieldProd d.q T))) := by
  have key := rooted_zero (S := {i}) h hv hT hr
  have hZ := fieldSum_pos (G := G) (C := C) (R := R) h hv T
  have hM : 0 ≤ cellSum v G C R (fieldMark d.q T i) :=
    total_nonneg hv fun X _ ↦ fieldMark_nonneg h.one_le hT i _
  have hMZ : cellSum v G C R (fieldMark d.q T i) ≤ cellSum v G C R (fieldProd d.q T) :=
    total_mono hv fun X _ ↦ fieldMark_le h.one_le hT i _
  have hD := sepSum_nonneg (G := G) (C := C) (R := R) h hv
  have p₂ : 0 ≤ cellSum v G C R (d.withField {i} T).miss :=
    total_nonneg hv fun X _ ↦ (h.withField {i} hT).miss_nonneg _
  have hmiss : cellSum v G C R (d.withField {i} T).miss ≤
      cellSum v G C R (fieldProd d.q T) - cellSum v G C R (fieldMark d.q T i) := by
    rw [le_sub_iff_add_le, cellSum, cellSum, ← total_add]
    refine total_mono hv fun X _ ↦ ?_
    rw [← le_sub_iff_add_le, ← prod_missMark (G.isCells X)]
    unfold Data.miss
    have hh : ∀ K, (d.withField {i} T).hits K ↔ i ∈ K := by
      intro K
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · exact fun hi ↦ ⟨i, hi, rfl⟩
    split_ifs
    · refine (prod_congr rfl fun K _ ↦ ?_).le
      simp only [Data.missFactor, hh]
      rfl
    · refine prod_nonneg fun K _ ↦ ?_
      have := Real.exp_pos (∑ x ∈ K, T x)
      split_ifs <;> linarith [h.one_le]
  set Z := cellSum v G C R (fieldProd d.q T)
  set M := cellSum v G C R (fieldMark d.q T i)
  have hq₁ : 0 ≤ (d.q - 1) * M := mul_nonneg (by linarith [h.one_le]) hM
  have hN : 0 < Z + (d.q - 1) * M := by linarith
  have hZM : 0 ≤ Z - M := by linarith
  have ha := h.a_pos
  have hpow : 0 < (Z + (d.q - 1) * M) ^ d.a := Real.rpow_pos_of_pos hN _
  have hqa : d.q * d.a ≤ 2 - d.q := by
    have h₁ := h.t_le
    have h₂ := h.t_le_one
    have h₃ := h.t_pos
    have h₄ := h.one_le
    have : d.a ≤ d.t := by unfold Data.a; nlinarith
    nlinarith
  have htan := rpow_le_tangent (m := M / Z) h.one_le ha hqa (div_nonneg hM hZ.le)
    ((div_le_one hZ).mpr hMZ)
  have hratio : (1 - M / Z) / (1 + (d.q - 1) * (M / Z)) = (Z - M) / (Z + (d.q - 1) * M) := by
    field_simp
  rw [hratio] at htan
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htan hD)
  rw [Real.div_rpow hZM hN.le, ← mul_div_assoc, le_div_iff₀ hpow]
  refine key.trans ?_
  calc _ ≤ cellSum v G C R d.sepWeight * (Z - M) ^ d.b * (Z - M) ^ (d.t ^ 2) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg hZM h.b_pos.le (by positivity), ← d.a_eq]

end Consequences

/-- The clusters that are not joined to the ghost are compared with all clusters. -/
theorem ghost_compare {q : ℝ} (hq : 1 ≤ q) (hv : ∀ e, 0 ≤ v e) {C R : Finset E} {T : V → ℝ}
    (hT : ∀ x, 0 ≤ T x) {J : Finset V → ℝ} (hJ₀ : J ∅ = 1) (hJ₁ : ∀ K, 1 ≤ J K)
    (hJ : ∀ K L, Disjoint K L → J K * J L ≤ J (K ∪ L)) :
    cellSum v G C R (fun C ↦ ∏ K ∈ C, (Real.exp (∑ x ∈ K, T x) - 1 + q * J K)) *
        cellSum v G C R (fun C ↦ q ^ #C) ≤
      cellSum v G C R (fieldProd q T) * cellSum v G C R (fun C ↦ ∏ K ∈ C, q * J K) := by
  have hJ' : ∀ K, 0 ≤ J K := fun K ↦ zero_le_one.trans (hJ₁ K)
  have key := peel_mul_le_of_weight (v := v) (G := G) hv hq (R := R) (Subset.refl C)
    (a := fun U ↦ ∏ K ∈ U, (Real.exp (∑ x ∈ K, T x) - 1)) (g₁ := J) (g₃ := fun _ ↦ 1)
    (u₂ := fun _ ↦ 1) (u₄ := J)
    (fun U ↦ prod_nonneg fun K _ ↦
      sub_nonneg.mpr (Real.one_le_exp (sum_nonneg fun x _ ↦ hT x)))
    hJ' (fun _ ↦ zero_le_one) hJ₀ rfl (fun _ ↦ zero_le_one) hJ'
    (fun U _ A _ e he ↦ by simp at he) ?_
  · have e₁ : ∀ c : Finset V → ℝ, ∀ C : Finset (Finset V),
        peel (fun U ↦ ∏ K ∈ U, (Real.exp (∑ x ∈ K, T x) - 1)) c C =
          ∏ K ∈ C, (Real.exp (∑ x ∈ K, T x) - 1 + c K) := fun c C ↦ (prod_add _ _ C).symm
    have e₂ : ∀ C : Finset (Finset V),
        ∏ K ∈ C, (Real.exp (∑ x ∈ K, T x) - 1 + q) = fieldProd q T C := fun C ↦
      prod_congr rfl fun K _ ↦ by ring
    simp only [e₁, mul_one, e₂, prod_const] at key
    exact key
  · intro W X X' Y hX hY
    simp only [prod_const_one, mul_one, one_mul]
    refine (prod_le_prod₀ (fun K _ ↦ hJ' _) fun K _ ↦ ?_).trans
      (prod_clusters_mono hJ' hJ (subset_union_left (s₂ := Y)))
    have hdis : Disjoint (K ∩ W) (K \ W) :=
      Finset.disjoint_left.mpr fun x hx hx' ↦ (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
    have hu : K ∩ W ∪ K \ W = K := by
      rw [union_comm]
      exact sdiff_union_inter K W
    calc J (K ∩ W) = J (K ∩ W) * 1 := (mul_one _).symm
      _ ≤ J (K ∩ W) * J (K \ W) := mul_le_mul_of_nonneg_left (hJ₁ _) (hJ' _)
      _ ≤ J (K ∩ W ∪ K \ W) := hJ _ _ hdis
      _ = J K := by rw [hu]

end StatMech.Separation
