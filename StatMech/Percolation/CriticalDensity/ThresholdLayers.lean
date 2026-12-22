module

public import StatMech.Percolation.CriticalDensity.Defs
public import Mathlib.Analysis.PSeries

/-!
# Total rates between clusters of two blocks

The blocks are `{i L, …, i L + L - 1}` for integers `i`, each cut into `m` cells of equal length.
Let `K d ≥ b / d ^ 2` for `d ≥ n₀`, and let two sets fill all cells of their blocks at density `t`,
with `a ≤ b t ^ 2`. The total rate of the pairs between them is at least `a / (d + 1) ^ 2` for
blocks at distance `d ≥ 2`. For neighboring blocks it is as large as one likes when `m` is large:
the cell at position `u` from the common end and the cell at position `v` from it contribute `a /
(u + v + 2) ^ 2`.
-/
@[expose] public section
noncomputable section
open Classical NNReal Finset Filter Topology
namespace StatMech.Excess.ThresholdLayers

variable {K : ℕ → ℝ≥0} {L m n₀ : ℕ} {a b t : ℝ} {i j : ℤ} {C C' : Finset (Fin L)}

/-- The total rate of the pairs between the set `C` in block `i` and the set `C'` in block `j`. -/
def between (K : ℕ → ℝ≥0) (L : ℕ) (i j : ℤ) (C C' : Finset (Fin L)) : ℝ :=
  ∑ x ∈ C, ∑ y ∈ C', (K ((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ).natAbs : ℝ)

theorem between_symm (K : ℕ → ℝ≥0) (L : ℕ) (i j : ℤ) (C C' : Finset (Fin L)) :
    between K L i j C C' = between K L j i C' C := by
  unfold between
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- The set `C` contains at least the fraction `t` of each of the `m` cells. -/
def Filled (m : ℕ) (t : ℝ) (C : Finset (Fin L)) : Prop :=
  ∀ u < m, t * (cell L m u).card ≤ (C ∩ cell L m u).card

/-- The rate of a pair is at least `b / R ^ 2` when its distance lies in `[n₀, R]`. -/
theorem le_rate (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) {d : ℕ} {R : ℝ} (hR : 0 < R)
    (h : n₀ ≤ d) (h' : (d : ℝ) ≤ R) : b / R ^ 2 ≤ K d := by
  rw [div_le_iff₀ (by positivity)]
  calc b ≤ (d : ℝ) ^ 2 * K d := hK d h
    _ ≤ R ^ 2 * K d := by gcongr
    _ = _ := mul_comm _ _

/-- Two sets with at least `t ℓ` points each and distances in `[n₀, c ℓ]` have total rate at least
`a / c ^ 2`. -/
theorem le_between (ha : 0 < a) (ht : 0 ≤ t) (hab : a ≤ b * t ^ 2)
    (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) {ℓ : ℕ} (hℓ : 0 < ℓ) {c : ℝ} (hc : 0 < c)
    (hC : t * ℓ ≤ C.card) (hC' : t * ℓ ≤ C'.card)
    (h : ∀ x ∈ C, ∀ y ∈ C', n₀ ≤ ((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ).natAbs ∧
      (((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ).natAbs : ℝ) ≤ c * ℓ) :
    a / c ^ 2 ≤ between K L i j C C' := by
  have hb : 0 ≤ b := by
    by_contra hb
    nlinarith [sq_nonneg t]
  have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have h1 : (C.card : ℝ) * (C'.card * (b / (c * ℓ) ^ 2)) ≤ between K L i j C C' := by
    unfold between
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx ↦ card_nsmul_le_sum _ _ _ fun y hy ↦ ?_
    exact le_rate hK (by positivity) (h x hx y hy).1 (h x hx y hy).2
  refine le_trans ?_ h1
  calc a / c ^ 2 ≤ b * t ^ 2 / c ^ 2 := by gcongr
    _ = t * ℓ * (t * ℓ * (b / (c * ℓ) ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Cells -/

theorem mem_cell (hm : 0 < m) {ℓ : ℕ} (hL : L = m * ℓ) {u : ℕ} {x : Fin L} :
    x ∈ cell L m u ↔ u * ℓ ≤ x ∧ (x : ℕ) < (u + 1) * ℓ := by
  subst hL
  simp only [cell, mem_filter, mem_univ, true_and]
  rw [Nat.mul_left_comm u m ℓ, Nat.mul_left_comm (u + 1) m ℓ, Nat.mul_le_mul_left_iff hm,
    Nat.mul_lt_mul_left hm]

/-- The cells have `L / m` points. -/
theorem card_cell (hm : 0 < m) {ℓ : ℕ} (hL : L = m * ℓ) {u : ℕ} (hu : u < m) :
    (cell L m u).card = ℓ := by
  have h : (cell L m u).map Fin.valEmbedding = Ico (u * ℓ) ((u + 1) * ℓ) := by
    ext k
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_cell hm hL).mp hx
    · intro hk
      have : k < L := by
        rw [hL]
        exact hk.2.trans_le (Nat.mul_le_mul_right ℓ hu)
      exact ⟨⟨k, this⟩, (mem_cell hm hL).mpr hk, rfl⟩
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico, ← Nat.sub_mul]
  simp

/-- A sum over a set of points can be taken cell by cell. -/
theorem sum_cells (hm : 0 < m) (C : Finset (Fin L)) (f : Fin L → ℝ) :
    ∑ u ∈ range m, ∑ x ∈ C ∩ cell L m u, f x = ∑ x ∈ C, f x := by
  rw [← sum_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_range, mem_inter]
    constructor
    · rintro ⟨u, -, hx, -⟩
      exact hx
    · intro hx
      obtain ⟨u, hu, -⟩ := existsUnique_mem_cell hm x
      exact ⟨u, hu.1, hx, hu.2⟩
  · intro u hu v hv huv
    refine disjoint_left.mpr fun x hx hx' ↦ huv ?_
    exact (existsUnique_mem_cell hm x).unique ⟨mem_range.mp hu, (mem_inter.mp hx).2⟩
      ⟨mem_range.mp hv, (mem_inter.mp hx').2⟩

/-- A set that fills all cells at density `t` has density at least `t` in the block. -/
theorem Filled.le_card (hm : 0 < m) (h : Filled m t C) : t * L ≤ C.card := by
  have h1 := sum_cells hm C fun _ ↦ 1
  have h2 := sum_cells hm (univ : Finset (Fin L)) fun _ ↦ 1
  simp only [sum_const, nsmul_eq_mul, mul_one, univ_inter, card_univ, Fintype.card_fin] at h1 h2
  rw [← h1, ← h2, mul_sum]
  exact sum_le_sum fun u hu ↦ h u (mem_range.mp hu)

/-! ### Blocks that are not neighbors -/

theorem le_between_of_two_le (ha : 0 < a) (ht : 0 ≤ t) (hab : a ≤ b * t ^ 2)
    (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hm : 0 < m) (hn : n₀ ≤ L)
    (hC : Filled m t C) (hC' : Filled m t C') (hij : 2 ≤ |i - j|) :
    a / (|i - j| + 1 : ℝ) ^ 2 ≤ between K L i j C C' := by
  refine le_between ha ht hab hK hL (by positivity) (hC.le_card hm) (hC'.le_card hm)
    fun x _ y _ ↦ ?_
  have hx := x.isLt
  have hy := y.isLt
  obtain ⟨d, hd⟩ : ∃ d : ℕ, |i - j| = d := ⟨(i - j).natAbs, (Int.natCast_natAbs _).symm⟩
  have hd' : (2 : ℤ) ≤ d := hd ▸ hij
  have hcast : ((|i - j| : ℤ) : ℝ) = d := by rw [hd, Int.cast_natCast]
  have key : ((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ) = (i - j) * L + ((x : ℕ) - (y : ℕ)) := by
    ring
  rw [key, hcast]
  have hdL : (2 : ℤ) * L ≤ d * L := by gcongr
  have h2 : (n₀ : ℤ) ≤ ((i - j) * L + ((x : ℕ) - (y : ℕ)) : ℤ).natAbs ∧
      (((i - j) * L + ((x : ℕ) - (y : ℕ)) : ℤ).natAbs : ℤ) ≤ (d + 1) * L := by
    have hdL' : ((d : ℤ) + 1) * L = d * L + L := by ring
    rw [hdL']
    rcases abs_choice (i - j) with h | h
    · rw [show i - j = d by omega]
      omega
    · rw [show i - j = -d by omega, neg_mul]
      omega
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

/-! ### Neighboring blocks -/

/-- The part of the total rate between neighbors that comes from pairs of cells other than the two
cells at the common end. -/
def ladder (a : ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ range m, ∑ v ∈ range m, if u + v = 0 then 0 else a / (u + v + 2 : ℝ) ^ 2

theorem ladder_le_between (ha : 0 < a) (ht : 0 ≤ t) (hab : a ≤ b * t ^ 2)
    (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hm : 0 < m) (hmL : m ∣ L)
    (hn : n₀ * m ≤ L) (hC : Filled m t C) (hC' : Filled m t C') (hij : j = i + 1) :
    ladder a m ≤ between K L i j C C' := by
  obtain ⟨ℓ, hℓ⟩ := hmL
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ by simp [hℓ, h] at hL
  have hnℓ : n₀ ≤ ℓ := by
    rw [hℓ, mul_comm] at hn
    exact Nat.le_of_mul_le_mul_left hn hm
  have hsum : between K L i j C C' = ∑ u ∈ range m, ∑ v ∈ range m,
      between K L i j (C ∩ cell L m (m - 1 - u)) (C' ∩ cell L m v) := by
    rw [sum_range_reflect (fun u ↦ ∑ v ∈ range m,
      between K L i j (C ∩ cell L m u) (C' ∩ cell L m v)) m]
    unfold between
    rw [← sum_cells hm C]
    refine sum_congr rfl fun u _ ↦ Eq.trans (sum_congr rfl fun x _ ↦ ?_) sum_comm
    exact (sum_cells hm C' fun y ↦ (K ((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ).natAbs : ℝ)).symm
  rw [hsum]
  refine sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦ ?_
  have hu := mem_range.mp hu
  have hv := mem_range.mp hv
  split_ifs with h0
  · exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ NNReal.coe_nonneg _
  have hu' : m - 1 - u < m := by omega
  refine le_between ha ht hab hK hℓ0 (by positivity) ?_ ?_ fun x hx y hy ↦ ?_
  · simpa [card_cell hm hℓ hu'] using hC _ hu'
  · simpa [card_cell hm hℓ hv] using hC' _ hv
  · have hx := (mem_cell hm hℓ).mp (mem_inter.mp hx).2
    have hy := (mem_cell hm hℓ).mp (mem_inter.mp hy).2
    have h1 : (m - 1 - u + 1) * ℓ + u * ℓ = L := by
      rw [← Nat.add_mul, hℓ]
      congr 1
      omega
    have h2 : (m - 1 - u + 1) * ℓ = (m - 1 - u) * ℓ + ℓ := by ring
    have h3 : (v + 1) * ℓ = v * ℓ + ℓ := by ring
    have h4 : ℓ ≤ u * ℓ + v * ℓ := by
      rw [← Nat.add_mul]
      exact Nat.le_mul_of_pos_left ℓ (by omega)
    have key : ((i * L + (x : ℕ)) - (j * L + (y : ℕ)) : ℤ) = (x : ℕ) - (L + (y : ℕ)) := by
      rw [hij]
      ring
    rw [key]
    have h5 : ((x : ℕ) - (L + (y : ℕ)) : ℤ).natAbs ≤ (u + v + 2) * ℓ ∧
        n₀ ≤ ((x : ℕ) - (L + (y : ℕ)) : ℤ).natAbs := by
      have h6 : (u + v + 2) * ℓ = u * ℓ + v * ℓ + 2 * ℓ := by ring
      rw [h6]
      omega
    exact ⟨h5.2, by exact_mod_cast h5.1⟩

/-- The contribution of the cells grows without bound with their number. -/
theorem exists_le_ladder (ha : 0 < a) (D : ℝ) : ∃ m₀, ∀ m ≥ m₀, D ≤ ladder a m := by
  have hrow (u : ℕ) (m : ℕ) (hu : u < m) :
      a / 4 * (1 / (u + 1 : ℝ)) - (if u = 0 then a / 4 else 0) ≤
        ∑ v ∈ range m, if u + v = 0 then 0 else a / (u + v + 2 : ℝ) ^ 2 := by
    have hnn (v : ℕ) : 0 ≤ if u + v = 0 then 0 else a / (u + v + 2 : ℝ) ^ 2 := by
      split_ifs <;> positivity
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · refine le_trans (le_of_eq ?_) (sum_nonneg fun v _ ↦ hnn v)
      simp
    · rw [ite_eq_right hu0.ne', sub_zero]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hu)
        fun v _ _ ↦ hnn v)
      have h : ∀ v ∈ range (u + 1), a / (2 * (u + 1) : ℝ) ^ 2 ≤
          if u + v = 0 then 0 else a / (u + v + 2 : ℝ) ^ 2 := fun v hv ↦ by
        have hv : (v : ℝ) ≤ u := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hv)
        rw [ite_eq_right (by omega)]
        gcongr
        linarith
      refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ _ h)
      rw [card_range, nsmul_eq_mul]
      push_cast
      field_simp
      norm_num
  have hlim := (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show 0 < a / 4 by positivity)).eventually_ge_atTop (D + a / 4)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hlim
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have h1 := hm₀ m hm
  have h2 := sum_le_sum fun u hu ↦ hrow u m (mem_range.mp hu)
  rw [sum_sub_distrib, ← mul_sum] at h2
  have h3 : ∑ u ∈ range m, (if u = 0 then a / 4 else 0) ≤ a / 4 := by
    rw [sum_ite_eq' (range m) 0 fun _ ↦ a / 4]
    split_ifs
    · exact le_rfl
    · positivity
  unfold ladder
  linarith

/-- The total rate between neighbors is at least `D` once there are enough cells. -/
theorem le_between_of_neighbors (ha : 0 < a) (ht : 0 ≤ t) (hab : a ≤ b * t ^ 2)
    (hK : ∀ d ≥ n₀, b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hm : 0 < m) (hmL : m ∣ L)
    (hn : n₀ * m ≤ L) (hC : Filled m t C) (hC' : Filled m t C') (hij : |i - j| = 1) :
    ladder a m ≤ between K L i j C C' := by
  rcases (_root_.abs_eq zero_le_one).mp hij with h | h
  · rw [between_symm]
    exact ladder_le_between ha ht hab hK hL hm hmL hn hC' hC (by omega)
  · exact ladder_le_between ha ht hab hK hL hm hmL hn hC hC' (by omega)

end StatMech.Excess.ThresholdLayers
