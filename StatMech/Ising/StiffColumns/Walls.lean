module

public import StatMech.Ising.StiffColumns.Contraction

/-! Shapes of one column. A shape that violates many strong bonds has a much smaller score than the
best shape, and a stiff column has few shapes with few violated strong bonds. -/
@[expose] public section
noncomputable section
open Real Finset
namespace StatMech.StiffColumns

variable {m : ℕ}

/-- The bonds with `|v y| ≥ s` that the shape `φ` violates. -/
def violations (closed : Bool) (s : ℝ) (v : Fin m → ℝ) (φ : Fin m → Bool) : Finset (Fin m) :=
  (bonds closed m).filter fun y ↦
    s ≤ |v y| ∧ v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y))) < 0

/-- The shapes that violate at most `k` strong bonds. -/
def shapes (closed : Bool) (s : ℝ) (k : ℕ) (v : Fin m → ℝ) : Finset (Fin m → Bool) :=
  univ.filter fun φ ↦ #(violations closed s v φ) ≤ k

theorem sign_eq_neg_one_pow (n : ℕ) (b : Bool) :
    Tilt.sign (b ^^ decide (Odd n)) = (-1) ^ n * Tilt.sign b := by
  rw [Tilt.sign_xor, mul_comm]
  by_cases h : Odd n
  · simp [h, Tilt.sign, h.neg_one_pow]
  · simp [h, Tilt.sign, (Nat.not_odd_iff_even.1 h).neg_one_pow]

/-- Change the sign of a shape across every bond of `S`, starting from the first site. -/
def crossWalls (S : Finset (Fin m)) (φ : Fin m → Bool) : Fin m → Bool :=
  fun y ↦ φ y ^^ decide (Odd #(S.filter (· < y)))

theorem crossWalls_bond {S : Finset (Fin m)} (hS : Even #S) (φ : Fin m → Bool) (y : Fin m) :
    Tilt.sign (crossWalls S φ y) * Tilt.sign (crossWalls S φ (next y)) =
      (if y ∈ S then -1 else 1) * (Tilt.sign (φ y) * Tilt.sign (φ (next y))) := by
  classical
  have key : (-1 : ℝ) ^ #(S.filter (· < y)) * (-1) ^ #(S.filter (· < next y)) =
      if y ∈ S then -1 else 1 := by
    have hsq (n : ℕ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
      rw [← pow_add, ← two_mul]
      simp
    have hunion : #(S.filter (· ≤ y)) = #(S.filter (· < y)) + if y ∈ S then 1 else 0 := by
      have : S.filter (· ≤ y) = S.filter (· < y) ∪ S.filter (· = y) := by
        ext z
        simp only [mem_filter, mem_union, le_iff_lt_or_eq]
        tauto
      rw [this, card_union_of_disjoint, filter_eq']
      · split_ifs <;> simp
      · exact disjoint_filter.2 fun z _ h1 h2 ↦ h1.ne h2
    by_cases h : (y : ℕ) + 1 < m
    · have hn : ((next y : Fin m) : ℕ) = y + 1 := Nat.mod_eq_of_lt h
      have : S.filter (· < next y) = S.filter (· ≤ y) := by
        ext z
        simp only [mem_filter, Fin.lt_def, Fin.le_def, hn]
        exact and_congr_right fun _ ↦ by omega
      rw [this, hunion, pow_add, ← mul_assoc, hsq]
      split_ifs <;> simp
    · have hm : (y : ℕ) + 1 = m := by omega
      have hn : ((next y : Fin m) : ℕ) = 0 := by simp [next, hm]
      have h0 : S.filter (· < next y) = ∅ := by
        ext z
        simp [Fin.lt_def, hn]
      have h1 : S.filter (· ≤ y) = S := by
        ext z
        simp only [mem_filter, Fin.le_def]
        exact and_iff_left (by omega)
      rw [h1] at hunion
      rw [h0, card_empty, pow_zero, mul_one]
      have h2 : (-1 : ℝ) ^ (#(S.filter (· < y)) + if y ∈ S then 1 else 0) = 1 := by
        rw [← hunion, hS.neg_one_pow]
      rw [pow_add] at h2
      split_ifs at h2 ⊢ <;> simp at h2 ⊢ <;> linarith
  simp only [crossWalls]
  rw [sign_eq_neg_one_pow, sign_eq_neg_one_pow, ← key]
  ring

theorem sign_mul_sign_abs (b c : Bool) : |Tilt.sign b * Tilt.sign c| = 1 := by
  rw [abs_mul, abs_sign, abs_sign, one_mul]

/-- Flipping between violated strong bonds in pairs removes all but at most one of them. -/
theorem exists_columnScore_ge (closed : Bool) {s : ℝ} (hs : 0 < s) (v : Fin m → ℝ)
    (φ : Fin m → Bool) {k : ℕ} (hk : k < #(violations closed s v φ)) :
    ∃ φ', columnScore closed v φ + 2 * s * k ≤ columnScore closed v φ' := by
  classical
  obtain ⟨S, hS, hSe, hSk⟩ : ∃ S ⊆ violations closed s v φ, Even #S ∧ k ≤ #S := by
    by_cases he : Even k
    · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hk.le
      exact ⟨S, hS, hc ▸ he, hc.ge⟩
    · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hk)
      exact ⟨S, hS, hc ▸ (Nat.not_even_iff_odd.1 he).add_one, by omega⟩
  refine ⟨crossWalls S φ, ?_⟩
  have hSb : S ⊆ bonds closed m := hS.trans (filter_subset _ _)
  have h1 : columnScore closed v (crossWalls S φ) = columnScore closed v φ +
      ∑ y ∈ S, -2 * (v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y)))) := by
    have h2 : ∑ y ∈ S, -2 * (v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y)))) =
        ∑ y ∈ bonds closed m, if y ∈ S then
          -2 * (v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y)))) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hSb]
    rw [h2, columnScore, columnScore, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [crossWalls_bond hSe φ y]
    split_ifs <;> ring
  have h3 : ∑ _y ∈ S, 2 * s ≤
      ∑ y ∈ S, -2 * (v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y)))) := by
    refine sum_le_sum fun y hy ↦ ?_
    obtain ⟨-, h4, h5⟩ := mem_filter.1 (hS hy)
    have h6 : |v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y)))| = |v y| := by
      rw [abs_mul, sign_mul_sign_abs, mul_one]
    rw [abs_of_neg h5] at h6
    linarith
  rw [sum_const, nsmul_eq_mul] at h3
  have h7 : (k : ℝ) ≤ #S := Nat.cast_le.2 hSk
  rw [h1]
  nlinarith

/-- The best shape beats every shape with more than `k` violated strong bonds by `2 s k`. -/
theorem exists_best (closed : Bool) {s : ℝ} (hs : 0 < s) (v : Fin m → ℝ) (k : ℕ) :
    ∃ τ, ∀ φ ∉ shapes closed s k v,
      columnScore closed v φ + 2 * s * k ≤ columnScore closed v τ := by
  obtain ⟨τ, hτ⟩ := Finite.exists_max (columnScore closed v)
  refine ⟨τ, fun φ hφ ↦ ?_⟩
  obtain ⟨φ', h⟩ := exists_columnScore_ge closed hs v φ (k := k) (by simpa [shapes] using hφ)
  exact h.trans (hτ φ')

/-- A shape is determined by its first spin, its violated strong bonds and its walls on the bonds
that are not strong. -/
theorem card_shapes_le (closed : Bool) {s : ℝ} (hs : 0 < s) (v : Fin m → ℝ) (k : ℕ) :
    #(shapes closed s k v) ≤ 2 * #{S : Finset (Fin m) | #S ≤ k} *
      2 ^ #((bonds closed m).filter fun y ↦ |v y| < s) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · calc #(shapes closed s k v) ≤ 1 := card_le_one_of_subsingleton _
      _ ≤ _ := by
        have h0 : (univ.filter fun S : Finset (Fin 0) ↦ #S ≤ k).Nonempty :=
          ⟨∅, mem_filter.2 ⟨mem_univ _, by simp⟩⟩
        have := h0.card_pos
        have h1 : 0 < 2 ^ #((bonds closed 0).filter fun y ↦ |v y| < s) := by positivity
        exact Nat.succ_le_of_lt (by positivity)
  let weak := (bonds closed m).filter fun y ↦ |v y| < s
  let code : (Fin m → Bool) → Bool × Finset (Fin m) × Finset (Fin m) := fun φ ↦
    (φ ⟨0, hm⟩, violations closed s v φ, weak.filter fun y ↦ φ y = φ (next y))
  have hcard : #(shapes closed s k v) ≤ #((univ : Finset Bool) ×ˢ
      (univ.filter fun S : Finset (Fin m) ↦ #S ≤ k) ×ˢ weak.powerset) := by
    refine card_le_card_of_injOn code (fun φ hφ ↦ ?_) fun φ _ φ' _ e ↦ ?_
    · have h1 : #(violations closed s v φ) ≤ k := by simpa [shapes] using hφ
      have h2 : weak.filter (fun y ↦ φ y = φ (next y)) ⊆ weak := filter_subset _ _
      simp only [coe_product, Set.mem_prod, code, mem_coe, mem_univ, mem_filter, mem_powerset,
        true_and]
      exact ⟨h1, h2⟩
    · simp only [code, Prod.mk.injEq] at e
      obtain ⟨e0, e1, e2⟩ := e
      have hstep (y : Fin m) (hy : (y : ℕ) + 1 < m) (h : φ y = φ' y) :
          φ (next y) = φ' (next y) := by
        have hb : y ∈ bonds closed m := by simp [bonds, hy]
        by_cases hw : |v y| < s
        · have h1 := congrArg (y ∈ ·) e2
          simp only [weak, mem_filter, hb, hw, true_and, eq_iff_iff] at h1
          rw [h] at h1
          revert h1
          cases φ' y <;> cases φ (next y) <;> cases φ' (next y) <;> simp
        · have h1 := congrArg (y ∈ ·) e1
          simp only [violations, mem_filter, hb, not_lt.1 hw, true_and, eq_iff_iff, h] at h1
          have h2 : v y ≠ 0 := by
            rintro h2
            rw [h2, abs_zero] at hw
            exact hw hs
          revert h1
          rcases lt_or_gt_of_ne h2 with h3 | h3
          · have h4 := h3.le.not_gt
            cases φ' y <;> cases φ (next y) <;> cases φ' (next y) <;> simp [Tilt.sign, h3, h4]
          · have h4 := h3.le.not_gt
            cases φ' y <;> cases φ (next y) <;> cases φ' (next y) <;> simp [Tilt.sign, h3, h4]
      have hall (n : ℕ) (hn : n < m) : φ ⟨n, hn⟩ = φ' ⟨n, hn⟩ := by
        induction n with
        | zero => exact e0
        | succ n ih =>
          have := hstep ⟨n, by omega⟩ hn (ih (by omega))
          have hnext : next (⟨n, by omega⟩ : Fin m) = ⟨n + 1, hn⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hn)
          rwa [hnext] at this
      exact funext fun y ↦ hall y y.2
  refine hcard.trans_eq ?_
  rw [card_product, card_product, card_powerset]
  simp [weak, mul_assoc]

/-- The number of sets with at most `k` elements, by comparing with `∑ r ^ #S = (1 + r) ^ m`. -/
theorem card_small_sets_le (k : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (#{S : Finset (Fin m) | #S ≤ k} : ℝ) ≤ (r ^ k)⁻¹ * (1 + r) ^ m := by
  have h1 : ∑ S : Finset (Fin m), r ^ #S = (1 + r) ^ m := by
    have := Finset.sum_pow_mul_eq_add_pow r 1 (univ : Finset (Fin m))
    simpa [add_comm] using this
  rw [← h1, le_inv_mul_iff₀ (by positivity)]
  calc r ^ k * (#{S : Finset (Fin m) | #S ≤ k} : ℝ)
      = ∑ S : Finset (Fin m) with #S ≤ k, r ^ k := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ S : Finset (Fin m) with #S ≤ k, r ^ #S := sum_le_sum fun S hS ↦
        pow_le_pow_of_le_one hr.le hr1 (mem_filter.1 hS).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity

/-- A stiff column has at most `C exp (m (H(ε) + ρ log 2))` shapes with at most `ε m + 1` violated
strong bonds, with `C = 2 (1 - ε) / ε` and the binary entropy `H`. -/
theorem card_shapes_le_exp {closed : Bool} {s ρ ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε' : ε < 1 / 2)
    {v : Fin m → ℝ} (hv : Stiff closed s ρ v) {k : ℕ} (hk : (k : ℝ) ≤ ε * m + 1) :
    (#(shapes closed s k v) : ℝ) ≤
      2 * ((1 - ε) / ε) * exp (m * (binEntropy ε + ρ * log 2)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hr : 0 < ε / (1 - ε) := by positivity
  have hr1 : ε / (1 - ε) ≤ 1 := by rw [div_le_one h1ε]; linarith
  set L := log ((1 - ε) / ε) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hq : 0 < (1 - ε) / ε := by positivity
  have h1 : (((ε / (1 - ε)) ^ k)⁻¹ : ℝ) ≤ (1 - ε) / ε * exp (ε * m * L) := by
    rw [← inv_pow, inv_div]
    calc ((1 - ε) / ε) ^ k = exp (k * L) := by rw [mul_comm, exp_mul, exp_log hq, rpow_natCast]
      _ ≤ exp (L + ε * m * L) := exp_le_exp.2 (by nlinarith)
      _ = _ := by rw [exp_add, exp_log hq]
  have h2 : (1 + ε / (1 - ε)) ^ m = exp (-(m * log (1 - ε))) := by
    have : 1 + ε / (1 - ε) = (1 - ε)⁻¹ := by field_simp; ring
    rw [this, ← mul_neg, ← log_inv, mul_comm, exp_mul, exp_log (inv_pos.2 h1ε), rpow_natCast]
  have h3 : ((2 : ℝ) ^ #((bonds closed m).filter fun y ↦ |v y| < s)) ≤ exp (m * (ρ * log 2)) := by
    rw [← rpow_natCast, rpow_def_of_pos two_pos]
    have := log_pos one_lt_two
    exact exp_le_exp.2 (by nlinarith [show _ ≤ ρ * m from hv])
  have h4 : (#(shapes closed s k v) : ℝ) ≤ 2 * (#{S : Finset (Fin m) | #S ≤ k} : ℝ) *
      2 ^ #((bonds closed m).filter fun y ↦ |v y| < s) := by
    exact_mod_cast card_shapes_le closed hs v k
  calc (#(shapes closed s k v) : ℝ) ≤ _ := h4
    _ ≤ 2 * (((1 - ε) / ε * exp (ε * m * L)) * exp (-(m * log (1 - ε)))) *
        exp (m * (ρ * log 2)) := by
        have h5 := card_small_sets_le (m := m) k hr hr1
        rw [h2] at h5
        have h6 := h5.trans (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
        gcongr
    _ = 2 * ((1 - ε) / ε) * exp (ε * m * L + -(m * log (1 - ε)) + m * (ρ * log 2)) := by
        rw [exp_add, exp_add]
        ring
    _ = _ := by
        congr 2
        rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, hL,
          log_div h1ε.ne' hε.ne']
        ring

end StatMech.StiffColumns
