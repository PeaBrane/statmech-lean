module

public import StatMech.Percolation.SiteBond.Step
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# All scales, and the infinite cluster

The half-lengths are `scale M 0 = 1` and `scale M (n + 1) = M * 2 ^ (n + 1) * scale M n`. The
densities decrease from `1` to at least `1 - s₀ / M`. The failure probability at scale `n` is at
most `ρ / (M * 2 ^ (n + 1)) ^ 2`. If at every scale all sub-blocks of the next block at `x` are
good, the cluster of `x` is infinite.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical Finset
open OAI.ProductCylinder (law)
namespace StatMech.SiteBond

variable {η : Sym2 ℤ → Bool} {x : ℤ}

/-- The half-length of the blocks at scale `n`. -/
def scale (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => M * 2 ^ (n + 1) * scale M n

/-- The density required at scale `n`. -/
def density (c : ℝ) (n : ℕ) : ℝ := 1 - c * (1 - (1 / 2) ^ n)

/-- The size required at scale `n`. -/
def level (c : ℝ) (M n : ℕ) : ℝ := 2 * density c n * scale M n

theorem lt_scale {M : ℕ} (hM : 1 ≤ M) (n : ℕ) : n < scale M n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    have h1 : 2 ≤ M * 2 ^ (n + 1) := by
      have h := Nat.one_le_two_pow (n := n)
      calc 2 ≤ 1 * 2 ^ (n + 1) := by rw [one_mul, pow_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hM
    have h2 := Nat.mul_le_mul_right (scale M n) h1
    rw [scale]
    omega

theorem density_le_one {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : density c n ≤ 1 := by
  have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold density
  nlinarith

theorem le_density {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 1 - c ≤ density c n := by
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  unfold density
  nlinarith

theorem density_succ {s₀ M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    density (s₀ / M) (n + 1) = density (s₀ / M) n - s₀ / (M * 2 ^ (n + 1) : ℕ) := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  unfold density
  push_cast
  rw [one_div, inv_pow, inv_pow]
  field_simp
  ring

theorem closed_probability (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) (e : Sym2 ℤ) :
    (law r).real {η | η e = false} = 1 - r e := by
  rw [OAI.InfiniteConditioning.single_probability]
  simp [OAI.InfiniteConditioning.bitProbability]

/-- Blocks of two sites are good unless a site is absent or the pair is closed. -/
theorem two_sites_fail (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) (x : ℤ) :
    (law r).real {η | ¬ Good η (block x 1) 2} ≤
      (1 - (r s(x, x) : ℝ)) + (1 - (r s(x + 1, x + 1) : ℝ)) + (1 - (r s(x, x + 1) : ℝ)) := by
  have hsub : {η | ¬ Good η (block x 1) 2} ⊆
      ({η | η s(x, x) = false} ∪ {η | η s(x + 1, x + 1) = false}) ∪
        {η | η s(x, x + 1) = false} := by
    intro η hη
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Bool.not_eq_false] at h
    have hx : x ∈ block x 1 := mem_block.mpr (by omega)
    have hx' : x + 1 ∈ block x 1 := mem_block.mpr (by omega)
    refine hη ⟨x, mem_big_of_connected subset_rfl (by simp [card_block]) hx fun u hu ↦ ?_⟩
    have hu' := mem_block.mp hu
    obtain rfl | rfl : u = x ∨ u = x + 1 := by omega
    · exact .refl
    · exact .single ⟨hx, hx', by omega, h.1.1, h.1.2, h.2⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [closed_probability]
  refine add_le_add ((measureReal_union_le _ _).trans ?_) le_rfl
  rw [closed_probability, closed_probability]

/-- The failure probabilities at all scales. -/
theorem fail_le (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) {a α ρ : ℝ} {s₀ M : ℕ} (ha : 0 ≤ a)
    (hr : ∀ x y : ℤ, 2 ≤ |x - y| → 1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ r s(x, y))
    (hα : 0 < α) (hs : 1 ≤ s₀) (hM : s₀ < M) (hc : (s₀ : ℝ) / M < 1 / 4)
    (hατ : α ≤ a * (1 - (s₀ : ℝ) / M) ^ 2) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 32)
    (hδ : ∀ s : Finset ℕ, (∀ k ∈ s, s₀ ≤ k) → ∑ k ∈ s, endWeight α k ≤ 1 / 16)
    (h0 : ∀ x, (law r).real {η | ¬ Good η (block x 1) 2} ≤ ρ / (2 * M) ^ 2) (n : ℕ) :
    ∀ x, (law r).real {η | ¬ Good η (block x (scale M n)) (level (s₀ / M) M n)} ≤
      ρ / (M * 2 ^ (n + 1) : ℕ) ^ 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hc0 : 0 ≤ (s₀ : ℝ) / M := by positivity
  induction n with
  | zero =>
    intro x
    have h1 := h0 x
    simp only [level, scale, density]
    norm_num
    rw [mul_comm (M : ℝ) 2]
    exact h1
  | succ n ih =>
    intro x
    have hd := le_density hc0 n
    have hCM : M ≤ M * 2 ^ (n + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    have h1 := one_step r (C := M * 2 ^ (n + 1)) (δ := 1 / 16) ha hr hα (τ := density (s₀ / M) n)
      (by linarith) (density_le_one hc0 n)
      (hατ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hd 2) ha))
      (Nat.one_le_iff_ne_zero.mpr (by have := lt_scale (by omega : 1 ≤ M) n; omega)) hs (by omega)
      hδ ih x
    rw [← density_succ (by omega)] at h1
    refine h1.trans ?_
    have hC : (0 : ℝ) < (M * 2 ^ (n + 1) : ℕ) := by push_cast; positivity
    have h2 : ((M * 2 ^ (n + 1 + 1) : ℕ) : ℝ) = 2 * (M * 2 ^ (n + 1) : ℕ) := by
      push_cast; ring
    rw [h2]
    generalize ((M * 2 ^ (n + 1) : ℕ) : ℝ) = C at hC
    have h3 : 4 * C ^ 2 * (ρ / C ^ 2) ^ 2 + 2 * (1 / 16) * (ρ / C ^ 2) =
        (4 * ρ + 1 / 8) * ρ / C ^ 2 := by field_simp; ring
    have h4 : ρ / (2 * C) ^ 2 = 1 / 4 * ρ / C ^ 2 := by field_simp; norm_num
    rw [h3, h4]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρ) (by positivity)

/-- If all sub-blocks at every scale are good, then `x` lies in the large component of its block at
every scale. -/
theorem mem_big_all_scales {s₀ M : ℕ} (hM : 1 ≤ M) (hc : (s₀ : ℝ) / M < 1 / 4)
    (h : ∀ n j, j + 2 ≤ 2 * (M * 2 ^ (n + 1)) →
      Good η (sub x (scale M n) j) (level (s₀ / M) M n)) (n : ℕ) :
    x ∈ big η (block x (scale M n)) (level (s₀ / M) M n) := by
  have hc0 : 0 ≤ (s₀ : ℝ) / M := by positivity
  have hC (n : ℕ) : 1 ≤ M * 2 ^ (n + 1) := Nat.mul_pos hM (by positivity)
  induction n with
  | zero =>
    have h1 := h 0 0 (by have := hC 0; omega)
    have h2 : level (s₀ / M) M 0 = 2 := by simp [level, density, scale]
    rw [h2] at h1 ⊢
    simp only [scale, sub, Nat.cast_zero, zero_mul, add_zero] at h1 ⊢
    obtain ⟨v, hv⟩ := h1
    have h3 : comp η (block x 1) v = block x 1 := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [card_block]
      exact_mod_cast (mem_filter.mp hv).2
    have hx : x ∈ block x 1 := mem_block.mpr (by omega)
    have h4 {u : ℤ} (hu : u ∈ block x 1) : Conn η (block x 1) v u :=
      (mem_filter.mp (h3.symm ▸ hu : u ∈ comp η (block x 1) v)).2
    exact mem_big_of_connected subset_rfl (by simp [card_block]) hx
      fun u hu ↦ (h4 hx).symm.trans (h4 hu)
  | succ n ih =>
    have hK : (0 : ℝ) < scale M n := by
      exact_mod_cast (Nat.zero_le n).trans_lt (lt_scale hM n)
    have hd := le_density hc0 n
    refine mem_big_of_all_good (t := level (s₀ / M) M n) ?_ ?_ (h n) (hC n) ih
    · unfold level
      nlinarith
    · have h1 : (0 : ℝ) ≤ s₀ / (M * 2 ^ (n + 1) : ℕ) := by positivity
      rw [level, level, density_succ hM, scale, Nat.cast_mul (M * 2 ^ (n + 1))]
      have h2 : (0 : ℝ) ≤ (M * 2 ^ (n + 1) : ℕ) * scale M n := by positivity
      nlinarith

/-- A site in the large component of its block at every scale has an infinite cluster. -/
theorem infinite_of_mem_big {s₀ M : ℕ} (hM : 1 ≤ M) (hc : (s₀ : ℝ) / M < 1 / 4)
    (h : ∀ n, x ∈ big η (block x (scale M n)) (level (s₀ / M) M n)) :
    {y | Relation.ReflTransGen (Link η) x y}.Infinite := by
  intro hfin
  let n := hfin.toFinset.card
  have h1 := (mem_filter.mp (h n)).2
  have h2 : (comp η (block x (scale M n)) x).card ≤ n :=
    card_le_card fun y hy ↦ hfin.mem_toFinset.mpr (mem_filter.mp hy).2.link
  have h3 : ((comp η (block x (scale M n)) x).card : ℝ) ≤ n := by exact_mod_cast h2
  have h4 : (n : ℝ) < scale M n := by exact_mod_cast lt_scale hM n
  have h5 := le_density (c := s₀ / M) (by positivity) n
  have h6 : (0 : ℝ) ≤ n := by positivity
  unfold level at h1
  nlinarith

/-- The union bound over all scales. -/
theorem infinite_probability (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) {ρ : ℝ} {s₀ M : ℕ} (hM : 1 ≤ M)
    (hc : (s₀ : ℝ) / M < 1 / 4) (hρ : 0 ≤ ρ)
    (h : ∀ n x, (law r).real {η | ¬ Good η (block x (scale M n)) (level (s₀ / M) M n)} ≤
      ρ / (M * 2 ^ (n + 1) : ℕ) ^ 2) (x : ℤ) :
    1 - 2 * ρ ≤ (law r).real {η | {y | Relation.ReflTransGen (Link η) x y}.Infinite} := by
  let S : ℕ → Set (Sym2 ℤ → Bool) := fun n ↦ ⋃ j ∈ range (2 * (M * 2 ^ (n + 1))),
    {η | ¬ Good η (sub x (scale M n) j) (level (s₀ / M) M n)}
  have hS (n : ℕ) : (law r).real (S n) ≤ 2 * ρ / 2 / 2 ^ n := by
    have hC : (2 : ℝ) ^ (n + 1) ≤ (M * 2 ^ (n + 1) : ℕ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hM)
    have hC0 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    calc (law r).real (S n) ≤ ∑ j ∈ range (2 * (M * 2 ^ (n + 1))),
          ρ / (M * 2 ^ (n + 1) : ℕ) ^ 2 :=
          (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j _ ↦ h n _)
      _ = 2 * ρ / (M * 2 ^ (n + 1) : ℕ) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul 2]
          have := hC0.trans_le hC
          field_simp
          ring
      _ ≤ 2 * ρ / 2 ^ (n + 1) := div_le_div_of_nonneg_left (by positivity) hC0 hC
      _ = _ := by rw [pow_succ]; field_simp
  have hsum : law r (⋃ n, S n) ≤ ENNReal.ofReal (2 * ρ) := by
    calc law r (⋃ n, S n) ≤ ∑' n, law r (S n) := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (2 * ρ / 2 / 2 ^ n) := by
          refine tsum_le_tsum fun n ↦ ?_
          rw [← ofReal_measureReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hS n)
      _ = ENNReal.ofReal (2 * ρ) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (summable_geometric_two' _),
            tsum_geometric_two']
  have hfail : (law r).real (⋃ n, S n) ≤ 2 * ρ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hsum
  have hcover : (Set.univ : Set (Sym2 ℤ → Bool)) ⊆
      {η | {y | Relation.ReflTransGen (Link η) x y}.Infinite} ∪ ⋃ n, S n := by
    intro η _
    by_cases hη : η ∈ ⋃ n, S n
    · exact Or.inr hη
    refine Or.inl (infinite_of_mem_big hM hc (mem_big_all_scales hM hc fun n j hj ↦ ?_))
    by_contra hbad
    exact hη (Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion (x := j) (mem_range.mpr (by omega)) hbad⟩)
  have h1 := (measureReal_mono (μ := law r) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

/-- The criterion for the combined product law, whose diagonal bits are the sites. -/
theorem exists_infinite_link {a : ℝ} (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ pstar D : ℝ, pstar < 1 ∧ ∀ r : Sym2 ℤ → Set.Icc (0 : ℝ) 1,
      (∀ x, pstar ≤ r s(x, x)) →
      (∀ x y : ℤ, |x - y| = 1 → 1 - Real.exp (-D) ≤ r s(x, y)) →
      (∀ x y : ℤ, 2 ≤ |x - y| → 1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ r s(x, y)) →
      ∀ x, 1 - ε ≤ (law r).real {η | {y | Relation.ReflTransGen (Link η) x y}.Infinite} := by
  have ha0 : 0 < a := by linarith
  set θ : ℝ := max (7 / 8) ((1 + 1 / a) / 2) with hθ
  have hinv : 1 / a < 1 := by rw [div_lt_one ha0]; exact ha
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hθ2 : 7 / 8 ≤ θ := le_max_left _ _
  have hα : 1 < a * θ ^ 2 := by
    have h1 : (1 + 1 / a) / 2 ≤ θ := le_max_right _ _
    have h2 : 0 < 1 / a := by positivity
    have h3 : ((1 + 1 / a) / 2) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : 1 / a < ((1 + 1 / a) / 2) ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hinv)]
    have h5 : a * (1 / a) = 1 := by field_simp
    nlinarith [mul_lt_mul_of_pos_left (h4.trans_le h3) ha0]
  obtain ⟨m, hm⟩ := exists_endWeight_tail hα (δ := 1 / 16) (by norm_num)
  set s₀ := m + 1
  obtain ⟨N, hN⟩ := exists_nat_ge ((s₀ : ℝ) / (1 - θ))
  set M := N + s₀ + 1
  have hθ' : 0 < 1 - θ := by linarith
  have hM0 : (0 : ℝ) < M := by positivity
  have hcM : (s₀ : ℝ) / M ≤ 1 - θ := by
    rw [div_le_iff₀ hθ'] at hN
    rw [div_le_iff₀ hM0]
    have : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
    nlinarith
  set ρ := min (1 / 32) (ε / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ1 : ρ ≤ 1 / 32 := min_le_left _ _
  have hρ2 : ρ ≤ ε / 2 := min_le_right _ _
  refine ⟨1 - ρ / (16 * M ^ 2), -Real.log (ρ / (8 * M ^ 2)), by
    have : 0 < ρ / (16 * M ^ 2) := by positivity
    linarith, fun r hp hq hr x ↦ ?_⟩
  have h0 (x : ℤ) : (law r).real {η | ¬ Good η (block x 1) 2} ≤ ρ / (2 * M) ^ 2 := by
    refine (two_sites_fail r x).trans ?_
    have h1 := hp x
    have h2 := hp (x + 1)
    have h3 := hq x (x + 1) (by simp)
    rw [neg_neg, Real.exp_log (by positivity)] at h3
    have h4 : ρ / (2 * M) ^ 2 = ρ / (16 * M ^ 2) + ρ / (16 * M ^ 2) + ρ / (8 * M ^ 2) := by
      field_simp; norm_num
    rw [h4]
    linarith
  have hfail := fail_le r ha0.le hr (by linarith : 0 < a * θ ^ 2) (s₀ := s₀) (M := M) (by omega)
    (by omega) (by linarith)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) ha0.le) hρ.le hρ1
    (fun s hs ↦ hm s fun k hk ↦ by have := hs k hk; omega) h0
  have := infinite_probability r (by omega) (by linarith) hρ.le hfail x
  linarith

end StatMech.SiteBond
