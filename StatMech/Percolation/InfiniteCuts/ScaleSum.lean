module

public import StatMech.Percolation.InfiniteCuts.ScaleGood
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The weight of the good sides in a cube

Let every set `A` in a cube with `m` split edges have the weight `exp (-(κ + c) m)`, where `κ` is
the constant in the counting bound for `sides`. The total weight of the good sets in the cube of
side `2 n + 1` is summable in `n`. As few of the split edges of a good set lie in the outer layer,
the sum over the part of the set in the outer layer costs less than the factor `exp (-c m)` gains.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount.ScaleSum
open ScaleSplit ScaleGood

variable {d n : ℕ}

/-- The weight of one split edge in the outer layer. -/
def edgeWeight (d : ℕ) (c : ℝ) (n : ℕ) : ℝ := 2 * exp (-(c / (2 * (d + 1)) * n))

/-- The bound for the total weight of the good sets. -/
def total (d : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  exp (-(c / 8 * n)) * (2 * (1 + edgeWeight d c n) ^ (d * (2 * n + 1) ^ d) *
    (1 - exp (-(c / 4)))⁻¹)

theorem edgeWeight_nonneg (d : ℕ) (c : ℝ) (n : ℕ) : 0 ≤ edgeWeight d c n := by
  unfold edgeWeight
  positivity

theorem finite_good (d n : ℕ) : (good d n).Finite :=
  (finite_cube d (2 * n + 1)).finite_subsets.subset fun _ hA ↦ hA.1.1

theorem finite_sides (d n : ℕ) (B : Set (Fin d → ℤ)) (m : ℕ) : (sides d n B m).Finite :=
  (finite_cube d n).finite_subsets.subset fun _ hA ↦ hA.1

/-- The weight of a good set with `m` split edges, `l` of them in the outer layer. -/
theorem weight_le {κ c : ℝ} (hc : 0 < c) {m l : ℕ} (h1 : n ≤ 2 * m) (h2 : n * l ≤ (d + 1) * m) :
    exp (-((κ + c) * m)) ≤ exp (-(c / 8 * n)) *
      (exp (-(κ * m)) * exp (-(c / (2 * (d + 1)) * n)) ^ l * exp (-(c / 4)) ^ m) := by
  have h1' : (n : ℝ) ≤ 2 * m := by exact_mod_cast h1
  have h2' : (n : ℝ) * l ≤ (d + 1) * m := by exact_mod_cast h2
  have h3 : c / (2 * (d + 1)) * (n * l) ≤ c / (2 * (d + 1)) * ((d + 1) * m) := by gcongr
  have h4 : c / (2 * ((d : ℝ) + 1)) * ((d + 1) * m) = c / 2 * m := by
    field_simp
  have h5 : c / 8 * n ≤ c / 8 * (2 * m) := by gcongr
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  rw [h4] at h3
  linarith

/-- **The total weight of the good sets.** -/
theorem sum_good_le (hd : 2 ≤ d) {κ : ℝ}
    (hcount : ∀ n : ℕ, 0 < n → ∀ (B : Set (Fin d → ℤ)) (m : ℕ),
      ((sides d n B m).ncard : ℝ) ≤ 2 ^ (split (shell d n) B).ncard * exp (κ * m))
    {c : ℝ} (hc : 0 < c) (n : ℕ) (F : Finset (Set (Fin d → ℤ))) (hF : ∀ A ∈ F, A ∈ good d n) :
    ∑ A ∈ F, exp (-((κ + c) * (split (cube d (2 * n + 1)) A).ncard)) ≤ total d c n := by
  classical
  set N := 2 * n + 1 with hN
  set m : Set (Fin d → ℤ) → ℕ := fun A ↦ (split (cube d N) A).ncard with hm
  set l : Set (Fin d → ℤ) → ℕ := fun B ↦ (split (shell d N) B).ncard with hl
  set q := exp (-(c / (2 * (d + 1)) * n)) with hq
  set p := exp (-(c / 4)) with hp
  have hp1 : p < 1 := exp_lt_one_iff.mpr (by linarith)
  have hp0 : 0 ≤ p := (exp_pos _).le
  set M := d * N ^ d with hM
  have hmM (A : Set (Fin d → ℤ)) : m A ≤ M :=
    (Set.ncard_le_ncard (split_subset_inner _ _) (CutGlue.finite_inner _ (finite_cube d _))).trans
      (ncard_inner_cube_le d _)
  have hinter (A : Set (Fin d → ℤ)) : l (A ∩ shell d N) = l A := by
    rw [hl, Set.inter_comm]
    exact congrArg _ (split_inter subset_rfl)
  have hfiber (B : Set (Fin d → ℤ)) (k : ℕ) :
      ∑ A ∈ F with (A ∩ shell d N, m A) = (B, k), exp (-((κ + c) * m A)) ≤
        exp (-(c / 8 * n)) * ((2 * q) ^ l B * p ^ k) := by
    have h1 : ∀ A ∈ F.filter (fun A ↦ (A ∩ shell d N, m A) = (B, k)),
        exp (-((κ + c) * m A)) ≤ exp (-(c / 8 * n)) * (exp (-(κ * k)) * q ^ l B * p ^ k) := by
      intro A hA
      obtain ⟨hAF, hAB⟩ := mem_filter.mp hA
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hAB
      obtain ⟨-, h2, h3⟩ := hF A hAF
      rw [hinter]
      exact weight_le hc h2 h3
    have h2 : (#(F.filter fun A ↦ (A ∩ shell d N, m A) = (B, k)) : ℝ) ≤
        2 ^ l B * exp (κ * k) := by
      refine le_trans ?_ (hcount N (by omega) B k)
      rw [Nat.cast_le, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun A hA ↦ ?_) (finite_sides d N B k)
      obtain ⟨hAF, hAB⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hAB
      exact (hF A hAF).1
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    have h3 : exp (κ * k) * exp (-(κ * k)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [mul_pow]
    linear_combination (2 ^ l B * exp (-(c / 8 * n)) * q ^ l B * p ^ k) * h3
  have hK := (finite_cube d N).subset (shell_subset d N)
  have hparts : ∑ B ∈ F.image (· ∩ shell d N), (2 * q) ^ l B ≤ 2 * (1 + 2 * q) ^ M := by
    refine sum_pow_split_le hK (shell_connected hd (by omega)) ?_ (by positivity) _ fun B hB ↦ ?_
    · refine le_trans (Set.ncard_le_ncard ?_ (CutGlue.finite_inner _ (finite_cube d N)))
        (ncard_inner_cube_le d N)
      exact fun e he ↦ ⟨he.1, fun v hv ↦ shell_subset d N (he.2 v hv)⟩
    · obtain ⟨A, -, rfl⟩ := mem_image.mp hB
      exact Set.inter_subset_right
  have hgeom : ∑ k ∈ range (M + 1), p ^ k ≤ (1 - p)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hp0 hp1]
    exact (summable_geometric_of_lt_one hp0 hp1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hp0 _
  have hmaps : ∀ A ∈ F, (A ∩ shell d N, m A) ∈ F.image (· ∩ shell d N) ×ˢ range (M + 1) :=
    fun A hA ↦ mem_product.mpr
      ⟨mem_image_of_mem _ hA, mem_range.mpr (Nat.lt_succ_of_le (hmM A))⟩
  calc ∑ A ∈ F, exp (-((κ + c) * m A))
      = ∑ x ∈ F.image (· ∩ shell d N) ×ˢ range (M + 1),
          ∑ A ∈ F with (A ∩ shell d N, m A) = x, exp (-((κ + c) * m A)) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ x ∈ F.image (· ∩ shell d N) ×ˢ range (M + 1),
          exp (-(c / 8 * n)) * ((2 * q) ^ l x.1 * p ^ x.2) :=
        sum_le_sum fun x _ ↦ hfiber x.1 x.2
    _ = exp (-(c / 8 * n)) *
          ((∑ B ∈ F.image (· ∩ shell d N), (2 * q) ^ l B) * ∑ k ∈ range (M + 1), p ^ k) := by
        rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ exp (-(c / 8 * n)) * (2 * (1 + 2 * q) ^ M * (1 - p)⁻¹) := by
        gcongr
    _ = total d c n := rfl

/-- The total weights are summable. -/
theorem summable_total (d : ℕ) {c : ℝ} (hc : 0 < c) : Summable (total d c) := by
  set a := c / (2 * ((d : ℝ) + 1)) with ha
  have ha0 : 0 < a := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * exp (-a * n)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d a ha0).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hlim' : Tendsto (fun n : ℕ ↦ 2 * d * 3 ^ d * ((n : ℝ) ^ d * exp (-a * n))) atTop (𝓝 0) := by
    simpa using hlim.const_mul (2 * (d : ℝ) * 3 ^ d)
  have hp : (0 : ℝ) < 1 - exp (-(c / 4)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hgeom : Summable fun n : ℕ ↦ exp (-(c / 8 * n)) := by
    have h := summable_geometric_of_lt_one (exp_pos (-(c / 8))).le
      (exp_lt_one_iff.mpr (by linarith))
    refine h.congr fun n ↦ ?_
    rw [← exp_nat_mul]
    congr 1
    ring
  refine (hgeom.mul_right (2 * exp 1 * (1 - exp (-(c / 4)))⁻¹)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hlim'.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n hn hn1
  have h0 := edgeWeight_nonneg d c n
  have h1 : (1 + edgeWeight d c n) ^ (d * (2 * n + 1) ^ d) ≤ exp 1 := by
    have h2 : 1 + edgeWeight d c n ≤ exp (edgeWeight d c n) := by
      linarith [add_one_le_exp (edgeWeight d c n)]
    refine (pow_le_pow_left₀ (by linarith) h2 _).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    refine le_trans ?_ hn
    have h3 : (2 * (n : ℝ) + 1) ^ d ≤ 3 ^ d * (n : ℝ) ^ d := by
      rw [← mul_pow]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      gcongr
      linarith
    have h4 : edgeWeight d c n = 2 * exp (-a * n) := by rw [edgeWeight, neg_mul]
    rw [h4]
    push_cast
    calc (d : ℝ) * (2 * (n : ℝ) + 1) ^ d * (2 * exp (-a * n))
        ≤ d * (3 ^ d * (n : ℝ) ^ d) * (2 * exp (-a * n)) := by gcongr
      _ = _ := by ring
  have h5 : 0 ≤ total d c n := by
    unfold total
    positivity
  rw [Real.norm_of_nonneg h5, total]
  gcongr

end StatMech.CutCount.ScaleSum
