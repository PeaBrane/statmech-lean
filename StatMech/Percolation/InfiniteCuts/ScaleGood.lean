module

public import StatMech.Percolation.InfiniteCuts.ScaleExit
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Good scales of an infinite cut

Let `m n` and `ℓ n` be the numbers of split edges in the cube of side `2 n + 1` around the origin
and in its outer layer. For an infinite cut `n ≤ 2 m n` for large `n`, and `n ℓ n ≤ (d + 1) m n` for
infinitely many `n`. Otherwise `m n` would grow at least like `n ^ (d + 1)`, but there are only
`O (n ^ d)` edges.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph Filter
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount.ScaleGood
open ScaleSplit ScaleExit

variable {d : ℕ} {A : Set (Fin d → ℤ)}

/-! ### Two sequences -/

theorem mul_pow_le {D n m m' l : ℕ} (hrec : m + l ≤ m') (h : (D + 1) * m' ≤ (n + 1) * l) :
    (m : ℝ) * ((n : ℝ) + 1) ^ (D + 1) ≤ m' * (n : ℝ) ^ (D + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : (m : ℝ) + l ≤ m' := by exact_mod_cast hrec
  have h2 : ((D : ℝ) + 1) * m' ≤ (n + 1) * l := by exact_mod_cast h
  have h3 : 1 + ((D + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) + 1))) ≤ (1 + -(1 / ((n : ℝ) + 1))) ^ (D + 1) :=
    one_add_mul_le_pow (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith) _
  have h4 : 1 + -(1 / ((n : ℝ) + 1)) = n / (n + 1) := by
    field_simp
    ring
  have h5 : (m : ℝ) ≤ m' * (1 + ((D + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) + 1)))) := by
    have h6 : (m' : ℝ) * (1 + ((D + 1 : ℕ) : ℝ) * (-(1 / ((n : ℝ) + 1)))) =
        m' - (D + 1) * m' / (n + 1) := by
      push_cast
      ring
    have h7 : ((D : ℝ) + 1) * m' / (n + 1) ≤ l := by
      rw [div_le_iff₀ hn]
      linarith
    rw [h6]
    linarith
  rw [h4, div_pow] at h3
  calc (m : ℝ) * ((n : ℝ) + 1) ^ (D + 1)
      ≤ m' * ((n : ℝ) ^ (D + 1) / ((n : ℝ) + 1) ^ (D + 1)) * ((n : ℝ) + 1) ^ (D + 1) := by
        gcongr
        exact h5.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    _ = m' * (n : ℝ) ^ (D + 1) := by
        field_simp

/-- If `m` grows by at least `ℓ ≥ 1` in each step and is at most of order `n ^ D`, then `ℓ n` is at
most `(D + 1) m n / n` for infinitely many `n`. -/
theorem frequently_small {m l : ℕ → ℕ} {D C : ℕ} (hrec : ∀ n, m n + l (n + 1) ≤ m (n + 1))
    (hl : ∀ᶠ n in atTop, 1 ≤ l n) (hm : ∀ n, m n ≤ C * (2 * n + 1) ^ D) :
    ∃ᶠ n in atTop, n ≤ 2 * m n ∧ n * l n ≤ (D + 1) * m n := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp hl
  have h1 (k : ℕ) : k ≤ m (j + k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := hrec (j + k)
      have := hj (j + k + 1) (by omega)
      rw [← add_assoc]
      omega
  have h2 {n : ℕ} (hn : 2 * j ≤ n) : n ≤ 2 * m n := by
    have := h1 (n - j)
    rw [Nat.add_sub_cancel' (by omega)] at this
    omega
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  set n₀ := max N (2 * j + 1) with hn₀
  have h3 {n : ℕ} (hn : n₀ ≤ n) : (D + 1) * m n ≤ n * l n := by
    have h := hN n (le_trans (le_max_left _ _) hn)
    have h' := h2 (n := n) (by omega)
    by_contra hc
    exact h ⟨h', by omega⟩
  have h4 : ∀ n ≥ n₀, (m n₀ : ℝ) * (n : ℝ) ^ (D + 1) ≤ m n * (n₀ : ℝ) ^ (D + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h5 := mul_pow_le (hrec n) (h3 (n := n + 1) (by omega))
      have h6 : (0 : ℝ) < (n : ℝ) ^ (D + 1) := by
        have : 0 < n := by omega
        positivity
      refine le_of_mul_le_mul_right ?_ h6
      push_cast
      calc (m n₀ : ℝ) * ((n : ℝ) + 1) ^ (D + 1) * (n : ℝ) ^ (D + 1)
          = m n₀ * (n : ℝ) ^ (D + 1) * ((n : ℝ) + 1) ^ (D + 1) := by ring
        _ ≤ m n * (n₀ : ℝ) ^ (D + 1) * ((n : ℝ) + 1) ^ (D + 1) := by gcongr
        _ = m n * ((n : ℝ) + 1) ^ (D + 1) * (n₀ : ℝ) ^ (D + 1) := by ring
        _ ≤ m (n + 1) * (n : ℝ) ^ (D + 1) * (n₀ : ℝ) ^ (D + 1) := by gcongr
        _ = m (n + 1) * (n₀ : ℝ) ^ (D + 1) * (n : ℝ) ^ (D + 1) := by ring
  have h5 : ∀ n ≥ n₀, (n : ℝ) ≤ C * 3 ^ D * (n₀ : ℝ) ^ (D + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have h6 : (0 : ℝ) < (n : ℝ) ^ D := by positivity
    have h7 : (1 : ℝ) ≤ m n₀ := by
      have := h2 (n := n₀) (by omega)
      exact_mod_cast (by omega : 1 ≤ m n₀)
    have h8 : (m n : ℝ) ≤ C * (3 * (n : ℝ)) ^ D := by
      have h9 : m n ≤ C * (3 * n) ^ D :=
        (hm n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      exact_mod_cast h9
    refine le_of_mul_le_mul_right ?_ h6
    calc (n : ℝ) * (n : ℝ) ^ D = 1 * (n : ℝ) ^ (D + 1) := by ring
      _ ≤ m n₀ * (n : ℝ) ^ (D + 1) := by gcongr
      _ ≤ m n * (n₀ : ℝ) ^ (D + 1) := h4 n hn
      _ ≤ C * (3 * (n : ℝ)) ^ D * (n₀ : ℝ) ^ (D + 1) := by gcongr
      _ = C * 3 ^ D * (n₀ : ℝ) ^ (D + 1) * (n : ℝ) ^ D := by ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) * 3 ^ D * (n₀ : ℝ) ^ (D + 1))
  have h6 := h5 (max n n₀) (le_max_right _ _)
  have h7 : (n : ℝ) ≤ (max n n₀ : ℕ) := by exact_mod_cast le_max_left _ _
  linarith

/-! ### Cubes -/

/-- The parts of a cut in the cube of side `2 n + 1` with at least `n / 2` split edges, of which at
most the fraction `(d + 1) / n` lies in the outer layer. -/
def good (d n : ℕ) : Set (Set (Fin d → ℤ)) :=
  {A | A ∈ sides d (2 * n + 1) (A ∩ shell d (2 * n + 1)) (split (cube d (2 * n + 1)) A).ncard ∧
    n ≤ 2 * (split (cube d (2 * n + 1)) A).ncard ∧
    n * (split (shell d (2 * n + 1)) A).ncard ≤ (d + 1) * (split (cube d (2 * n + 1)) A).ncard}

/-- A cube with its outer layer has the split edges of the next smaller cube and those of the
layer. -/
theorem ncard_split_add_le (A : Set (Fin d → ℤ)) (n : ℕ) :
    (split (cube d (2 * n + 1)) (slide n '' A)).ncard +
        (split (shell d (2 * (n + 1) + 1)) (slide (n + 1 : ℕ) '' A)).ncard ≤
      (split (cube d (2 * (n + 1) + 1)) (slide (n + 1 : ℕ) '' A)).ncard := by
  have hK {x : Fin d → ℤ} (hx : x ∈ slide 1 '' cube d (2 * n + 1)) (i : Fin d) :
      1 ≤ x i ∧ x i < 2 * n + 2 := by
    have := mem_slide.mp hx i
    push_cast at this
    omega
  rw [← ncard_split_image (slide 1) (cube d (2 * n + 1)), slide_slide, ← Nat.cast_succ,
    ← Set.ncard_union_eq _ (finite_split ((finite_cube d _).image _) _)
      (finite_split ((finite_cube d _).subset (shell_subset _ _)) _)]
  · refine Set.ncard_le_ncard (Set.union_subset (split_mono fun x hx i ↦ ?_)
      (split_mono (shell_subset _ _))) (finite_split (finite_cube d _) _)
    have := hK hx i
    push_cast
    omega
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, y, hy, -, rfl⟩ ⟨z, hz, w, hw, -, h⟩
    have hz' : z ∈ slide 1 '' cube d (2 * n + 1) := by
      rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [hx.1, hy.1]
    obtain ⟨-, i, hi⟩ := hz.1
    have := hK hz' i
    push_cast at hi
    omega

theorem eventually_mem_slide {x : Fin d → ℤ} (hx : x ∈ A) :
    ∀ᶠ n : ℕ in atTop, slide n x ∈ cube d (2 * n + 1) ∩ slide n '' A := by
  obtain ⟨r, hr⟩ := CutGrid.exists_bound {x}
  filter_upwards [eventually_ge_atTop r] with n hn
  refine ⟨fun i ↦ ?_, x, hx, rfl⟩
  have := abs_le.mp (hr x (Finset.mem_singleton_self x) i)
  rw [slide_apply]
  push_cast
  omega

/-- **Good scales.** For every infinite cut infinitely many cubes contain at least `n / 2` split
edges and only a fraction `(d + 1) / n` of them in the outer layer. -/
theorem frequently_good (hd : 2 ≤ d) (hA : ((grid d).induce A).Connected)
    (hAc : ((grid d).induce Aᶜ).Connected) (h : (boundary (grid d) A).Infinite) :
    ∃ᶠ n : ℕ in atTop, cube d (2 * n + 1) ∩ slide n '' A ∈ good d n := by
  obtain ⟨hi, hic⟩ := infinite_of_boundary h
  have hc (v : ℤ) := (CutPlace.connected_image (slide v) hA).preconnected
  have hcc (v : ℤ) : ((grid d).induce (slide v '' A)ᶜ).Preconnected := by
    rw [← Set.image_compl_eq (slide v).bijective]
    exact (CutPlace.connected_image (slide v) hAc).preconnected
  have hi' (v : ℤ) : (slide v '' A).Infinite := hi.image (slide v).injective.injOn
  have hic' (v : ℤ) : (slide v '' A)ᶜ.Infinite := by
    rw [← Set.image_compl_eq (slide v).bijective]
    exact hic.image (slide v).injective.injOn
  obtain ⟨⟨x, hx⟩⟩ := hA.nonempty
  obtain ⟨⟨y, hy⟩⟩ := hAc.nonempty
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ (split (shell d (2 * n + 1)) (slide n '' A)).ncard := by
    filter_upwards [eventually_mem_slide hx, eventually_mem_slide hy] with n h1 h2
    rw [Set.image_compl_eq (slide n).bijective] at h2
    exact (Set.ncard_pos (finite_split ((finite_cube d _).subset (shell_subset _ _)) _)).mpr
      (split_shell_nonempty hd (Nat.succ_pos _) (hc n) (hcc n) (hi' n) (hic' n) h1 h2)
  refine (frequently_small (D := d) (C := d) (ncard_split_add_le A) hl fun n ↦ ?_).mono
    fun n hn ↦ ?_
  · exact (Set.ncard_le_ncard (split_subset_inner _ _)
      (CutGlue.finite_inner _ (finite_cube d _))).trans (ncard_inner_cube_le d _)
  · refine ⟨inter_mem_sides (hc n) (hcc n) (hi' n) (hic' n) _, ?_⟩
    rwa [split_inter subset_rfl, split_inter (shell_subset _ _)]

end StatMech.CutCount.ScaleGood
