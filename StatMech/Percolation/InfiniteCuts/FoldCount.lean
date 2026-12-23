module

public import StatMech.Percolation.CutCount
public import StatMech.Percolation.InfiniteCuts.FoldGraph
public import StatMech.Percolation.InfiniteCuts.FoldTrees

/-!
# Counting the sides of a cut in a cube

Fix the part of a set in the outer layer of a cube. The number of sets with `m` boundary edges, each
point joined to the outer layer on its side, is at most `2^ℓ exp (κ_d m)`, where `ℓ` is the number
of boundary edges in the outer layer. For the proof one such set is chosen in each cell of a large
cube. The choices are counted by spanning trees of the large cube.
-/

@[expose] public section
noncomputable section
open Finset hiding fold
open Filter SimpleGraph Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount
namespace FoldCount
open CutTrees CutGlue CutSum FoldMap FoldGraph FoldTrees

variable {d n k m : ℕ} {B : Set (Fin d → ℤ)}

theorem finite_sides (d n : ℕ) (B : Set (Fin d → ℤ)) (m : ℕ) : (sides d n B m).Finite :=
  (finite_cube d n).powerset.subset fun _ h ↦ h.1

theorem zero_mem_cube (hn : 0 < n) : (0 : Fin d → ℤ) ∈ cube d n :=
  fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hn⟩

/-- A choice of one set for each cell of the large cube, as a function on all cells. -/
def extend (k : ℕ) (a : cube d k → Set (Fin d → ℤ)) (c : Fin d → ℤ) : Set (Fin d → ℤ) :=
  open Classical in if h : c ∈ cube d k then a ⟨c, h⟩ else ∅

theorem extend_mem {a : cube d k → Set (Fin d → ℤ)} (ha : ∀ c, a c ∈ sides d n B m) :
    ∀ c ∈ cube d k, extend k a c ∈ sides d n B m := by
  intro c hc
  rw [extend, dite_eq_left hc]
  exact ha _

/-- The glued set in the large cube determines the choice. -/
theorem extend_injective (hn : 0 < n) {a b : cube d k → Set (Fin d → ℤ)}
    (ha : ∀ c, a c ∈ sides d n B m) (hb : ∀ c, b c ∈ sides d n B m)
    (h : ∀ x ∈ cube d (k * n), x ∈ glue n (extend k a) ↔ x ∈ glue n (extend k b)) : a = b := by
  ext ⟨c, hc⟩ y
  have key (hy : y ∈ cube d n) : y ∈ a ⟨c, hc⟩ ↔ y ∈ b ⟨c, hc⟩ := by
    have h' := h _ (unfold_mem_cube hn hc hy)
    rwa [unfold_mem_glue hy, unfold_mem_glue hy, extend, extend, dite_eq_left hc,
      dite_eq_left hc] at h'
  exact ⟨fun h ↦ (key ((ha _).1 h)).mp h, fun h ↦ (key ((hb _).1 h)).mpr h⟩

/-- **One set in each cell of a large cube.** -/
theorem pow_mul_exp_le (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (h : TreeBound d κ) (hn : 0 < n)
    (hk : 0 < k) (B : Set (Fin d → ℤ)) (m : ℕ) :
    ((sides d n B m).ncard : ℝ) ^ k ^ d *
        exp (κ * (cycles (grid d) (cube d (k * n)) - k ^ d * m)) ≤
      treeCount ((grid d).induce (cube d (k * n))) *
        (2 ^ (split (shell d n) B).ncard) ^ k ^ d := by
  classical
  have := (finite_cube d k).fintype
  have hS := finite_sides d n B m
  have hR : (rim n k B).Finite := finite_spread fun _ _ ↦ finite_split (shell_subset d n) _
  have hRc : (rim n k B).ncard ≤ k ^ d * (split (shell d n) B).ncard :=
    ncard_spread_le (fun _ _ ↦ finite_split (shell_subset d n) _) fun _ _ ↦ le_rfl
  let I : Finset (cube d k → Set (Fin d → ℤ)) := Fintype.piFinset fun _ ↦ hS.toFinset
  have hI {a : cube d k → Set (Fin d → ℤ)} (ha : a ∈ I) (c) : a c ∈ sides d n B m :=
    hS.mem_toFinset.mp (Fintype.mem_piFinset.mp ha c)
  have hIc : #I = (sides d n B m).ncard ^ k ^ d := by
    rw [Fintype.card_piFinset, prod_const, card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ncard_cube, ← Set.ncard_eq_toFinset_card _ hS]
  have h0 : (0 : Fin d → ℤ) ∈ shell d n :=
    ⟨zero_mem_cube hn, ⟨0, by omega⟩, Or.inl rfl⟩
  have hcorner {a : cube d k → Set (Fin d → ℤ)} (ha : a ∈ I) :
      (0 : Fin d → ℤ) ∈ glue n (extend k a) ↔ (0 : Fin d → ℤ) ∈ B := by
    have h1 : cell n (0 : Fin d → ℤ) = 0 := by
      ext i
      simp [cell]
    rw [glue, Set.mem_ofPred_eq, fold_zero, h1]
    exact mem_iff_of_shell (extend_mem (hI ha)) (zero_mem_cube hk) h0
  have h1 := sum_trees_le (G := grid d) (finite_cube d (k * n))
    (zero_mem_cube (Nat.mul_pos hk hn)) I
    (fun a ↦ graph n k B (extend k a)) (fun a ↦ glue n (extend k a)) hR.toFinset
    (fun a _ ↦ graph_le _ _ _ _)
    (fun a _ x y hxy hs ↦ hR.mem_toFinset.mpr (hxy.2.resolve_left hs))
    (fun a ha b hb ↦ (hcorner ha).trans (hcorner hb).symm)
    (fun a ha b hb hab ↦ extend_injective hn (hI ha) (hI hb) hab)
  rw [← Set.ncard_eq_toFinset_card _ hR, ncard_trees] at h1
  have h2 : ∀ a ∈ I, exp (κ * (cycles (grid d) (cube d (k * n)) - k ^ d * m)) ≤
      ((trees (graph n k B (extend k a)) (cube d (k * n))).ncard : ℝ) := fun a ha ↦
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cycles_le hn (extend_mem (hI ha))) hκ)).trans
      (exp_cycles_le h (graph_le _ _ _ _) (finite_cube _ _)
        (graph_connected hd hn hk (extend_mem (hI ha))))
  have h3 := card_nsmul_le_sum _ _ _ h2
  rw [nsmul_eq_mul, hIc, Nat.cast_pow] at h3
  refine h3.trans ?_
  calc _ ≤ ((treeCount ((grid d).induce (cube d (k * n))) * 2 ^ (rim n k B).ncard : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ treeCount ((grid d).induce (cube d (k * n))) *
          2 ^ (k ^ d * (split (shell d n) B).ncard) := by
        push_cast
        gcongr
        exact one_le_two
    _ = _ := by rw [mul_comm (k ^ d), pow_mul]

end FoldCount

open CutSum FoldCount

/-- **Counting the sides of a cut in a cube.** Fix the part `B` of a set `A` in the outer layer of a
cube. At most `2^ℓ exp (κ_d m)` sets `A` have `m` boundary edges in the cube and the property that
each point of the cube is joined to the outer layer on its side of `A`. Here `ℓ` is the number of
boundary edges in the outer layer. -/
theorem ncard_sides_le (hd : 2 ≤ d) {n : ℕ} (hn : 0 < n) (B : Set (Fin d → ℤ)) (m : ℕ) :
    ((sides d n B m).ncard : ℝ) ≤ 2 ^ (split (shell d n) B).ncard * exp (slope d * m) := by
  have hcube : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (treeCount ((grid d).induce (cube d n)) : ℝ) ≤
      exp ((slope d * (d - 1) + ε) * (n : ℝ) ^ d) := fun _ hε ↦ treeCount_cube_le hd hε
  have hκ := nonneg_of_treeBound hd (treeBound_slope hd) hcube
  set N : ℝ := ((sides d n B m).ncard : ℝ) with hN
  set L : ℝ := 2 ^ (split (shell d n) B).ncard with hL
  have hL0 : 0 < L := by positivity
  have h := le_of_powers (κ := slope d) (W := N * exp (-(slope d * m)) / L * (n : ℝ) ^ d) hn _
    hcube fun k hk ↦ ?_
  · have hn' : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    have h1 := (mul_le_iff_le_one_left hn').mp h
    rw [div_le_one hL0, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h1
    exact h1
  · have h1 := pow_mul_exp_le hd hκ (treeBound_slope hd) hn hk B m
    have h2 := cycles_cube_ge d (Nat.mul_pos hk hn)
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h2 ((k : ℝ) ^ d * m)) hκ)) ?_)) h1
    · rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    · positivity

end StatMech.CutCount
