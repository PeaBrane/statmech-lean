module

public import StatMech.Potts.Cubic.Sparse.Family
public import StatMech.Potts.Cubic.Sparse.Green
public import StatMech.Potts.Cubic.Sparse.Pin

/-!
# Green energy of a family of separated leaves

A leaf site sees the other sites of its own leaf, and at most `2 ^ j` leaves that split from it at
height `j + 1`. So the Green energy per site is at most the row sum over one leaf plus
`n * 2 ^ j` times the largest Green function at distance `D j`, summed over `j`.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Sparse

variable {d N n k : ℕ} [NeZero N] {D : ℕ → ℕ}

/-- All sites of a family. -/
def sites (s : Fin (2 ^ k) → Fin n → Torus d N) : Finset (Torus d N) :=
  univ.image fun e : Fin (2 ^ k) × Fin n ↦ s e.1 e.2

omit [NeZero N] in
theorem sites_injective {s : Fin (2 ^ k) → Fin n → Torus d N}
    (hs : ∀ a, Function.Injective (s a)) (hD : ∀ j, 0 < D j) (hsep : Apart D s) :
    Function.Injective fun e : Fin (2 ^ k) × Fin n ↦ s e.1 e.2 := by
  rintro ⟨a, i⟩ ⟨b, i'⟩ h
  simp only at h
  by_cases hab : a = b
  · subst hab
    rw [hs a h]
  obtain ⟨j, -, h1, h2⟩ := Energy.exists_split (a := a.val) (b := b.val) (J := 0)
    (by simpa using fun h ↦ hab (Fin.val_injective h))
  have hfar := hsep a b j h1 h2 i i'
  rw [h, Energy.torusDist_self] at hfar
  exact absurd (hD j) (by omega)

omit [NeZero N] in
theorem card_sites {s : Fin (2 ^ k) → Fin n → Torus d N}
    (hs : ∀ a, Function.Injective (s a)) (hD : ∀ j, 0 < D j) (hsep : Apart D s) :
    #(sites s) = n * 2 ^ k := by
  rw [sites, card_image_of_injective _ (sites_injective hs hD hsep), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- At most `2 ^ j` leaves split from a given leaf at height `j + 1`. -/
theorem card_split_le (K j a : ℕ) :
    #{b : Fin K | a / 2 ^ (j + 1) = b.val / 2 ^ (j + 1) ∧ a / 2 ^ j ≠ b.val / 2 ^ j} ≤ 2 ^ j := by
  refine (card_le_card fun b hb ↦ ?_).trans
    (Energy.card_block_le K j (2 * (a / 2 ^ (j + 1)) + 1 - a / 2 ^ j % 2))
  obtain ⟨h1, h2⟩ := (mem_filter.mp hb).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [pow_succ, ← Nat.div_div_eq_div_mul] at h1 ⊢
  omega

/-- The truncated Green energy of a set is a sum of visits. -/
theorem green_ind (hd : 0 < d) (K : ℕ) (A : Finset (Torus d N)) :
    green K (Energy.ind A) = ∑ x ∈ A, ∑ y ∈ A, visits K x y := by
  have h (j : ℕ) : dot (Energy.ind A) (avg^[j] (Energy.ind A)) =
      ∑ x ∈ A, ∑ y ∈ A, kernel j x y := by
    rw [dot_ind]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [avg_iterate hd]
    simp [Energy.ind]
  simp only [green, h, visits]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_comm

theorem visits_nonneg (K : ℕ) (x y : Torus d N) : 0 ≤ visits K x y :=
  sum_nonneg fun j _ ↦ kernel_nonneg j x y

/-- **Row sums.** The Green energy of a family from bounds on the diagonal, on the other sites of
a leaf, and at each separation. -/
theorem green_family_le (hd : 0 < d) {s : Fin (2 ^ k) → Fin n → Torus d N}
    (hs : ∀ a, Function.Injective (s a)) (hD : ∀ j, 0 < D j) (hsep : Apart D s) (K : ℕ)
    {ρ₀ ρ Ψ : ℝ} {ψ : ℕ → ℝ} (h0 : ∀ x : Torus d N, visits K x x ≤ ρ₀)
    (h1 : ∀ x y : Torus d N, x ≠ y → visits K x y ≤ ρ)
    (hψ : ∀ j, ∀ x y : Torus d N, D j ≤ torusDist x y → visits K x y ≤ ψ j)
    (hψ0 : ∀ j, 0 ≤ ψ j) (hΨ : ∀ k, ∑ j ∈ range k, 2 ^ j * ψ j ≤ Ψ) :
    green K (Energy.ind (sites s)) ≤ (ρ₀ + (n - 1) * ρ + n * Ψ) * #(sites s) := by
  have hinj := sites_injective hs hD hsep
  rw [green_ind hd, mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
  obtain ⟨⟨a, i⟩, -, rfl⟩ := mem_image.mp hx
  simp only
  rw [sites, sum_image hinj.injOn, Fintype.sum_prod_type]
  simp only
  rw [← add_sum_erase _ _ (mem_univ a)]
  refine add_le_add ?_ ?_
  · rw [← add_sum_erase _ _ (mem_univ i)]
    refine add_le_add (h0 _) ?_
    refine (sum_le_card_nsmul _ _ ρ fun i' hi' ↦
      h1 _ _ fun e ↦ (mem_erase.mp hi').1 (hs a e).symm).trans (le_of_eq ?_)
    have hn : 0 < n := i.pos
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hn, Nat.cast_one]
  · let f : Fin (2 ^ k) → ℝ := fun b ↦ ∑ i', visits K (s a i) (s b i')
    have hf (b) : 0 ≤ f b := sum_nonneg fun i' _ ↦ visits_nonneg K _ _
    let P : ℕ → Fin (2 ^ k) → Prop := fun j b ↦
      a.val / 2 ^ (j + 1) = b.val / 2 ^ (j + 1) ∧ a.val / 2 ^ j ≠ b.val / 2 ^ j
    calc ∑ b ∈ univ.erase a, f b ≤ ∑ b ∈ univ.erase a, ∑ j ∈ range k, if P j b then f b else 0 := by
          refine sum_le_sum fun b hb ↦ ?_
          have hab := (mem_erase.mp hb).1
          obtain ⟨j, -, h3, h4⟩ := Energy.exists_split (a := a.val) (b := b.val) (J := 0)
            (by simpa using fun h ↦ hab (Fin.val_injective h).symm)
          have hj : j < k := by
            by_contra! hj
            have hp : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
            exact h4 (by
              rw [Nat.div_eq_of_lt (a.2.trans_le hp), Nat.div_eq_of_lt (b.2.trans_le hp)])
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j ↦ if P j b then f b else 0)
            (fun j _ ↦ ?_) (mem_range.mpr hj))
          · exact (ite_eq_left (c := P j b) ⟨h3, h4⟩).symm
          · split_ifs
            · exact hf b
            · exact le_rfl
      _ ≤ ∑ b, ∑ j ∈ range k, if P j b then f b else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ ↦ sum_nonneg fun j _ ↦ by
            split_ifs
            · exact hf b
            · exact le_rfl
      _ = ∑ j ∈ range k, ∑ b with P j b, f b := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ ↦ (sum_filter _ _).symm
      _ ≤ ∑ j ∈ range k, 2 ^ j * (n * ψ j) := by
          refine sum_le_sum fun j _ ↦ ?_
          refine (sum_le_card_nsmul _ _ (n * ψ j) fun b hb ↦ ?_).trans ?_
          · obtain ⟨h3, h4⟩ := (mem_filter.mp hb).2
            refine (sum_le_card_nsmul _ _ (ψ j) fun i' _ ↦
              hψ j _ _ (hsep a b j h3 h4 i i')).trans (le_of_eq ?_)
            rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
          · rw [nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg n) (hψ0 j))
            exact_mod_cast card_split_le (2 ^ k) j a.val
      _ = n * ∑ j ∈ range k, 2 ^ j * ψ j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ n * Ψ := mul_le_mul_of_nonneg_left (hΨ k) (Nat.cast_nonneg n)

end StatMech.Cubic.Sparse
