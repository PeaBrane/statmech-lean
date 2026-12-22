module

public import StatMech.Potts.Cubic.Torus

/-!
# Counting leaf sites near a leaf site

Leaves whose indices first agree after division by `2 ^ (j + 1)` are at distance at least
`n * (3 / 2) ^ j`. So a ball of radius `D < n` around a leaf site meets one leaf, and a ball of
radius `D ≥ n` contains at most `2 * D ^ 2 / n` leaf sites, because `2 ≤ (3 / 2) ^ 2`.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic

theorem Energy.exists_split {a b J : ℕ} (h : a / 2 ^ J ≠ b / 2 ^ J) :
    ∃ j, J ≤ j ∧ a / 2 ^ (j + 1) = b / 2 ^ (j + 1) ∧ a / 2 ^ j ≠ b / 2 ^ j := by
  have hex : ∃ m, a / 2 ^ (J + m) = b / 2 ^ (J + m) := by
    refine ⟨a + b, ?_⟩
    have h2 : a + b < 2 ^ (J + (a + b)) :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  have hpos : Nat.find hex ≠ 0 := fun h0 ↦ h (by simpa [h0] using Nat.find_spec hex)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨J + m, by omega, ?_, Nat.find_min hex (by omega)⟩
  have := Nat.find_spec hex
  rwa [hm, Nat.succ_eq_add_one, ← add_assoc] at this

theorem Energy.card_block_le (K J m : ℕ) : #{b : Fin K | b.val / 2 ^ J = m} ≤ 2 ^ J := by
  have hp : 0 < 2 ^ J := by positivity
  calc #{b : Fin K | b.val / 2 ^ J = m} ≤ #(Ico (m * 2 ^ J) (m * 2 ^ J + 2 ^ J)) := by
        refine card_le_card_of_injOn (fun b ↦ b.val) (fun b hb ↦ ?_)
          fun _ _ _ _ h ↦ Fin.val_injective h
        have hb' : b.val / 2 ^ J = m := by simpa using hb
        subst hb'
        have := Nat.div_add_mod b.val (2 ^ J)
        have := Nat.mod_lt b.val hp
        have := mul_comm (2 ^ J) (b.val / 2 ^ J)
        simp only [coe_Ico, Set.mem_Ico]
        omega
    _ = 2 ^ J := by simp

variable {d N : ℕ}

theorem Energy.torusDist_self (x : Torus d N) : torusDist x x = 0 := by simp [torusDist]

variable [NeZero N] {n k : ℕ} (Γ : Leaves d N n k)

theorem Energy.mem_sites {x : Torus d N} : x ∈ Γ.sites ↔ ∃ a i, Γ.site a i = x := by
  simp [Leaves.sites]

/-- The leaves are disjoint and self-avoiding, so they have `n * 2 ^ k` sites. -/
theorem Leaves.card_sites (hn : 0 < n) : #Γ.sites = n * 2 ^ k := by
  have hinj : Function.Injective fun e : Fin (2 ^ k) × Fin n ↦ Γ.site e.1 e.2 := by
    rintro ⟨a, i⟩ ⟨b, i'⟩ h
    simp only at h
    by_cases hab : a = b
    · subst hab
      rw [Γ.inj a h]
    obtain ⟨j, -, h1, h2⟩ := Energy.exists_split (a := a.val) (b := b.val) (J := 0)
      (by simpa using fun h ↦ hab (Fin.val_injective h))
    have hfar := Γ.far a b j h1 h2 i i'
    rw [h, Energy.torusDist_self, Nat.cast_zero] at hfar
    have : (0 : ℝ) < n * (3 / 2) ^ j := by positivity
    linarith
  rw [Leaves.sites, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

theorem Energy.card_near_le {J D : ℕ} (h : ∀ j, J ≤ j → (D : ℝ) < n * (3 / 2) ^ j)
    {x : Torus d N} (hx : x ∈ Γ.sites) :
    #{y ∈ Γ.sites | torusDist x y ≤ D} ≤ n * 2 ^ J := by
  obtain ⟨a, i, rfl⟩ := (Energy.mem_sites Γ).mp hx
  calc #{y ∈ Γ.sites | torusDist (Γ.site a i) y ≤ D}
      ≤ #((({b : Fin (2 ^ k) | b.val / 2 ^ J = a.val / 2 ^ J} : Finset _) ×ˢ
          (univ : Finset (Fin n))).image fun e ↦ Γ.site e.1 e.2) := by
        refine card_le_card fun y hy ↦ ?_
        obtain ⟨hy, hD⟩ := mem_filter.mp hy
        obtain ⟨b, i', rfl⟩ := (Energy.mem_sites Γ).mp hy
        refine mem_image.mpr ⟨(b, i'), ?_, rfl⟩
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
        by_contra hne
        obtain ⟨j, hj, h1, h2⟩ := Energy.exists_split (Ne.symm hne)
        have h3 := Γ.far a b j h1 h2 i i'
        have h4 : (torusDist (Γ.site a i) (Γ.site b i') : ℝ) ≤ D := by exact_mod_cast hD
        linarith [h j hj]
    _ ≤ 2 ^ J * n := by
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Energy.card_block_le _ _ _)
    _ = n * 2 ^ J := mul_comm _ _

/-- A ball of radius below the leaf length around a leaf site meets only its own leaf. -/
theorem Energy.card_near_le_length {D : ℕ} (hD : D < n) {x : Torus d N} (hx : x ∈ Γ.sites) :
    #{y ∈ Γ.sites | torusDist x y ≤ D} ≤ n := by
  refine (Energy.card_near_le Γ (J := 0) (fun j _ ↦ ?_) hx).trans_eq (by simp)
  have h1 : (1 : ℝ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
  have h2 : (D : ℝ) < n := by exact_mod_cast hD
  nlinarith

/-- A ball of radius `D` at least the leaf length contains at most `2 * D ^ 2 / n` leaf sites. -/
theorem Energy.card_near_le_sq {D : ℕ} (hn : 0 < n) (hD : n ≤ D) {x : Torus d N}
    (hx : x ∈ Γ.sites) :
    (#{y ∈ Γ.sites | torusDist x y ≤ D} : ℝ) ≤ 2 * (D : ℝ) ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ J : ℕ, (D : ℝ) < n * (3 / 2) ^ J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((D : ℝ) / n) (show (1 : ℝ) < 3 / 2 by norm_num)
    exact ⟨J, by rwa [div_lt_iff₀' hn'] at hJ⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    have h := Nat.find_spec hex
    rw [h0, pow_zero, mul_one] at h
    exact absurd (by exact_mod_cast h) (not_lt.mpr hD)
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlow : n * (3 / 2 : ℝ) ^ J ≤ D := not_lt.mp (Nat.find_min hex (by omega))
  have hcard := Energy.card_near_le Γ (J := J + 1) (D := D) (fun j hj ↦ ?_) hx
  · calc (#{y ∈ Γ.sites | torusDist x y ≤ D} : ℝ) ≤ n * 2 ^ (J + 1) := by exact_mod_cast hcard
      _ ≤ 2 * (n * (3 / 2 : ℝ) ^ J) ^ 2 / n := by
          rw [le_div_iff₀ hn', pow_succ, mul_pow, ← pow_mul, mul_comm J 2, pow_mul]
          have : (2 : ℝ) ^ J ≤ ((3 / 2 : ℝ) ^ 2) ^ J := by gcongr; norm_num
          nlinarith [mul_pos hn' hn']
      _ ≤ 2 * (D : ℝ) ^ 2 / n := by gcongr
  · have h := Nat.find_spec hex
    rw [hJ] at h
    refine h.trans_le ?_
    gcongr
    norm_num

end StatMech.Cubic
