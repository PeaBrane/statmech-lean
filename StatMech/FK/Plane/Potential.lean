module

public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Growth along a sequence of scales

Every scale `i` has a size `w i`, a sign, and a length `lam i`, all of them at most `C * B ^ i`.
Suppose that `lam` grows by the factor `A` at the scale `i` whenever `w i` is at most `A` times the
size of an earlier scale with the same sign. If `A` is large, then this is impossible
(`growth_false`). At the other scales one of the two maximal sizes grows by the factor `A`, so the
product of `lam` with the two maximal sizes grows by this factor at every scale.
-/

@[expose] public section
namespace StatMech.FKDomain

/-- The value `p` is one, or at most `A` times the size of an earlier scale with the sign `σ`. -/
def Dominated (A : ℕ) (w : ℕ → ℕ) (sg : ℕ → ℤ) (σ : ℤ) (i p : ℕ) : Prop :=
  p = 1 ∨ ∃ j < i, sg j = σ ∧ p ≤ A * w j

variable {A : ℕ} {w lam : ℕ → ℕ} {sg : ℕ → ℤ} {σ : ℤ} {i p : ℕ}

theorem Dominated.succ (h : Dominated A w sg σ i p) : Dominated A w sg σ (i + 1) p :=
  h.imp_right fun ⟨j, hj, h⟩ ↦ ⟨j, by omega, h⟩

/-- At a scale where the size is large, the bound grows by the factor `A`. -/
theorem Dominated.mul (h : Dominated A w sg σ i p) (hw : 1 ≤ w i) (hs : sg i = σ)
    (hbad : ∀ j < i, sg j = sg i → A * w j < w i) : Dominated A w sg σ (i + 1) (A * p) := by
  refine .inr ⟨i, by omega, hs, Nat.mul_le_mul_left A ?_⟩
  rcases h with rfl | ⟨j, hj, hj', hp⟩
  · exact hw
  · exact hp.trans (hbad j hj (hj'.trans hs.symm)).le

theorem Dominated.le {C B : ℕ} (h : Dominated A w sg σ i p) (hA : 1 ≤ A) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hw : ∀ j, w j ≤ C * B ^ j) : p ≤ A * (C * B ^ i) := by
  rcases h with rfl | ⟨j, hj, -, hp⟩
  · exact Nat.mul_pos hA (Nat.mul_pos hC (Nat.pow_pos hB))
  · exact hp.trans (Nat.mul_le_mul_left A ((hw j).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hB hj.le))))

/-- **Growth.** -/
theorem growth_false {C B : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hA : 2 * B ^ 3 ≤ A)
    (hsg : ∀ i, sg i = 1 ∨ sg i = -1) (hlam₀ : ∀ i, 1 ≤ lam i) (hmono : ∀ i, lam i ≤ lam (i + 1))
    (hw₀ : ∀ i, 1 ≤ w i) (hw : ∀ i, w i ≤ C * B ^ i) (hlam : ∀ i, lam i ≤ C * B ^ i)
    (hgood : ∀ i, ∀ j < i, sg j = sg i → w i ≤ A * w j → A * lam i ≤ lam (i + 1)) : False := by
  have hB₃ : 1 ≤ B ^ 3 := Nat.pow_pos hB
  have key : ∀ i, ∃ p p', A ^ i ≤ lam i * p * p' ∧ Dominated A w sg 1 i p ∧
      Dominated A w sg (-1) i p' := by
    intro i
    induction i with
    | zero => exact ⟨1, 1, by simpa using hlam₀ 0, .inl rfl, .inl rfl⟩
    | succ i ih =>
      obtain ⟨p, p', h, hp, hp'⟩ := ih
      have h₁ : A ^ (i + 1) ≤ A * (lam i * p * p') := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left A h
      by_cases hg : ∃ j < i, sg j = sg i ∧ w i ≤ A * w j
      · obtain ⟨j, hj, hj', hj''⟩ := hg
        refine ⟨p, p', h₁.trans ?_, hp.succ, hp'.succ⟩
        calc A * (lam i * p * p') = A * lam i * (p * p') := by ring
          _ ≤ lam (i + 1) * (p * p') := Nat.mul_le_mul_right _ (hgood i j hj hj' hj'')
          _ = _ := by ring
      · push Not at hg
        rcases hsg i with hs | hs
        · refine ⟨A * p, p', h₁.trans ?_, hp.mul (hw₀ i) hs hg, hp'.succ⟩
          calc A * (lam i * p * p') = lam i * (A * p * p') := by ring
            _ ≤ lam (i + 1) * (A * p * p') := Nat.mul_le_mul_right _ (hmono i)
            _ = _ := by ring
        · refine ⟨p, A * p', h₁.trans ?_, hp.succ, hp'.mul (hw₀ i) hs hg⟩
          calc A * (lam i * p * p') = lam i * (p * (A * p')) := by ring
            _ ≤ lam (i + 1) * (p * (A * p')) := Nat.mul_le_mul_right _ (hmono i)
            _ = _ := by ring
  have hA₁ : 1 ≤ A := by omega
  let i := C ^ 3 * A ^ 2
  obtain ⟨p, p', h, hp, hp'⟩ := key i
  have h₁ : (2 * B ^ 3) ^ i ≤ (C ^ 3 * A ^ 2) * (B ^ 3) ^ i := by
    calc _ ≤ A ^ i := Nat.pow_le_pow_left hA i
      _ ≤ _ := h
      _ ≤ (C * B ^ i) * (A * (C * B ^ i)) * (A * (C * B ^ i)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (hlam i) (hp.le hA₁ hC hB hw)) (hp'.le hA₁ hC hB hw)
      _ = _ := by ring
  rw [mul_pow] at h₁
  exact absurd (Nat.le_of_mul_le_mul_right h₁ (Nat.pow_pos hB₃)) (not_le.mpr Nat.lt_two_pow_self)

end StatMech.FKDomain
