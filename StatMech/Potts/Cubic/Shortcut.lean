module

public import StatMech.Potts.Cubic.Shortcut.Contacts
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Charging the shortcuts of a followed family of leaves

`follows_le` bounds the torus probability that a given family of leaves is followed by a Potts
exponential moment of the first-color indicators at the outside sites touching the leaves.
`charge_le` and `charge_sub_le` bound the coefficients in that moment.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

namespace Shortcut

/-- The weight of at most `m` single contacts and `m - 1` pairs is below the full binomial sum. -/
theorem quadratic_le_pow {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    1 + m * t + (m - 1) * t ^ 2 ≤ (1 + t) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc _ ≤ (1 + m * t + (m - 1) * t ^ 2) * (1 + t) := by
          push_cast
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg t),
            mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg ht 3)]
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)

theorem exp_sub_one_bounds {β : ℝ} (hβ : 0 ≤ β) (hs : β < 0.028) :
    Real.exp β - 1 ≤ 1.015 * β ∧ Real.exp β - 1 - β ≤ 0.505 * β ^ 2 := by
  have h := Real.exp_bound' hβ (by linarith) (n := 4) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h2 : β ^ 3 ≤ 0.028 * β ^ 2 := by nlinarith [sq_nonneg β]
  have h3 : β ^ 4 ≤ 0.028 ^ 2 * β ^ 2 := by nlinarith [sq_nonneg β, mul_nonneg hβ (sq_nonneg β)]
  constructor <;> nlinarith [sq_nonneg β]

/-- The edge between consecutive sites of a leaf. -/
def stride {d N : ℕ} [NeZero N] {n k : ℕ} (Γ : Leaves d N n k) (p : Fin (2 ^ k) × Fin (n - 1)) :
    Fin d × Torus d N :=
  (openAdj_iff.mp (Γ.adj p.1 ⟨p.2, by omega⟩ ⟨p.2 + 1, by omega⟩ rfl)).choose

section
variable {d N : ℕ} [NeZero N] {n k : ℕ} (Γ : Leaves d N n k)

theorem stride_joins (p : Fin (2 ^ k) × Fin (n - 1)) :
    Joins (stride Γ p) (Γ.site p.1 ⟨p.2, by omega⟩) (Γ.site p.1 ⟨p.2 + 1, by omega⟩) :=
  (openAdj_iff.mp (Γ.adj p.1 ⟨p.2, by omega⟩ ⟨p.2 + 1, by omega⟩ rfl)).choose_spec.2

theorem mem_sites (a : Fin (2 ^ k)) (i : Fin n) : Γ.site a i ∈ Γ.sites :=
  mem_image.mpr ⟨(a, i), mem_univ _, rfl⟩

theorem stride_injective (hn : 3 ≤ n) : Function.Injective (stride Γ) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have h1 := stride_joins Γ (a, i)
  have h2 := stride_joins Γ (b, j)
  rw [h] at h1
  rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · obtain ⟨hab, hij⟩ := site_inj hn (h3.symm.trans h5)
    exact Prod.ext hab (Fin.ext (by simpa using hij))
  · have h7 := (site_inj hn (h3.symm.trans h5)).2
    have h8 := (site_inj hn (h4.symm.trans h6)).2
    simp only [Fin.mk.injEq] at h7 h8
    omega
  · have h7 := (site_inj hn (h3.symm.trans h5)).2
    have h8 := (site_inj hn (h4.symm.trans h6)).2
    simp only [Fin.mk.injEq] at h7 h8
    omega
  · obtain ⟨hab, hij⟩ := site_inj hn (h4.symm.trans h6)
    exact Prod.ext hab (Fin.ext (by simpa using hij))

theorem rigid (h4 : 4 ≤ N) (hn : 3 ≤ n) :
    Rigid (torusNet d N) Γ.sites 0 (univ.image (stride Γ)) (allowed Γ) Γ.Follows where
  open_mem A hA e he := by
    obtain ⟨⟨a, i⟩, -, rfl⟩ := mem_image.mp he
    obtain ⟨f, hf, hj⟩ := openAdj_iff.mp (hA.1 a ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl)
    rwa [(stride_joins Γ (a, i)).unique h4 hj]
  closed A hA e he hin := by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hin
    obtain ⟨⟨a, i⟩, -, hi⟩ := mem_image.mp h1
    obtain ⟨⟨b, j⟩, -, hj⟩ := mem_image.mp h2
    have hJ : Joins e (Γ.site a i) (Γ.site b j) := .inl ⟨hi.symm, hj.symm⟩
    obtain rfl : a = b := leaf_eq hn (hJ.dist_le.trans one_le_two)
    have key (i j : Fin n) (hJ : Joins e (Γ.site a i) (Γ.site a j)) (hij : i < j) :
        e ∈ univ.image (stride Γ) := by
      have hij' : i.val < j.val := hij
      have hne : ¬i.val + 1 < j.val := fun h ↦
        hA.2.1 a i j h (openAdj_iff.mpr ⟨e, he, hJ⟩)
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hj] at hJ
      exact mem_image.mpr ⟨(a, ⟨i.val, by omega⟩), mem_univ _,
        (stride_joins Γ (a, ⟨i.val, by omega⟩)).unique h4 hJ⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact key i j hJ h
    · exact absurd (hi.symm.trans hj) (torus_loopless h4 e)
    · exact key j i hJ.symm h
  star_mem A hA w := mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩, by congr!⟩
  linked A hA x hx := by
    obtain ⟨⟨a, i⟩, -, rfl⟩ := mem_image.mp hx
    exact hA.2.2.2 a i

theorem stride_subset : univ.image (stride Γ) ⊆ inside (torusNet d N) Γ.sites := by
  intro e he
  obtain ⟨p, -, rfl⟩ := mem_image.mp he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases stride_joins Γ p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    exact ⟨mem_sites Γ _ _, mem_sites Γ _ _⟩

end
end Shortcut

variable {d N : ℕ} [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

set_option linter.unusedVariables false in
/-- The probability that the leaves are followed is at most a Potts exponential moment. The
coefficient of the first-color indicator at an outside site is the charge. -/
theorem follows_le (hd : 0 < d) (h4 : 4 ≤ N) (hN : Even N) (hβ : 0 < β) {n k : ℕ} (hn : 3 ≤ n)
    (Γ : Leaves d N n k) :
    (torusLaw d N q β).expect (fun A ↦ if Γ.Follows A then (1 : ℝ) else 0) ≤
      q * ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) ^ ((n - 1) * 2 ^ k) *
        ((q : ℝ) ^ (n * 2 ^ k))⁻¹ *
        Real.exp (-(β / q) * ∑ w, (Γ.contacts w : ℝ)) *
        (torusSpin d N q β).expect (fun σ ↦ Real.exp (dot (Γ.charge β) (first σ))) := by
  have hP : #(univ.image (Shortcut.stride Γ)) = (n - 1) * 2 ^ k := by
    rw [card_image_of_injective _ (Shortcut.stride_injective Γ hn), card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hb (w) (hw : w ∈ Γ.sites) : Γ.charge β w = 0 := by
    simp [Leaves.charge, Leaves.contacts, hw]
  have h := Shortcut.pattern_le (Shortcut.rigid Γ h4 hn) (Shortcut.stride_subset Γ)
    (Shortcut.torus_loopless h4) hβ.le (act_of_nonneg hβ.le) hb (Shortcut.sum_star_le Γ h4 hn β)
    (fun _ ↦ act_nonneg β) (Nat.cast_pos.mpr (NeZero.pos q))
  rw [hP, Shortcut.card_sites hn] at h
  simp_rw [Shortcut.contacts_eq Γ h4]
  exact h

/-- The charge lies between zero and `β` times the number of contacts, and that number is a
multiple of the average of the indicator of the leaves over the neighbours. -/
theorem charge_le (hd : 0 < d) (h4 : 4 ≤ N) (hβ : 0 ≤ β) {n k : ℕ} (Γ : Leaves d N n k)
    (w : Torus d N) : 0 ≤ Γ.charge β w ∧ Γ.charge β w ≤ β * Γ.contacts w ∧
      (Γ.contacts w : ℝ) = (if w ∈ Γ.sites then 0 else
        2 * d * avg (fun y ↦ if y ∈ Γ.sites then 1 else 0) w) := by
  have ht := act_nonneg β
  refine ⟨?_, ?_, ?_⟩
  · unfold Leaves.charge
    split_ifs with h
    · exact le_rfl
    have h1 : (1 : ℝ) ≤ Γ.contacts w := by exact_mod_cast Nat.pos_of_ne_zero h
    apply Real.log_nonneg
    nlinarith [mul_nonneg (zero_le_one.trans h1) ht, sq_nonneg (act β)]
  · unfold Leaves.charge
    split_ifs with h
    · simp [h]
    have h1 : (1 : ℝ) ≤ Γ.contacts w := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [Real.log_le_iff_le_exp
      (by nlinarith [mul_nonneg (zero_le_one.trans h1) ht, sq_nonneg (act β)])]
    refine (Shortcut.quadratic_le_pow ht (Nat.pos_of_ne_zero h)).trans_eq ?_
    rw [act_of_nonneg hβ, add_sub_cancel, ← Real.exp_nat_mul, mul_comm]
  · split_ifs with hw
    · simp [Leaves.contacts, hw]
    · rw [Shortcut.contacts_eq Γ h4, Shortcut.card_star Γ h4 hw, avg]
      have : (2 * d : ℝ) ≠ 0 := by positivity
      rw [mul_inv_cancel_left₀ this]

set_option linter.unusedVariables false in
/-- At weak coupling the charge falls short of `β` per contact by almost half its square. -/
theorem charge_sub_le (h4 : 4 ≤ N) (hβ : 0 ≤ β) (hs : β < 0.028) {n k : ℕ}
    (Γ : Leaves d N n k) (w : Torus d N) :
    Γ.charge β w - β * Γ.contacts w ≤
      1.55 * β ^ 2 * Γ.contacts w - Γ.charge β w ^ 2 / 2 := by
  by_cases h : Γ.contacts w = 0
  · simp [Leaves.charge, h]
  have h1 : (1 : ℝ) ≤ Γ.contacts w := by exact_mod_cast Nat.pos_of_ne_zero h
  have ht := act_nonneg β
  have hpos : 1 ≤ 1 + Γ.contacts w * act β + (Γ.contacts w - 1) * act β ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans h1) ht, sq_nonneg (act β)]
  have hb : 0 ≤ Γ.charge β w := by
    rw [Leaves.charge, ite_eq_right h]
    exact Real.log_nonneg hpos
  have he : Real.exp (Γ.charge β w) =
      1 + Γ.contacts w * act β + (Γ.contacts w - 1) * act β ^ 2 := by
    rw [Leaves.charge, ite_eq_right h, Real.exp_log (zero_lt_one.trans_le hpos)]
  have hq := Real.quadratic_le_exp_of_nonneg hb
  obtain ⟨h2, h3⟩ := Shortcut.exp_sub_one_bounds hβ hs
  rw [← act_of_nonneg hβ] at h2 h3
  have h5 : act β ^ 2 ≤ 1.0303 * β ^ 2 := by nlinarith
  have h6 : (Γ.contacts w : ℝ) * (act β - β + act β ^ 2) ≤ Γ.contacts w * (1.55 * β ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg β]) (zero_le_one.trans h1)
  nlinarith [sq_nonneg (act β)]

end StatMech.Cubic
