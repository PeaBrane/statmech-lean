module

public import StatMech.Ising.GlauberGap.Basic

/-! Without couplings the heat-bath dynamics on `n` vertices has spectral gap `1 / n`.

One centered spin is an eigenfunction with eigenvalue `1 - 1 / n`. No eigenvalue on mean-zero
functions is larger, because the single-site conditional expectations commute. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Glauber

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

section ZeroCoupling

variable (G : Network V E) (H : V → ℝ)

private theorem weight_zero_update (u : V) (σ : V → Bool) (b : Bool) :
    weight G 0 H (Function.update σ u b) =
      exp (H u * Tilt.sign b) * exp (∑ v ∈ univ.erase u, H v * Tilt.sign (σ v)) := by
  rw [weight, ← exp_add]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  rw [← add_sum_erase univ _ (mem_univ u), Function.update_self]
  congr 2
  exact sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (ne_of_mem_erase hv)]

private theorem cond_zero (u : V) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    cond (weight G 0 H) u f σ =
      (exp (H u) * f (Function.update σ u false) + exp (-H u) * f (Function.update σ u true)) /
        (exp (H u) + exp (-H u)) := by
  set C := exp (∑ v ∈ univ.erase u, H v * Tilt.sign (σ v)) with hC
  have hw : ∀ b, weight G 0 H (Function.update σ u b) = exp (H u * Tilt.sign b) * C :=
    fun b ↦ weight_zero_update G H u σ b
  have hf : weight G 0 H (Function.update σ u false) = exp (H u) * C := by
    simp [hw, Tilt.sign]
  have ht : weight G 0 H (Function.update σ u true) = exp (-H u) * C := by
    simp [hw, Tilt.sign]
  have key : cond (weight G 0 H) u f σ =
      (exp (H u) * C * f (Function.update σ u false) +
        exp (-H u) * C * f (Function.update σ u true)) / (exp (H u) * C + exp (-H u) * C) := by
    rw [← hf, ← ht, cond_apply]
    have hσ : Function.update σ u (σ u) = σ := Function.update_eq_self u σ
    cases h : σ u
    · rw [h] at hσ
      have h2 : flip u σ = Function.update σ u true := by simp [flip, h]
      rw [h2, hσ]
    · rw [h] at hσ
      have h2 : flip u σ = Function.update σ u false := by simp [flip, h]
      rw [h2, hσ, add_comm (weight G 0 H σ * _), add_comm (weight G 0 H σ)]
  have hC0 : C ≠ 0 := (exp_pos _).ne'
  rw [key, ← mul_div_mul_right _ (exp (H u) + exp (-H u)) hC0]
  congr 1 <;> ring

private theorem cond_comm_zero (u v : V) (f : (V → Bool) → ℝ) :
    cond (weight G 0 H) u (cond (weight G 0 H) v f) =
      cond (weight G 0 H) v (cond (weight G 0 H) u f) := by
  rcases eq_or_ne u v with rfl | huv
  · rfl
  funext σ
  simp only [cond_zero, Function.update_comm huv]
  ring

/-- Without couplings, a mean-zero eigenfunction has eigenvalue at most `1 - 1 / n`. -/
private theorem zero_coupling_le [Nonempty V] {t : ℝ}
    (ht : t ∈ meanZeroEigenvalues (weight G 0 H)) : t ≤ 1 - (Fintype.card V : ℝ)⁻¹ := by
  obtain ⟨f, hf, h0, h⟩ := ht
  by_contra! hlt
  set W := weight G 0 H with hWdef
  have hW : ∀ σ, 0 < W σ := weight_pos G 0 H
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ v, cond W v f = (n * t) • f := by
    have h' : n⁻¹ • ∑ v, cond W v f = t • f := by
      rw [← h]
      simp [scan, hn]
    rw [mul_smul, ← h', smul_inv_smul₀ hn0.ne']
  have hinv : ∀ u σ, f (flip u σ) = f σ := by
    intro u
    set k := f - cond W u f with hk
    have hsumk : ∑ v, cond W v k = (n * t) • k := by
      have hc : ∑ v, cond W v (cond W u f) = (n * t) • cond W u f := by
        rw [sum_congr rfl fun v _ ↦ cond_comm_zero G H v u f, ← map_sum, hsum, map_smul]
      simp only [hk, map_sub, sum_sub_distrib, smul_sub, hsum, hc]
    have hku : cond W u k = 0 := by rw [hk, map_sub, cond_cond hW, sub_self]
    set N := ∑ σ, W σ * k σ ^ 2 with hN
    have h1 : ∑ v, ∑ σ, W σ * cond W v k σ ^ 2 = n * t * N := by
      simp only [← sum_cond_mul_self hW]
      rw [sum_comm, hN, mul_sum]
      refine sum_congr rfl fun σ _ ↦ ?_
      have h2 : ∑ v, cond W v k σ = n * t * k σ := by
        simpa using congrFun hsumk σ
      rw [← mul_sum, h2]
      ring
    have h3 : ∑ v, ∑ σ, W σ * cond W v k σ ^ 2 ≤ (n - 1) * N := by
      have h4 : ∑ σ, W σ * cond W u k σ ^ 2 = 0 := by simp [hku]
      rw [← add_sum_erase univ _ (mem_univ u), h4, zero_add]
      refine (sum_le_card_nsmul _ _ N fun v _ ↦ sum_cond_sq_le hW v k).trans_eq ?_
      rw [card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
        Nat.cast_pred Fintype.card_pos]
    have hN0 : 0 ≤ N := sum_nonneg fun σ _ ↦ mul_nonneg (hW σ).le (sq_nonneg _)
    have hgap : 0 < n * t - (n - 1) := by
      have := mul_lt_mul_of_pos_left hlt hn0
      rw [mul_sub, mul_one, mul_inv_cancel₀ hn0.ne'] at this
      linarith
    have hNz : N = 0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hgap) hN0
      linarith [h1 ▸ h3]
    have hkz : k = 0 := by
      funext σ
      have h5 := (sum_eq_zero_iff_of_nonneg fun σ _ ↦
        mul_nonneg (hW σ).le (sq_nonneg (k σ))).mp hNz σ (mem_univ _)
      simpa [(hW σ).ne'] using h5
    have hfu : f = cond W u f := sub_eq_zero.mp (hk ▸ hkz)
    intro σ
    rw [hfu, cond_flip]
  have hupd : ∀ x u b, f (Function.update x u b) = f x := by
    intro x u b
    by_cases hb : b = x u
    · rw [hb, Function.update_eq_self]
    · have : b = !x u := by revert hb; cases b <;> cases x u <;> simp
      rw [this]
      exact hinv u x
  have hconst : ∀ σ τ : V → Bool, f σ = f τ := by
    intro σ τ
    have h1 : ∀ s : Finset V, f (s.piecewise τ σ) = f σ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih => rw [piecewise_insert, hupd, ih]
    rw [← h1 univ, piecewise_univ]
  apply hf
  funext σ
  have h1 : (∑ τ, W τ) * f σ = 0 := by
    rw [sum_mul, ← h0]
    exact sum_congr rfl fun τ _ ↦ by rw [hconst σ τ]
  exact (mul_eq_zero.mp h1).resolve_left (sum_pos (fun τ _ ↦ hW τ) univ_nonempty).ne'

/-- Without couplings, one centered spin is an eigenfunction with eigenvalue `1 - 1 / n`. -/
private theorem zero_coupling_mem [Nonempty V] :
    1 - (Fintype.card V : ℝ)⁻¹ ∈ meanZeroEigenvalues (weight G 0 H) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  set W := weight G 0 H with hWdef
  have hW : ∀ σ, 0 < W σ := weight_pos G 0 H
  set s : (V → Bool) → ℝ := fun σ ↦ Tilt.sign (σ u) with hs
  set g := s - cond W u s with hg
  set m := (exp (H u) - exp (-H u)) / (exp (H u) + exp (-H u)) with hm
  have hcs : ∀ σ, cond W u s σ = m := by
    intro σ
    rw [hWdef, cond_zero]
    simp [hs, hm, Tilt.sign, sub_eq_add_neg]
  have hgu : cond W u g = 0 := by rw [hg, map_sub, cond_cond hW, sub_self]
  have hgv : ∀ v ≠ u, cond W v g = g := by
    intro v hv
    refine cond_of_invariant hW fun σ ↦ ?_
    simp only [hg, Pi.sub_apply, hcs]
    simp [hs, flip, Function.update_of_ne hv.symm]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h (fun _ ↦ false)
    have h2 := congrFun h (fun _ ↦ true)
    simp only [hg, Pi.sub_apply, hcs, Pi.zero_apply] at h1 h2
    norm_num [hs, Tilt.sign] at h1 h2
    linarith
  · have h1 := sum_mul_cond hW u (h := 1) (fun _ ↦ rfl) g
    simpa [hgu] using h1.symm
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
    funext σ
    have hsum : ∑ v, cond W v g σ = ((Fintype.card V : ℝ) - 1) * g σ := by
      rw [← add_sum_erase univ _ (mem_univ u), hgu, Pi.zero_apply, zero_add,
        sum_congr rfl fun v hv ↦ congrFun (hgv v (ne_of_mem_erase hv)) σ, sum_const,
        card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
        Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨u⟩)]
    rw [scan_apply, hsum, Pi.smul_apply, smul_eq_mul]
    field_simp

end ZeroCoupling

/-- Sanity check: without couplings on `n` vertices the gap is `1 / n`, for any field. -/
theorem gap_zero_coupling [Nonempty V] (G : Network V E) (H : V → ℝ) :
    gap G 0 H = (Fintype.card V : ℝ)⁻¹ := by
  have h : IsGreatest (meanZeroEigenvalues (weight G 0 H)) (1 - (Fintype.card V : ℝ)⁻¹) :=
    ⟨zero_coupling_mem G H, fun _ ht ↦ zero_coupling_le G H ht⟩
  rw [gap, secondEigenvalue_eq, h.csSup_eq, sub_sub_cancel]

end StatMech.Glauber
