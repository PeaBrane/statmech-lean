module

public import StatMech.SpinGlass.Unique

/-!
# Averages over the whole cube, centered at the stationary mean

The concentration estimates use the translates of a local test that fit in the cube and an unknown
deterministic center. Adding the translates that leave the cube changes the average by at most
`C / L`. The stationary mean is within the same deviation of the center. So the rate carries over to
averages over the whole cube, centered at the stationary mean.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
namespace StatMech.SpinGlass

variable {d : ℕ} {D : Finset (Fin d → ℤ)} {γ : Measure ℝ} [IsProbabilityMeasure γ] {β s : ℝ}
  {f : Config D → ℝ} {B : Finset ((Fin d → ℤ) × ↥D)} {S : Finset (Fin d → ℤ)} {M K : ℝ}
  {ν : Measure (Config D)}

/-- **From a deterministic center to the stationary mean.** Suppose the averages over the translates
that fit in a cube of side `L` are within `C / L ^ s` of some deterministic number under the worst
boundary, with `s ≤ 1`. Then the averages over all translates anchored in the cube are within
`C' / L ^ s` of the mean of `f` under any stationary law that satisfies the Gibbs specification.
The constant `C'` depends on `C` and `f` alone. The statement concerns one sample. -/
theorem IsTest.spatial_rate (hf : IsTest f B S M K) (hd : 0 < d) (hs1 : s ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ L : ℕ, 0 < L → 2 * ∑ y ∈ S, size y ≤ L → ∃ c : ℝ, ∫ J, ⨆ τ, pinned β (cube d L)
      (fun ω ↦ |average f (anchors S L) ω - c|) J τ ∂(disorder D γ) ≤ C / (L : ℝ) ^ s)
    (h : IsGibbs γ β ν) (hs : IsStationary ν) {L : ℕ} (hL : 0 < L) :
    Integrable (fun J ↦ ⨆ τ, pinned β (cube d L)
      (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ) (disorder D γ) ∧
    ∫ J, ⨆ τ, pinned β (cube d L)
      (fun ω ↦ |average f (cube d L) ω - ∫ η, f η ∂ν|) J τ ∂(disorder D γ) ≤
        (2 * C + 6 * M * ∑ y ∈ S, size y) / (L : ℝ) ^ s := by
  set c₂ : ℕ := ∑ y ∈ S, size y
  have hM := hf.nonneg
  have := h.isProbabilityMeasure
  set m := ∫ η, f η ∂ν
  have hm : |m| ≤ M := by
    refine (norm_integral_le_of_norm_le_const (f := f) (C := M) (.of_forall hf.bound)).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set q : ℝ := (L : ℝ) ^ s
  have hq : 0 < q := Real.rpow_pos_of_pos (by linarith) s
  have hqL : q ≤ L := (Real.rpow_le_rpow_of_exponent_le hLr hs1).trans_eq (Real.rpow_one _)
  let Λ := cube d L
  let U : Finset (Fin d → ℤ) := (S ×ˢ Λ).image fun z ↦ z.1 + z.2
  have hU : ∀ x ∈ Λ, ∀ y ∈ S, y + x ∈ U := fun x hx y hy ↦
    mem_image.mpr ⟨(y, x), mem_product.mpr ⟨hy, hx⟩, rfl⟩
  have hA : Measurable (average f Λ) := (hf.continuous_average Λ).measurable
  have hb (ω : Config D) : |(|average f Λ ω - m|)| ≤ 2 * M := by
    rw [abs_abs]
    linarith [hf.abs_dev_le Λ m ω]
  have hint : Integrable (fun J ↦ ⨆ τ, pinned β Λ (fun ω ↦ |average f Λ ω - m|) J τ)
      (disorder D γ) :=
    integrable_iSup_pinned (U := U) (by fun_prop) hb fun J σ σ' hσ ↦ by
      rw [hf.average_spins hU J σ σ' hσ]
  refine ⟨hint, ?_⟩
  have hMc : 0 ≤ M * c₂ := by positivity
  rcases lt_or_ge L (2 * c₂) with hsmall | hlarge
  · have h1 : ∫ J, ⨆ τ, pinned β Λ (fun ω ↦ |average f Λ ω - m|) J τ ∂(disorder D γ) ≤
        2 * M := by
      refine (integral_mono hint (integrable_const (2 * M)) fun J ↦
        (le_abs_self _).trans (abs_iSup_pinned_le hb)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    refine h1.trans ?_
    rw [le_div_iff₀ hq]
    have h2 : (L : ℝ) ≤ 2 * c₂ := by exact_mod_cast hsmall.le
    have h3 := mul_le_mul_of_nonneg_left (hqL.trans h2) (by positivity : 0 ≤ 2 * M)
    linarith
  · obtain ⟨c, hdev⟩ := H L hL hlarge
    have hI := anchors_nonempty hd hL hlarge
    set I := anchors S L
    have hmem := IsTest.anchors_mem S L
    have hcm := (h.abs_integral_sub_le hs hf hmem hI c).trans hdev
    have hY := hf.integrable_iSup_dev (γ := γ) hmem β c
    have hbI (ω : Config D) : |(|average f I ω - c|)| ≤ M + |c| := by
      rw [abs_abs]
      exact hf.abs_dev_le I c ω
    -- dropping the translates that leave the cube costs `O (1 / L)`
    have hdrop (ω : Config D) : |average f Λ ω - average f I ω| ≤ 2 * M * c₂ / q := by
      refine (abs_average_sub_le hf.bound (filter_subset _ _) hI ω).trans ?_
      have h1 : (#(Λ \ I) : ℝ) ≤ c₂ * (L : ℝ) ^ (d - 1) := by
        exact_mod_cast card_sdiff_anchors_le S L
      have hpow : (L : ℝ) ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
      have h2 : (#(Λ \ I) : ℝ) / #Λ ≤ c₂ / q := by
        rw [card_cube, Nat.cast_pow, hpow]
        have hP : (0 : ℝ) < (L : ℝ) ^ (d - 1) := by positivity
        calc
          _ ≤ c₂ * (L : ℝ) ^ (d - 1) / ((L : ℝ) ^ (d - 1) * L) := by gcongr
          _ = c₂ / L := by field_simp
          _ ≤ _ := by gcongr
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hle (J : (Fin d → ℤ) × ↥D → ℝ) :
        ⨆ τ, pinned β Λ (fun ω ↦ |average f Λ ω - m|) J τ ≤
          (⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - c|) J τ) + (2 * M * c₂ / q + C / q) := by
      refine ciSup_le fun τ ↦ ?_
      refine le_trans ?_ (add_le_add_left (le_ciSup (bddAbove_pinned hbI) τ) _)
      rw [← pinned_const (β := β) (Λ := Λ) (J := J) (τ := τ) (2 * M * c₂ / q + C / q),
        ← pinned_add]
      refine pinned_mono fun ω ↦ ?_
      have e1 := abs_sub_le (average f Λ ω) (average f I ω) m
      have e2 := abs_sub_le (average f I ω) c m
      rw [abs_sub_comm] at hcm
      linarith [hdrop ω]
    refine (integral_mono hint (hY.add (integrable_const _)) hle).trans ?_
    rw [integral_add' hY (integrable_const _), integral_const, probReal_univ, one_smul]
    refine (add_le_add_left hdev _).trans ?_
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hq.le

end StatMech.SpinGlass
