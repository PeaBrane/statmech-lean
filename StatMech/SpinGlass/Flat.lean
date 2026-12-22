module

public import StatMech.SpinGlass.Cube

/-!
# Concentration when the density has no curvature

An even log-concave coupling law, such as the Laplace law or a uniform law, may have curvature zero.
Tilting the law of each coupling that meets the cube by a small Gaussian factor with parameter `ε`
gives curvature `ε`. The cost in the logarithm is of order `ε²` for each coupling. With
`ε = L ^ (-1 / 2)` the mean deviation in a cube of side `L` is of order `L ^ (-1 / 4)`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open StatMech.LogConcave
namespace StatMech.SpinGlass

section Finite

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {D : Finset ι}

/-- The Gibbs weights in `Λ` read only the couplings of the bonds that meet `Λ`. -/
theorem weights_congr_couplings {J J' : ι × ↥D → ℝ} {Λ : Finset ι}
    (h : ∀ e ∈ touching D Λ, J e = J' e) (β : ℝ) (τ : ι → Bool) :
    (model J).weights β Λ τ = (model J').weights β Λ τ := by
  have hm : ((model J).weights β Λ τ).mass = ((model J').weights β Λ τ).mass := by
    funext a
    rw [weights_mass, weights_mass]
    congr 2
    exact sum_congr rfl fun e he ↦ by rw [h e he]
  revert hm
  generalize (model J).weights β Λ τ = w, (model J').weights β Λ τ = w'
  intro hm
  cases w
  cases w'
  congr

theorem Inside.pinned_congr {Λ : Finset ι} {g : Config D → ℝ} (hg : Inside Λ g)
    {J J' : ι × ↥D → ℝ} (h : ∀ e ∈ touching D Λ, J e = J' e) (β : ℝ) (τ : ι → Bool) :
    pinned β Λ g J τ = pinned β Λ g J' τ := by
  rw [pinned_eq, pinned_eq, weights_congr_couplings h]
  refine sum_congr rfl fun a _ ↦ congrArg _ (hg _ _ (fun e he _ ↦ ?_) fun _ _ ↦ rfl)
  exact h e (mem_touching.mpr (.inl he))

variable [Countable ι] {γ : Measure ℝ} [IsProbabilityMeasure γ] {f : Config D → ℝ}
  {B : Finset (ι × ↥D)} {S : Finset ι} {M K : ℝ} {I Λ : Finset ι} {p : ℝ → ℝ}

/-- **Mean deviation without curvature.** The couplings are independent with an even log-concave
law. For every `t, ε > 0` some deterministic number `c` has mean deviation at most
`(N ε² m₄ / 8 + (b + 1) log 2) / t + t v / (2 |I|)` under the worst boundary, where `N` counts the
bonds that meet `Λ`, `b` counts the outer neighbors of `Λ`, `m₄` is the fourth moment of one
coupling and `v = |B| K² / ε + |S|² M²`. The bound does not depend on the temperature. -/
theorem IsTest.exists_dev_le (h : IsTest f B S M K) (hp : IsLaw γ p 0)
    (hγ : γ.map (fun x ↦ -x) = γ) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (hI0 : I.Nonempty)
    (β : ℝ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ c : ℝ, ∫ J, ⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - c|) J τ ∂(disorder D γ) ≤
      (#(touching D Λ) * (ε ^ 2 * (∫ x, x ^ 4 ∂γ) / 8) + (#(outer D Λ) + 1) * Real.log 2) / t +
        t * (#B * K ^ 2 / ε + (#S : ℝ) ^ 2 * M ^ 2) / (2 * #I) := by
  have := isProbabilityMeasure_tilt (γ := γ) hε.le
  have hp' := hp.tilted hε.le
  rw [zero_add] at hp'
  set v := #B * K ^ 2 / ε + (#S : ℝ) ^ 2 * M ^ 2
  set c := center (tilt γ ε) β Λ (average f I)
  refine ⟨c, ?_⟩
  set T := touching D Λ
  let g (ω : Config D) : ℝ := |average f I ω - c|
  let Y (J : ι × ↥D → ℝ) : ℝ := ⨆ τ, pinned β Λ g J τ
  let y (x : ↥T → ℝ) : ℝ := Y (updateFinset 0 T x)
  have hA : Measurable (average f I) := (h.continuous_average I).measurable
  have hgm : Measurable g := by fun_prop
  have hgb (ω : Config D) : |g ω| ≤ M + |c| := by
    rw [abs_abs]
    exact h.abs_dev_le I c ω
  have hin : Inside Λ g := fun ω ω' hJ hσ ↦ by
    change |average f I ω - c| = |average f I ω' - c|
    rw [h.inside_average hI ω ω' hJ hσ]
  have hYm : Measurable Y := measurable_iSup_pinned hgm (U := Λ)
    (fun J σ σ' hσ ↦ hin _ _ (fun _ _ _ ↦ rfl) hσ) β Λ
  have hy (J : ι × ↥D → ℝ) : y (T.restrict J) = Y J := by
    refine iSup_congr fun τ ↦ hin.pinned_congr (fun e he ↦ ?_) β τ
    exact dite_eq_left (show e ∈ T from he)
  have hym : Measurable y := hYm.comp measurable_updateFinset
  have hyb (x : ↥T → ℝ) : |t * y x| ≤ t * (M + |c|) := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (abs_iSup_pinned_le hgb) ht.le
  have key := hp.integral_le_log hε.le (hym.const_mul t) hyb
  rw [integral_const_mul, ← integral_restrict T hym,
    ← integral_restrict T (φ := fun x ↦ Real.exp (t * y x)) (by fun_prop), Fintype.card_coe] at key
  simp only [hy] at key
  have hexp := h.integral_exp_iSup_le hp' hε (tilt_even hγ hε.le) hI hI0 β ht.le
  have hpos : 0 < ∫ J, Real.exp (t * Y J) ∂(disorder D (tilt γ ε)) := by
    refine integral_exp_pos (.of_bound (by fun_prop) (Real.exp (t * (M + |c|)))
      (.of_forall fun J ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_iSup_pinned_le hgb)) ht.le)
  have hlog := Real.log_le_log hpos hexp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
  have h1 := key.trans (add_le_add_right hlog _)
  have h2 := div_le_div_of_nonneg_right h1 ht.le
  rw [mul_div_cancel_left₀ _ ht.ne'] at h2
  refine h2.trans_eq ?_
  change (_ + (_ + t ^ 2 * v / (2 * #I))) / t = _
  push_cast
  field_simp
  ring

omit [Countable ι] in
/-- At most two bonds per site and direction meet a finite set. -/
theorem card_touching_le (D Λ : Finset ι) : #(touching D Λ) ≤ 2 * #D * #Λ := by
  let U : Finset (ι × ↥D) := Λ ×ˢ univ
  let V : Finset (ι × ↥D) := (Λ ×ˢ univ).image fun e : ι × ↥D ↦ (e.1 - e.2, e.2)
  have hsub : touching D Λ ⊆ U ∪ V := fun e he ↦ by
    rcases mem_touching.mp he with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨h, mem_univ _⟩)
    · refine mem_union_right _ (mem_image.mpr
        ⟨(e.1 + e.2, e.2), mem_product.mpr ⟨h, mem_univ _⟩, ?_⟩)
      simp
  have hU : #U = #Λ * #D := by simp [U]
  have hV : #V ≤ #Λ * #D := card_image_le.trans_eq hU
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [hU]
  linarith

end Finite

variable {d : ℕ} {D : Finset (Fin d → ℤ)} {γ : Measure ℝ} [IsProbabilityMeasure γ] {p : ℝ → ℝ}
  {f : Config D → ℝ} {B : Finset ((Fin d → ℤ) × ↥D)} {S : Finset (Fin d → ℤ)} {M K : ℝ}

/-- For every even log-concave law the mean deviation in a large cube is of order
`L ^ (-1 / 4)`. -/
theorem IsTest.exists_cube_dev_le (h : IsTest f B S M K) (hd : 0 < d) (hp : IsLaw γ p 0)
    (hγ : γ.map (fun x ↦ -x) = γ) (β : ℝ) {L : ℕ} (hL : 0 < L) (hS : 2 * ∑ y ∈ S, size y ≤ L) :
    ∃ c : ℝ, ∫ J, ⨆ τ, pinned β (cube d L)
        (fun ω ↦ |average f (anchors S L) ω - c|) J τ ∂(disorder D γ) ≤
      (#D * (∫ x, x ^ 4 ∂γ) / 4 + (∑ a ∈ D, 2 * size a + 1) +
        (#B * K ^ 2 + (#S : ℝ) ^ 2 * M ^ 2)) / (L : ℝ) ^ (1 / 4 : ℝ) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set q : ℝ := (L : ℝ) ^ (1 / 4 : ℝ)
  set P : ℝ := (L : ℝ) ^ (d - 1)
  set m := ∫ x, x ^ 4 ∂γ
  have hm : 0 ≤ m := integral_nonneg fun x ↦ by positivity
  have hq1 : 1 ≤ q := Real.one_le_rpow hLr (by norm_num)
  have hq : 0 < q := one_pos.trans_le hq1
  have hq4 : q ^ 4 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hP1 : 1 ≤ P := one_le_pow₀ hLr
  have hP : 0 < P := one_pos.trans_le hP1
  have hpow : (L : ℝ) ^ d = P * q ^ 4 := by rw [hq4, ← pow_succ, Nat.sub_add_cancel hd]
  have hcard := half_le_card_anchors hd hS
  have hI0 := anchors_nonempty hd hL hS
  have hIpos : (0 : ℝ) < #(anchors S L) := Nat.cast_pos.mpr hI0.card_pos
  rw [hpow] at hcard
  obtain ⟨c, hc⟩ := h.exists_dev_le hp hγ (anchors_mem S L) hI0 β
    (mul_pos hP hq) (inv_pos.mpr (pow_pos hq 2))
  refine ⟨c, hc.trans ?_⟩
  rw [add_div, add_div, add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have h1 : (#(touching D (cube d L)) : ℝ) ≤ 2 * #D * (P * q ^ 4) := by
      rw [← hpow]
      have := card_touching_le D (cube d L)
      rw [card_cube] at this
      exact_mod_cast this
    calc
      _ ≤ 2 * #D * (P * q ^ 4) * (((q ^ 2)⁻¹) ^ 2 * m / 8) / (P * q) := by gcongr
      _ = _ := by
        field_simp
        ring
  · have h1 : (#(outer D (cube d L)) : ℝ) ≤
        (∑ a ∈ D, 2 * size a : ℕ) * (L : ℝ) ^ (d - 1) := by
      exact_mod_cast card_outer_cube_le D L
    have hlog : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    calc
      _ ≤ ((∑ a ∈ D, 2 * size a : ℕ) * P + P) * 1 / (P * q) := by gcongr
      _ = _ := by
        push_cast
        field_simp
  · have hv : 0 ≤ (#B : ℝ) * K ^ 2 := by positivity
    have hw : 0 ≤ (#S : ℝ) ^ 2 * M ^ 2 := by positivity
    have h1 : #B * K ^ 2 / (q ^ 2)⁻¹ + (#S : ℝ) ^ 2 * M ^ 2 ≤
        q ^ 2 * (#B * K ^ 2 + (#S : ℝ) ^ 2 * M ^ 2) := by
      rw [div_inv_eq_mul, mul_add]
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ hq1 : 1 ≤ q ^ 2) hw
      linarith
    calc
      _ ≤ P * q * (q ^ 2 * (#B * K ^ 2 + (#S : ℝ) ^ 2 * M ^ 2)) / (2 * (P * q ^ 4 / 2)) := by
        gcongr
      _ = _ := by field_simp

end StatMech.SpinGlass
