module

public import StatMech.SpinGlass.Annealed

/-!
# Uniform control over the pins

A Gibbs law in a finite set `Λ` reads the exterior only at the outer neighbors of `Λ`. Hence the
worst pinned boundary is a maximum over `2 ^ b` patterns, where `b` is the number of outer
neighbors, and a union bound turns the estimate at fixed pins into one that allows the boundary to
be chosen after seeing all the couplings.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Function
open StatMech.LogConcave
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {D : Finset ι}

/-- The sites outside `Λ` that share a bond with a site in `Λ`. -/
def outer (D Λ : Finset ι) : Finset ι :=
  (D.biUnion fun a ↦ Λ.image (· + a) ∪ Λ.image (· - a)) \ Λ

theorem mem_or_mem_outer {Λ : Finset ι} {e : ι × ↥D} (he : e ∈ touching D Λ) :
    (e.1 ∈ Λ ∨ e.1 ∈ outer D Λ) ∧ (e.1 + e.2 ∈ Λ ∨ e.1 + e.2 ∈ outer D Λ) := by
  have h (x : ι) (hx : x ∈ D.biUnion fun a ↦ Λ.image (· + a) ∪ Λ.image (· - a)) :
      x ∈ Λ ∨ x ∈ outer D Λ := by
    by_cases hΛ : x ∈ Λ
    · exact .inl hΛ
    · exact .inr (mem_sdiff.mpr ⟨hx, hΛ⟩)
  rcases mem_touching.mp he with h1 | h1
  · refine ⟨.inl h1, h _ (mem_biUnion.mpr ⟨e.2, e.2.prop, mem_union_left _ ?_⟩)⟩
    exact mem_image_of_mem (· + e.2.val) h1
  · refine ⟨h _ (mem_biUnion.mpr ⟨e.2, e.2.prop, mem_union_right _ ?_⟩), .inl h1⟩
    exact mem_image.mpr ⟨_, h1, add_sub_cancel_right _ _⟩

/-- The Gibbs weights in `Λ` read the pins only at the outer neighbors of `Λ`. -/
theorem weights_congr (J : ι × ↥D → ℝ) (β : ℝ) {Λ : Finset ι} {τ τ' : ι → Bool}
    (h : ∀ x ∈ outer D Λ, τ x = τ' x) :
    (model J).weights β Λ τ = (model J).weights β Λ τ' := by
  have hm : ((model J).weights β Λ τ).mass = ((model J).weights β Λ τ').mass := by
    funext a
    rw [weights_mass, weights_mass]
    congr 2
    refine sum_congr rfl fun e he ↦ ?_
    have hu {x : ι} (hx : x ∈ Λ ∨ x ∈ outer D Λ) :
        updateFinset τ Λ a x = updateFinset τ' Λ a x := by
      by_cases hΛ : x ∈ Λ
      · simp [updateFinset, hΛ]
      · simp [updateFinset, hΛ, h x (hx.resolve_left hΛ)]
    simp only [link, hu (mem_or_mem_outer he).1, hu (mem_or_mem_outer he).2]
  revert hm
  generalize (model J).weights β Λ τ = w, (model J).weights β Λ τ' = w'
  intro hm
  cases w
  cases w'
  congr

section Pinned

variable {β : ℝ} {Λ : Finset ι} {g g' : Config D → ℝ} {J : ι × ↥D → ℝ} {τ : ι → Bool}

theorem pinned_mono (h : ∀ ω, g ω ≤ g' ω) : pinned β Λ g J τ ≤ pinned β Λ g' J τ :=
  Weight.expect_mono _ fun _ ↦ h _

theorem pinned_add : pinned β Λ (fun ω ↦ g ω + g' ω) J τ =
    pinned β Λ g J τ + pinned β Λ g' J τ := by
  simp only [pinned_eq, mul_add, sum_add_distrib]

theorem pinned_const_mul (c : ℝ) :
    pinned β Λ (fun ω ↦ c * g ω) J τ = c * pinned β Λ g J τ := by
  simp only [pinned_eq, mul_sum, mul_left_comm]

theorem pinned_const (c : ℝ) : pinned β Λ (fun _ : Config D ↦ c) J τ = c := by
  simp only [pinned_eq, ← sum_mul, Weight.sum_prob, one_mul]

theorem abs_pinned_le {C : ℝ} (h : ∀ ω, |g ω| ≤ C) : |pinned β Λ g J τ| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← pinned_const (β := β) (Λ := Λ) (J := J) (τ := τ) (-C)]
    exact pinned_mono fun ω ↦ (abs_le.mp (h ω)).1
  · rw [← pinned_const (β := β) (Λ := Λ) (J := J) (τ := τ) C]
    exact pinned_mono fun ω ↦ (abs_le.mp (h ω)).2

/-- Jensen's inequality for the exponential under a pinned Gibbs law. -/
theorem exp_pinned_le : Real.exp (pinned β Λ g J τ) ≤
    pinned β Λ (fun ω ↦ Real.exp (g ω)) J τ := by
  rw [pinned_eq, pinned_eq]
  exact convexOn_exp.map_sum_le (fun a _ ↦ Weight.prob_nonneg _ a) (Weight.sum_prob _)
    fun a _ ↦ Set.mem_univ _

/-- For an observable that reads the spins in `U`, the pinned mean reads the pins only at the outer
neighbors of `Λ` and in `U`. -/
theorem pinned_congr {U : Finset ι}
    (hg : ∀ J σ σ', (∀ x ∈ U, σ x = σ' x) → g (J, σ) = g (J, σ')) {τ' : ι → Bool}
    (h : ∀ x ∈ outer D Λ ∪ (U \ Λ), τ x = τ' x) : pinned β Λ g J τ = pinned β Λ g J τ' := by
  rw [pinned_eq, pinned_eq, weights_congr J β fun x hx ↦ h x (mem_union_left _ hx)]
  refine sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine hg _ _ _ fun x hx ↦ ?_
  by_cases hΛ : x ∈ Λ
  · simp [updateFinset, hΛ]
  · simp [updateFinset, hΛ, h x (mem_union_right _ (mem_sdiff.mpr ⟨hx, hΛ⟩))]

/-- The worst boundary is a maximum over finitely many patterns. -/
theorem iSup_pinned_eq {U : Finset ι}
    (hg : ∀ J σ σ', (∀ x ∈ U, σ x = σ' x) → g (J, σ) = g (J, σ')) :
    ⨆ τ, pinned β Λ g J τ =
      ⨆ η : ↥(outer D Λ ∪ (U \ Λ)) → Bool, pinned β Λ g J (updateFinset plus _ η) := by
  unfold iSup
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨τ, rfl⟩
    refine ⟨(outer D Λ ∪ (U \ Λ)).restrict τ, pinned_congr hg fun x hx ↦ ?_⟩
    simp only [updateFinset, dite_eq_left hx, restrict_def]
  · rintro _ ⟨η, rfl⟩
    exact ⟨_, rfl⟩

theorem bddAbove_pinned {C : ℝ} (h : ∀ ω, |g ω| ≤ C) :
    BddAbove (Set.range fun τ ↦ pinned β Λ g J τ) :=
  ⟨C, by rintro _ ⟨τ, rfl⟩; exact (le_abs_self _).trans (abs_pinned_le h)⟩

theorem abs_iSup_pinned_le {C : ℝ} (h : ∀ ω, |g ω| ≤ C) : |⨆ τ, pinned β Λ g J τ| ≤ C :=
  abs_le.mpr ⟨(abs_le.mp (abs_pinned_le h)).1.trans (le_ciSup (bddAbove_pinned h) plus),
    ciSup_le fun _ ↦ (abs_le.mp (abs_pinned_le h)).2⟩

theorem measurable_pinned (hm : Measurable g) (β : ℝ) (Λ : Finset ι) (τ : ι → Bool) [Countable ι] :
    Measurable fun J ↦ pinned β Λ g J τ := by
  simp only [pinned_eq]
  exact measurable_fun_sum _ fun a _ ↦
    ((continuous_prob β Λ a).comp (continuous_id.prodMk continuous_const)).measurable.mul
      (hm.comp (measurable_id.prodMk measurable_const))

theorem measurable_iSup_pinned (hm : Measurable g) {U : Finset ι}
    (hg : ∀ J σ σ', (∀ x ∈ U, σ x = σ' x) → g (J, σ) = g (J, σ')) (β : ℝ) (Λ : Finset ι)
    [Countable ι] : Measurable fun J ↦ ⨆ τ, pinned β Λ g J τ := by
  simp only [iSup_pinned_eq hg]
  exact Measurable.iSup fun η ↦ measurable_pinned hm β Λ _

variable {γ : Measure ℝ} [IsProbabilityMeasure γ] [Countable ι]

theorem integrable_pinned (hm : Measurable g) {C : ℝ} (h : ∀ ω, |g ω| ≤ C) :
    Integrable (fun J ↦ pinned β Λ g J τ) (disorder D γ) :=
  .of_bound (measurable_pinned hm β Λ τ).aestronglyMeasurable C (.of_forall fun _ ↦ abs_pinned_le h)

theorem integrable_iSup_pinned (hm : Measurable g) {C : ℝ} (h : ∀ ω, |g ω| ≤ C) {U : Finset ι}
    (hg : ∀ J σ σ', (∀ x ∈ U, σ x = σ' x) → g (J, σ) = g (J, σ')) :
    Integrable (fun J ↦ ⨆ τ, pinned β Λ g J τ) (disorder D γ) :=
  .of_bound (measurable_iSup_pinned hm hg β Λ).aestronglyMeasurable C
    (.of_forall fun _ ↦ abs_iSup_pinned_le h)

/-- The disorder mean of the worst boundary is at most the sum over boundary patterns. -/
theorem integral_iSup_pinned_le (hm : Measurable g) (h0 : ∀ ω, 0 ≤ g ω) {C E : ℝ}
    (h : ∀ ω, |g ω| ≤ C)
    (hg : ∀ J σ σ', (∀ x ∈ Λ, σ x = σ' x) → g (J, σ) = g (J, σ'))
    (hE : ∀ τ, ∫ J, pinned β Λ g J τ ∂(disorder D γ) ≤ E) :
    ∫ J, ⨆ τ, pinned β Λ g J τ ∂(disorder D γ) ≤ 2 ^ #(outer D Λ) * E := by
  have hn (J : ι × ↥D → ℝ) (τ : ι → Bool) : 0 ≤ pinned β Λ g J τ := by
    rw [← pinned_const (β := β) (Λ := Λ) (J := J) (τ := τ) 0]
    exact pinned_mono h0
  let V := outer D Λ ∪ (Λ \ Λ)
  have hV : Fintype.card (↥V → Bool) = 2 ^ #(outer D Λ) := by simp [V]
  have hle (J : ι × ↥D → ℝ) : ⨆ τ, pinned β Λ g J τ ≤
      ∑ η : ↥V → Bool, pinned β Λ g J (updateFinset plus V η) := by
    rw [iSup_pinned_eq hg]
    exact ciSup_le fun η ↦ single_le_sum (f := fun η ↦ pinned β Λ g J (updateFinset plus V η))
      (fun _ _ ↦ hn _ _) (mem_univ η)
  refine (integral_mono (integrable_iSup_pinned hm h hg)
    (integrable_finsetSum _ fun η _ ↦ integrable_pinned hm h) hle).trans ?_
  rw [integral_finsetSum _ fun η _ ↦ integrable_pinned hm h]
  refine (sum_le_card_nsmul _ _ E fun η _ ↦ hE _).trans_eq ?_
  rw [card_univ, hV, nsmul_eq_mul]
  push_cast
  rfl

end Pinned

variable {γ : Measure ℝ} [IsProbabilityMeasure γ] [Countable ι]
variable {f : Config D → ℝ} {B : Finset (ι × ↥D)} {S : Finset ι} {M K : ℝ} {I Λ : Finset ι}
  {p : ℝ → ℝ} {ρ : ℝ}

/-- The annealed mean of `g` in `Λ` with all pins equal: the couplings are drawn first and then one
sample with these pins. -/
def center (γ : Measure ℝ) [IsProbabilityMeasure γ] (β : ℝ) (Λ : Finset ι) (g : Config D → ℝ) : ℝ :=
  ∫ J, pinned β Λ g J plus ∂(disorder D γ)

namespace IsTest

omit [DecidableEq ι] [Countable ι] in
theorem average_spins (h : IsTest f B S M K) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ)
    (J : ι × ↥D → ℝ) (σ σ' : ι → Bool) (hσ : ∀ x ∈ Λ, σ x = σ' x) :
    average f I (J, σ) = average f I (J, σ') :=
  h.inside_average hI _ _ (fun _ _ _ ↦ rfl) hσ

omit [DecidableEq ι] [Countable ι] in
theorem abs_dev_le (h : IsTest f B S M K) (I : Finset ι) (c : ℝ) (ω : Config D) :
    |average f I ω - c| ≤ M + |c| :=
  (abs_sub _ _).trans (add_le_add (h.abs_average_le I ω) le_rfl)

/-- Two-sided exponential moments at fixed pins, around the common center. -/
theorem integral_cosh_le (h : IsTest f B S M K) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (hI0 : I.Nonempty)
    (β : ℝ) (τ : ι → Bool) (t : ℝ) :
    ∫ J, pinned β Λ (fun ω ↦ Real.exp (t * |average f I ω - center γ β Λ (average f I)|)) J τ
        ∂(disorder D γ) ≤
      2 * Real.exp (t ^ 2 * (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2) / (2 * #I)) := by
  set c := center γ β Λ (average f I) with hc
  set A := average f I
  have hA : Measurable A := (h.continuous_average I).measurable
  have hside (s : ℝ) (hs : s ^ 2 = t ^ 2) :
      Integrable (fun J ↦ pinned β Λ (fun ω ↦ Real.exp (s * (A ω - c))) J τ) (disorder D γ) ∧
      ∫ J, pinned β Λ (fun ω ↦ Real.exp (s * (A ω - c))) J τ ∂(disorder D γ) ≤
        Real.exp (t ^ 2 * (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2) / (2 * #I)) := by
    refine ⟨integrable_pinned (by fun_prop) (C := Real.exp (|s| * (M + |c|))) fun ω ↦ ?_, ?_⟩
    · rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h.abs_dev_le I c ω) (abs_nonneg s)
    · have h1 := h.integral_exp_le hp hρ hγ hI hI0 β τ s
      rw [hs] at h1
      have he (J : ι × ↥D → ℝ) : pinned β Λ (fun ω ↦ Real.exp (s * (A ω - c))) J τ =
          Real.exp (-(s * c)) * pinned β Λ (fun ω ↦ Real.exp (s * A ω)) J τ := by
        rw [← pinned_const_mul]
        congr 1
        funext ω
        rw [← Real.exp_add]
        ring_nf
      simp only [he]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
      change Real.exp (-(s * c)) * (Real.exp (s * c) * _) = _
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  obtain ⟨i1, h1⟩ := hside t rfl
  obtain ⟨i2, h2⟩ := hside (-t) (by ring)
  have hle (J : ι × ↥D → ℝ) : pinned β Λ (fun ω ↦ Real.exp (t * |A ω - c|)) J τ ≤
      pinned β Λ (fun ω ↦ Real.exp (t * (A ω - c))) J τ +
        pinned β Λ (fun ω ↦ Real.exp (-t * (A ω - c))) J τ := by
    rw [← pinned_add]
    refine pinned_mono fun ω ↦ ?_
    rcases abs_choice (A ω - c) with e | e <;> rw [e]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hi : Integrable (fun J ↦ pinned β Λ (fun ω ↦ Real.exp (t * |A ω - c|)) J τ)
      (disorder D γ) := by
    refine integrable_pinned (by fun_prop) (C := Real.exp (|t| * (M + |c|))) fun ω ↦ ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self t) (h.abs_dev_le I c ω) (abs_nonneg _)
      (abs_nonneg t))
  refine (integral_mono hi (i1.add i2) hle).trans ?_
  rw [integral_add' i1 i2, two_mul]
  exact add_le_add h1 h2

/-- **Exponential moments of the worst boundary.** The pins may depend on all of the couplings. -/
theorem integral_exp_iSup_le (h : IsTest f B S M K) (hp : IsLaw γ p ρ) (hρ : 0 < ρ)
    (hγ : γ.map (fun x ↦ -x) = γ) (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) (hI0 : I.Nonempty)
    (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ J, Real.exp (t * ⨆ τ, pinned β Λ
        (fun ω ↦ |average f I ω - center γ β Λ (average f I)|) J τ) ∂(disorder D γ) ≤
      2 ^ (#(outer D Λ) + 1) *
        Real.exp (t ^ 2 * (#B * K ^ 2 / ρ + (#S : ℝ) ^ 2 * M ^ 2) / (2 * #I)) := by
  set c := center γ β Λ (average f I)
  have hA : Measurable (average f I) := (h.continuous_average I).measurable
  have hb (ω : Config D) : |(|average f I ω - c|)| ≤ M + |c| := by
    rw [abs_abs]
    exact h.abs_dev_le I c ω
  have hs (J : ι × ↥D → ℝ) (σ σ' : ι → Bool) (hσ : ∀ x ∈ Λ, σ x = σ' x) :=
    h.average_spins hI J σ σ' hσ
  have hexp (ω : Config D) : |Real.exp (t * |average f I ω - c|)| ≤ Real.exp (t * (M + |c|)) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.abs_dev_le I c ω) ht)
  have hspin (J : ι × ↥D → ℝ) (σ σ' : ι → Bool) (hσ : ∀ x ∈ Λ, σ x = σ' x) :
      Real.exp (t * |average f I (J, σ) - c|) = Real.exp (t * |average f I (J, σ') - c|) := by
    rw [hs J σ σ' hσ]
  have h1 := integral_iSup_pinned_le (γ := γ) (β := β) (Λ := Λ)
    (g := fun ω ↦ Real.exp (t * |average f I ω - c|)) (by fun_prop)
    (fun ω ↦ (Real.exp_pos _).le) hexp hspin (fun τ ↦ h.integral_cosh_le hp hρ hγ hI hI0 β τ t)
  rw [pow_succ, mul_assoc]
  refine le_trans (integral_mono_of_nonneg (.of_forall fun J ↦ (Real.exp_pos _).le)
    (integrable_iSup_pinned (by fun_prop) hexp hspin) (.of_forall fun J ↦ ?_)) h1
  obtain ⟨τ, hτ⟩ : ∃ τ, pinned β Λ (fun ω ↦ |average f I ω - c|) J τ =
      ⨆ τ, pinned β Λ (fun ω ↦ |average f I ω - c|) J τ := by
    rw [iSup_pinned_eq (U := Λ) fun J σ σ' hσ ↦ by rw [hs J σ σ' hσ]]
    obtain ⟨η, hη⟩ := exists_eq_ciSup_of_finite
      (f := fun η ↦ pinned β Λ (fun ω ↦ |average f I ω - c|) J
        (updateFinset plus (outer D Λ ∪ (Λ \ Λ)) η))
    exact ⟨_, hη⟩
  beta_reduce
  rw [← hτ, ← pinned_const_mul]
  exact exp_pinned_le.trans (le_ciSup (bddAbove_pinned hexp) τ)

end IsTest
end StatMech.SpinGlass
