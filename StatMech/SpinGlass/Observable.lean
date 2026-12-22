module

public import StatMech.SpinGlass.Gauge
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Local observables and their spatial averages

A test is bounded, reads finitely many spins, and is Lipschitz in finitely many couplings. Its
averages over translates are Lipschitz in all the couplings with a constant that shrinks like the
square root of the number of translates, and changing the sample at one site moves them by little.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset Function
namespace StatMech.SpinGlass

variable {ι : Type*} [AddCommGroup ι] {D : Finset ι}

/-- The quantitative form of a local test: bounded by `M`, reading the spins in `S`, and
`K`-Lipschitz in the couplings of the bonds in `B`, all of whose ends lie in `S`. -/
structure IsTest (f : Config D → ℝ) (B : Finset (ι × ↥D)) (S : Finset ι) (M K : ℝ) : Prop where
  bound : ∀ ω, |f ω| ≤ M
  spins : ∀ J σ σ', (∀ x ∈ S, σ x = σ' x) → f (J, σ) = f (J, σ')
  lipschitz : ∀ J J' σ, |f (J, σ) - f (J', σ)| ≤ K * √(∑ e ∈ B, (J e - J' e) ^ 2)
  ends : ∀ e ∈ B, e.1 ∈ S ∧ e.1 + e.2 ∈ S

theorem LocalLipschitz.exists_isTest {f : Config D → ℝ} (h : LocalLipschitz f) :
    ∃ B S M K, IsTest f B S M K := by
  classical
  obtain ⟨B, S, M, K, h1, h2, h3⟩ := h
  refine ⟨B, S ∪ B.image (fun e ↦ e.1) ∪ B.image (fun e ↦ e.1 + e.2), M, K, h1,
    fun J σ σ' h ↦ h2 J σ σ' fun x hx ↦ h x (by simp [hx]), h3, fun e he ↦ ⟨?_, ?_⟩⟩
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he))
  · exact mem_union_right _ (mem_image_of_mem (fun e : ι × ↥D ↦ e.1 + e.2) he)

namespace IsTest

variable {f : Config D → ℝ} {B : Finset (ι × ↥D)} {S : Finset ι} {M K : ℝ}

theorem localLipschitz (h : IsTest f B S M K) : LocalLipschitz f :=
  ⟨B, S, M, K, h.bound, h.spins, h.lipschitz⟩

theorem nonneg (h : IsTest f B S M K) : 0 ≤ M := (abs_nonneg _).trans (h.bound (0, plus))

/-- A test does not change when its spins and couplings do not. -/
theorem congr (h : IsTest f B S M K) {ω ω' : Config D} (hB : ∀ e ∈ B, ω.1 e = ω'.1 e)
    (hS : ∀ x ∈ S, ω.2 x = ω'.2 x) : f ω = f ω' := by
  refine (h.spins ω.1 ω.2 ω'.2 hS).trans (sub_eq_zero.mp (abs_nonpos_iff.mp ?_))
  refine (h.lipschitz _ _ _).trans_eq ?_
  rw [sum_eq_zero fun e he ↦ by rw [hB e he, sub_self, sq, zero_mul], Real.sqrt_zero, mul_zero]

theorem continuous_left (h : IsTest f B S M K) (σ : ι → Bool) : Continuous fun J ↦ f (J, σ) := by
  refine continuous_iff_continuousAt.mpr fun J ↦ ?_
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous fun J' : ι × ↥D → ℝ ↦ K * √(∑ e ∈ B, (J' e - J e) ^ 2) := by fun_prop
  have h0 := hc.tendsto J
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    Real.sqrt_zero, mul_zero] at h0
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun J' ↦ h.lipschitz J' J σ) h0

theorem continuous (h : IsTest f B S M K) : Continuous f := by
  classical
  let G : (ι × ↥D → ℝ) × (↥S → Bool) → ℝ := fun z ↦ f (z.1, updateFinset plus S z.2)
  have hG : Continuous G := continuous_prod_of_discrete_right.mpr fun a ↦
    h.continuous_left (updateFinset plus S a)
  have he : f = G ∘ fun ω ↦ (ω.1, S.restrict ω.2) := by
    funext ω
    exact h.spins ω.1 _ _ fun x hx ↦ by simp [updateFinset, hx]
  rw [he]
  exact hG.comp (continuous_fst.prodMk (S.continuous_restrict.comp continuous_snd))

variable {I : Finset ι}

theorem continuous_average (h : IsTest f B S M K) (I : Finset ι) : Continuous (average f I) := by
  unfold average
  exact continuous_const.mul (continuous_finsetSum _ fun x _ ↦ h.continuous.comp
    (continuous_shift x))

theorem abs_average_le (h : IsTest f B S M K) (I : Finset ι) (ω : Config D) :
    |average f I ω| ≤ M := by
  unfold average
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hs : |∑ x ∈ I, f (shift x ω)| ≤ #I * M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ h.bound _).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simpa using h.nonneg
  · have hp : (0 : ℝ) < #I := Nat.cast_pos.mpr hI.card_pos
    exact (inv_mul_le_iff₀ hp).mpr hs

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- If all translated supports lie in `Λ`, the average reads only what is inside `Λ`. -/
theorem inside_average (h : IsTest f B S M K) {Λ : Finset ι}
    (hI : ∀ x ∈ I, ∀ y ∈ S, y + x ∈ Λ) : Inside Λ (average f I) := by
  intro ω ω' hJ hσ
  unfold average
  congr 1
  refine sum_congr rfl fun x hx ↦ h.congr (fun e he ↦ ?_) fun y hy ↦ hσ _ (hI x hx y hy)
  refine hJ (e.1 + x, e.2) (hI x hx _ (h.ends e he).1) ?_
  have := hI x hx _ (h.ends e he).2
  rwa [add_right_comm] at this

/-- The average over `I` is Lipschitz in the couplings with constant `|K| √(|B| / |I|)`. -/
theorem average_lipschitz (h : IsTest f B S M K) (T : Finset (ι × ↥D))
    (hT : ∀ x ∈ I, ∀ e ∈ B, (e.1 + x, e.2) ∈ T) (J J' : ι × ↥D → ℝ) (σ : ι → Bool) :
    |average f I (J, σ) - average f I (J', σ)| ≤
      |K| * √(#B / #I) * √(∑ e ∈ T, (J e - J' e) ^ 2) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [average]
  have hp : (0 : ℝ) < #I := Nat.cast_pos.mpr hI.card_pos
  set X := ∑ e ∈ T, (J e - J' e) ^ 2
  have hX : 0 ≤ X := sum_nonneg fun _ _ ↦ sq_nonneg _
  let A (x : ι) : ℝ := ∑ e ∈ B, (J (e.1 + x, e.2) - J' (e.1 + x, e.2)) ^ 2
  have hA (x : ι) : 0 ≤ A x := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 (x : ι) : |f (shift x (J, σ)) - f (shift x (J', σ))| ≤ |K| * √(A x) :=
    (h.lipschitz _ _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _))
  have h2 : ∑ x ∈ I, A x ≤ #B * X := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e he ↦ ?_
    have hinj : Set.InjOn (fun x : ι ↦ (e.1 + x, e.2)) I := fun x _ y _ hxy ↦
      add_left_cancel (congrArg Prod.fst hxy)
    rw [← sum_image (f := fun i ↦ (J i - J' i) ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun x hx ↦ hT x hx e he)
      fun _ _ _ ↦ sq_nonneg _
  have h3 : ∑ x ∈ I, √(A x) ≤ √(#I * (#B * X)) := by
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    refine le_trans (sum_le_sum fun x _ ↦ (Real.sq_sqrt (hA x)).le) h2
  have h4 : |average f I (J, σ) - average f I (J', σ)| ≤
      (#I : ℝ)⁻¹ * (|K| * √(#I * (#B * X))) := by
    unfold average
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (inv_pos.mpr hp).le
    refine (sum_le_sum fun x _ ↦ h1 x).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg K)
  refine h4.trans_eq ?_
  have h5 : √(#I * (#B * X)) = #I * (√(#B / #I) * √X) := by
    rw [← Real.sqrt_mul (by positivity), show #I * (#B * X) = (#I : ℝ) ^ 2 * (#B / #I * X) by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
  rw [h5]
  field_simp

/-- The number of translates that read the site `i`. -/
def hits (S I : Finset ι) (i : ι) : ℕ := #{x ∈ I | i - x ∈ S}

theorem sum_hits_sq_le (S I Λ : Finset ι) :
    ∑ i : ↥Λ, (hits S I i : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 * #I := by
  have h1 (i : ι) : hits S I i ≤ #S := by
    refine card_le_card_of_injOn (fun x ↦ i - x) (fun x hx ↦ (mem_filter.mp hx).2) ?_
    exact fun x _ y _ h ↦ sub_right_injective h
  have h2 : ∑ i ∈ Λ, hits S I i ≤ #S * #I := by
    unfold hits
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ ↦ ?_
    rw [← card_filter]
    refine card_le_card_of_injOn (fun i ↦ i - x) (fun i hi ↦ (mem_filter.mp hi).2) ?_
    exact fun i _ j _ h ↦ sub_left_injective h
  rw [sum_coe_sort Λ fun i ↦ (hits S I i : ℝ) ^ 2]
  calc
    _ ≤ ∑ i ∈ Λ, (#S : ℝ) * hits S I i := sum_le_sum fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h1 i)) (Nat.cast_nonneg _)
    _ = #S * ((∑ i ∈ Λ, hits S I i : ℕ) : ℝ) := by rw [← mul_sum]; push_cast; rfl
    _ ≤ #S * ((#S * #I : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2) (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

/-- Changing the gauged sample at one site moves the average by at most `2 M / |I|` for each
translate that reads the site. -/
theorem average_flip (h : IsTest f B S M K) (I : Finset ι) {σ σ' : ι → Bool} {i : ι}
    (hσ : ∀ x, x ≠ i → σ x = σ' x) (J : ι × ↥D → ℝ) :
    |average f I (twist σ J, σ) - average f I (twist σ' J, σ')| ≤ 2 * M / #I * hits S I i := by
  unfold average
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    div_mul_eq_mul_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h0 (x : ι) (hx : i - x ∉ S) :
      f (shift x (twist σ J, σ)) = f (shift x (twist σ' J, σ')) := by
    have hne {y : ι} (hy : y ∈ S) : y + x ≠ i := fun e ↦ hx (by rwa [← e, add_sub_cancel_right])
    refine h.congr (fun e he ↦ ?_) fun y hy ↦ hσ _ (hne hy)
    have h1 := hσ _ (hne (h.ends e he).1)
    have h2 := hσ _ (hne (h.ends e he).2)
    rw [add_right_comm] at h2
    simp only [shift, twist, link, h1, h2]
  calc
    _ ≤ ∑ x ∈ I, if i - x ∈ S then 2 * M else 0 := by
      refine sum_le_sum fun x _ ↦ ?_
      split
      · refine (abs_sub _ _).trans ?_
        linarith [h.bound (shift x (twist σ J, σ)), h.bound (shift x (twist σ' J, σ'))]
      · rw [h0 x ‹_›, sub_self, abs_zero]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, hits, mul_comm]

end IsTest
end StatMech.SpinGlass
