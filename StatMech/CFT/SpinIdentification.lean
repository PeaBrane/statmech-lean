module

public import StatMech.Potts.SpinScaling
public import StatMech.CFT.Fusion
public import StatMech.CFT.Lens
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases

/-!
# Identifying a three-state spin limit from reduced amplitudes and fusion

Use the sign of FK probabilities to select the three-point coefficient.
Move separated quadruples into the closed lens by permuting the insertions,
and use continuity at its boundary. The chiral comparison charts are needed
only from order five, and only on one representative of each charge orbit.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open FourSpin

variable {M : ℕ → SpinMesh} {F G : Correlations} {g g' : ℝ}

def threeFactor (x : Fin 3 → ℂ) : ℝ :=
  (‖x 0 - x 1‖ * ‖x 0 - x 2‖ * ‖x 1 - x 2‖) ^ ((-2 : ℝ) / 15)

theorem threeFactor_pos {x : Fin 3 → ℂ} (hx : Function.Injective x) : 0 < threeFactor x :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos
    (norm_sub_pos_iff.mpr (hx.ne (by decide))) (norm_sub_pos_iff.mpr (hx.ne (by decide))))
    (norm_sub_pos_iff.mpr (hx.ne (by decide)))) _

def ThreeForm (F : Correlations) (g : ℝ) : Prop :=
  ∀ x : Fin 3 → ℂ, Function.Injective x → F 3 (fun _ ↦ true) x = ↑(g * threeFactor x)

theorem SpinLimit.amplitude_nonneg (h : SpinLimit M F) (hf : ThreeForm F g) : 0 ≤ g := by
  let x := fun i : Fin 3 ↦ (i.val : ℂ)
  have hx : Function.Injective x := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℂ) hij)
  have hp := h.nonneg (fun _ ↦ true) hx
  rw [hf x hx, Complex.ofReal_re] at hp
  exact nonneg_of_mul_nonneg_left hp (threeFactor_pos hx)

theorem SpinLimit.amplitude_eq (h : SpinLimit M F) (hf : ThreeForm F g)
    (hpos : 0 ≤ g') (hsq : g ^ 2 = g' ^ 2) : g = g' := by
  have hg := h.amplitude_nonneg hf
  nlinarith

/-- Equal-charge pairs 01|23, 02|13 and 03|12, respectively. -/
def fourWord : Fin 3 → Fin 4 → Bool :=
  ![![true,true,false,false], ![true,false,true,false], ![true,false,false,true]]

variable {U V : Fin 3 → ℂ → ℂ}

/-- Position of the second insertion in the chart sending the other three to 0, 1, ∞. -/
def spinRatio (x : Fin 4 → ℂ) : ℂ :=
  ((x 0 - x 1) * (x 2 - x 3)) / ((x 0 - x 2) * (x 1 - x 3))

/-- Common choice of the kinematic normalization of the three reduced functions. -/
structure FourCharts where
  factor : (Fin 4 → ℂ) → ℂ
  nonzero : ∀ x, Function.Injective x → factor x ≠ 0

def FourCharts.primary : FourCharts where
  factor x := ↑(‖(x 0 - x 2) * (x 1 - x 3)‖ ^ ((-4 : ℝ) / 15))
  nonzero x hx := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide)))
      (sub_ne_zero.mpr (hx.ne (by decide))))) _).ne'

structure FourForm (C : FourCharts) (F : Correlations) (U : Fin 3 → ℂ → ℂ) : Prop where
  continuous : ∀ i, ContinuousOn (F 4 (fourWord i)) {x | Function.Injective x}
  value : ∀ i x, Function.Injective x → spinRatio x ∈ lens →
    F 4 (fourWord i) x = C.factor x * U i (spinRatio x)

/-- Exactly the comparison inputs still required above order four. -/
def HigherFusion (F G : Correlations) (g : ℝ) : Prop :=
  ∀ n : ℕ, 4 < n + 1 → ∀ s : Fin (n + 1) → Bool, s 0 = true → ∑ i, clock (s i) = 0 →
    ∃ A : ChiralAtlas (fun z ↦ F (n + 1) s z - G (n + 1) s z),
      A.Dilation (-((n + 1 : ℕ) : ℝ) / 15) ∧
      ∀ p ∈ pairs (n + 1), ∀ y, y p.1 = y p.2 →
        (∀ q ∈ pairs (n + 1), y q.1 = y q.2 → q = p) →
        PairExpansion F G (g : ℂ) s A.length p y

theorem SpinLimit.unique_of_higherFusion (h : SpinLimit M F) (hg : SpinLaws G)
    (hlow : ∀ k ≤ 4, Agree F G k) (charts : HigherFusion F G g) :
    ∀ k, Agree F G k := by
  apply h.unique hg hlow
  intro n hn ih s hs hz x b _ hb ha
  obtain ⟨A, hd, hp⟩ := charts n hn s hs hz
  have hr : RamifiedPairs s A.length :=
    fun p h y hy hu ↦ (hp p h y hy hu).ramified (ih n (Nat.lt_succ_self _)) hy
  exact ⟨_, A.branches x hb, A.bounds hd.homogeneous hr.pairBounds hb ha⟩

private theorem mem_lens_closure {z : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖1 - z‖ ≤ 1) :
    z ∈ closure lens := by
  let K := Metric.closedBall (0 : ℂ) 1 ∩ Metric.closedBall (1 : ℂ) 1
  have hc : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hi : interior K = lens := by
    unfold K
    rw [interior_inter, interior_closedBall _ one_ne_zero, interior_closedBall _ one_ne_zero]
    ext w
    simp [lens, Metric.mem_ball, dist_eq_norm, norm_sub_rev (1 : ℂ) w]
  have hn : (interior K).Nonempty := by
    rw [hi]
    exact ⟨_, real_in_lens (by norm_num : (0 : ℝ) < 1/2) (by norm_num)⟩
  rw [← hi, hc.closure_interior_eq_closure_of_nonempty_interior hn]
  apply subset_closure
  simpa [K, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev (1 : ℂ) z] using And.intro hz hw

private theorem ratio_den_ne {x : Fin 4 → ℂ} (hx : Function.Injective x) :
    (x 0 - x 2) * (x 1 - x 3) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide))) (sub_ne_zero.mpr (hx.ne (by decide)))

/-- At a tie of the largest distance products, vary only the fourth point.
The inverse cross ratio is regular there since the four points are distinct. -/
theorem spinRatio_approach {x : Fin 4 → ℂ} (hx : Function.Injective x)
    (hc : spinRatio x ∈ closure lens) :
    x ∈ closure {y | Function.Injective y ∧ spinRatio y ∈ lens} := by
  let r := spinRatio x
  let D (z : ℂ) := (x 0 - x 1) - z * (x 0 - x 2)
  let N (z : ℂ) := (x 0 - x 1) * x 2 - z * (x 0 - x 2) * x 1
  let w (z : ℂ) := N z / D z
  let y (z : ℂ) := Function.update x 3 (w z)
  have hr : r * ((x 0 - x 2) * (x 1 - x 3)) = (x 0 - x 1) * (x 2 - x 3) :=
    div_mul_cancel₀ _ (ratio_den_ne hx)
  have hd : D r ≠ 0 := by
    intro he
    apply mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 4) ≠ 1)))
      (sub_ne_zero.mpr (hx.ne (by decide : (1 : Fin 4) ≠ 2)))
    unfold D at he
    linear_combination hr + (x 1 - x 3) * he
  have hw : w r = x 3 := by
    apply (div_eq_iff hd).mpr
    unfold N D
    linear_combination -hr
  have ht : Tendsto y (𝓝 r) (𝓝 x) := by
    have h : ContinuousAt w r := ContinuousAt.div (by unfold N; fun_prop)
      (by unfold D; fun_prop) hd
    simpa [y, hw] using (tendsto_const_nhds (x := x)).update 3 h.tendsto
  have hj : ∀ᶠ z in 𝓝 r, Function.Injective (y z) := by
    have hn (i j : Fin 4) : ∀ᶠ z in 𝓝 r, y z i = y z j → i = j := by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ _ ↦ h
      have hu := ((tendsto_pi_nhds.mp ht i).sub
        (tendsto_pi_nhds.mp ht j)).eventually_ne (sub_ne_zero.mpr (hx.ne h))
      exact hu.mono fun _ h₀ h₁ ↦ (h₀ (sub_eq_zero.mpr h₁)).elim
    filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr (hn i)] with z hz
    exact fun {i j} ↦ hz i j
  have : (𝓝[lens] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hD : Continuous D := by unfold D; fun_prop
  apply mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := lens)))
  filter_upwards [self_mem_nhdsWithin, hj.filter_mono nhdsWithin_le_nhds,
    (hD.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds] with z hz hy hd'
  have he : spinRatio (y z) = z := by
    apply (div_eq_iff (ratio_den_ne hy)).mpr
    simp [y, Function.update_of_ne]
    have hw' : w z * D z = N z := div_mul_cancel₀ _ hd'
    unfold D N at hw'
    linear_combination -hw'
  exact ⟨hy, he.symm ▸ hz⟩

private theorem ratio_closed {x : Fin 4 → ℂ} (hx : Function.Injective x)
    (h₁ : ‖(x 0 - x 1) * (x 2 - x 3)‖ ≤ ‖(x 0 - x 2) * (x 1 - x 3)‖)
    (h₂ : ‖(x 0 - x 3) * (x 1 - x 2)‖ ≤ ‖(x 0 - x 2) * (x 1 - x 3)‖) :
    spinRatio x ∈ closure lens := by
  have hd := ratio_den_ne hx
  have he : 1 - spinRatio x =
      ((x 0 - x 3) * (x 1 - x 2)) / ((x 0 - x 2) * (x 1 - x 3)) := by
    rw [spinRatio, one_sub_div hd]
    congr 1
    ring
  apply mem_lens_closure
  · rw [spinRatio, norm_div]
    exact (div_le_one (norm_pos_iff.mpr hd)).mpr h₁
  rw [he, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hd)).mpr h₂

/-- Put the largest of the three distance products in the denominator,
retaining the actual induced charge order. -/
theorem permute_to_lens {x : Fin 4 → ℂ} (hx : Function.Injective x) :
    ∃ (e : Equiv.Perm (Fin 4)) (i : Fin 3),
      fourWord 0 ∘ e = fourWord i ∧ spinRatio (x ∘ e) ∈ closure lens := by
  let p := ‖(x 0 - x 1) * (x 2 - x 3)‖
  let q := ‖(x 0 - x 2) * (x 1 - x 3)‖
  let r := ‖(x 0 - x 3) * (x 1 - x 2)‖
  by_cases h : p ≤ q ∧ r ≤ q
  · exact ⟨Equiv.refl _, 0, rfl, ratio_closed hx h.1 h.2⟩
  by_cases h' : q ≤ p ∧ r ≤ p
  · let e : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    refine ⟨e, 1, ?_, ratio_closed (hx.comp e.injective) h'.1 ?_⟩
    · funext i
      fin_cases i <;> rfl
    change ‖(x 0 - x 3) * (x 2 - x 1)‖ ≤ p
    rw [norm_mul, norm_sub_rev (x 2), ← norm_mul]
    exact h'.2
  have hm : p ≤ r ∧ q ≤ r := by grind
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
  refine ⟨e, 2, ?_, ratio_closed (hx.comp e.injective) ?_ ?_⟩
  · funext i
    fin_cases i <;> rfl
  · change ‖(x 0 - x 2) * (x 3 - x 1)‖ ≤ ‖(x 0 - x 3) * (x 2 - x 1)‖
    simpa only [q, r, norm_mul, norm_sub_rev (x 1) (x 3), norm_sub_rev (x 1) (x 2)] using hm.2
  change p ≤ ‖(x 0 - x 3) * (x 2 - x 1)‖
  rw [norm_mul, norm_sub_rev (x 2), ← norm_mul]
  exact hm.1

variable {C : FourCharts}

/-- Recover the real amplitude directly from a fixed separated triple. -/
theorem SpinLimit.three_amplitude_limit (h : SpinLimit M F) (hf : ThreeForm F g)
    {x : Fin 3 → ℂ} (hx : Function.Injective x) :
    Tendsto (fun k ↦ (M k).event 3 (fun A ↦
        (M k).linked (x 0) (x 1) A ∧ (M k).linked (x 0) (x 2) A) / threeFactor x)
      atTop (𝓝 g) := by
  have ht := (h.triple true hx).div_const (threeFactor x)
  rwa [hf x hx, Complex.ofReal_re, mul_div_cancel_right₀ _ (threeFactor_pos hx).ne'] at ht

/-- A chart value is the normalized limit of a finite FK event, for any of
the three orders. The normalization here includes the kinematic factor. -/
theorem SpinLimit.four_reduced_limit (h : SpinLimit M F) (hf : FourForm C F U)
    (i : Fin 3) {x : Fin 4 → ℂ} (hx : Function.Injective x) (hz : spinRatio x ∈ lens) :
    Tendsto (fun k ↦ ((M k).event 4 ((M k).balanced (fourWord i) x) : ℂ) / C.factor x)
      atTop (𝓝 (U i (spinRatio x))) := by
  have ht := (h.balanced (fourWord i) hx).ofReal.div_const (C.factor x)
  rwa [h.real _ hx, hf.value i x hx hz, mul_div_cancel_left₀ _ (C.nonzero x hx)] at ht

theorem FourForm.agree (hf : FourForm C F U) (hg : FourForm C G V)
    (hf' : SpinLaws F) (hg' : SpinLaws G) (he : ∀ i z, z ∈ lens → U i z = V i z)
    (x : Fin 4 → ℂ) (hx : Function.Injective x) : F 4 (fourWord 0) x = G 4 (fourWord 0) x := by
  obtain ⟨e,i,hi,hc⟩ := permute_to_lens hx
  rw [← hf'.permute _ hx e, ← hg'.permute _ hx e, hi]
  let S := {y | Function.Injective y ∧ spinRatio y ∈ lens}
  have hS : Set.EqOn (F 4 (fourWord i)) (G 4 (fourWord i)) S := by
    intro y hy
    rw [hf.value i y hy.1 hy.2, hg.value i y hy.1 hy.2, he i _ hy.2]
  have hn : (𝓝[S] (x ∘ e)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (spinRatio_approach (hx.comp e.injective) hc)
  have hsub : S ⊆ {y | Function.Injective y} := fun _ hy ↦ hy.1
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuous i _ (hx.comp e.injective)).mono_left (nhdsWithin_mono _ hsub))
    ((hg.continuous i _ (hx.comp e.injective)).mono_left (nhdsWithin_mono _ hsub))
    (hS.eventuallyEq_of_mem self_mem_nhdsWithin)

/-- Identification of all separated clock moments. Convergence, the covariant
three- and four-point forms, the reduced functions and the chiral comparison
data remain explicit inputs. No analytic comparison chart is assumed for k ≤ 4. -/
theorem SpinLimit.identify (h : SpinLimit M F) (hp : PairScaling M) (hg : SpinLaws G)
    (hb : SpinBase G) (hf₃ : ThreeForm F g) (hg₃ : ThreeForm G g')
    (hpos : 0 ≤ g') (hsq : g ^ 2 = g' ^ 2) (hf₄ : FourForm C F U) (hg₄ : FourForm C G V)
    (he : ∀ i z, z ∈ lens → U i z = V i z) (charts : HigherFusion F G g) :
    ∀ k, Agree F G k := by
  apply h.unique_of_higherFusion hg _ charts
  refine h.laws.agree_four hg ((h.base hp).agree hb) ?_ (hf₄.agree hg₄ h.laws hg he)
  intro x hx
  rw [hf₃ x hx, hg₃ x hx, h.amplitude_eq hf₃ hpos hsq]

end StatMech.ThreeState
