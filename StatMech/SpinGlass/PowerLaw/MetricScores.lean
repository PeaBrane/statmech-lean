module

public import StatMech.SpinGlass.PowerLaw.MetricData
public import StatMech.SpinGlass.PowerLaw.CrossMask

/-!
# Terminal blocks from bounded edge scores

This is the terminal-block argument from Pei, *Power-law spin-glass order on positive-density
sets without moment assumptions*, following ChatGPT and Chan (QRS df3c65a, §8.2). The input is the
annealed version of the single-edge inequality of `terminalResponse_integral` in `Rough`.
Only the scores need be bounded. The sampled spin can depend on all of them.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace StatMech.SpinGlass.PowerLaw.Metric

/-- A joint sample of a spin and the scores for one block. Store each unordered edge
in one direction and pad the other direction with zero. This also forces a zero diagonal.
The response relates these samples to the given annealed law of a replica pair. -/
structure ScoreWitness {V : Type*} [Fintype V] [DecidableEq V] (μ : Law V)
    (A : Finset V) (a : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  prob : IsProbabilityMeasure P
  σ : Ω → (↥A → Bool)
  σmeas : ∀ i, Measurable (fun ω ↦ σ ω i)
  Z : (↥A × ↥A) → Ω → ℝ
  meas : ∀ e, Measurable (Z e)
  indep : iIndepFun Z P
  centered : ∀ e, (∫ ω, Z e ω ∂P) = 0
  bounded : ∀ e ω, |Z e ω| ≤ 1
  oriented : ∀ i j, Z (i, j) = 0 ∨ Z (j, i) = 0
  response : ∀ i j : ↥A, i ≠ j →
    a * (1 - μ.expect (fun s ↦
      (Tilt.sign (s.1 i) * Tilt.sign (s.2 i)) * (Tilt.sign (s.1 j) * Tilt.sign (s.2 j)))) ≤
      ∫ ω, (Z (i, j) ω + Z (j, i) ω) * (Tilt.sign (σ ω i) * Tilt.sign (σ ω j)) ∂P

section Concentration

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem abs_pairSign (x y : Bool) : |Tilt.sign x * Tilt.sign y| = 1 := by
  cases x <;> cases y <;> norm_num [Tilt.sign]

private def signedTotal [Fintype I] (Z : I × I → Ω → ℝ) (u : I → Bool) (ω : Ω) : ℝ :=
  ∑ e, Z e ω * (Tilt.sign (u e.1) * Tilt.sign (u e.2))

private theorem signedTotal_mgf [Fintype I] {Z : I × I → Ω → ℝ}
    (hm : ∀ e, Measurable (Z e)) (hi : iIndepFun Z P)
    (hc : ∀ e, (∫ ω, Z e ω ∂P) = 0) (hb : ∀ e ω, |Z e ω| ≤ 1) (u : I → Bool) :
    HasSubgaussianMGF (signedTotal Z u) ((Fintype.card I : ℝ≥0) ^ 2) P := by
  let Y (e : I × I) (x : ℝ) := x * (Tilt.sign (u e.1) * Tilt.sign (u e.2))
  have hy (e : I × I) : Measurable (Y e) := measurable_id.mul_const _
  have mgf (e : I × I) : HasSubgaussianMGF (Y e ∘ Z e) 1 P := by
    have hI : ∀ᵐ ω ∂P, (Y e ∘ Z e) ω ∈ Set.Icc (-1) 1 := by
      refine ae_of_all _ fun ω ↦ abs_le.mp ?_
      dsimp only [Function.comp_apply, Y]
      rw [abs_mul, abs_pairSign, mul_one]
      exact hb e ω
    have hz : (∫ ω, (Y e ∘ Z e) ω ∂P) = 0 := by
      simp only [Function.comp_apply, Y, integral_mul_const, hc, zero_mul]
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hy e).comp (hm e)).aemeasurable hI hz
    have hvar : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = 1 := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs]
    rwa [hvar] at h
  have h := HasSubgaussianMGF.sum_of_iIndepFun (hi.comp Y hy) (s := univ)
    (c := fun _ ↦ 1) (fun e _ ↦ mgf e)
  unfold signedTotal
  simpa [Fintype.card_prod, Y, sq] using h

/-- Integrability of the finite maximum lets us compare a random choice of test with it. -/
private theorem chosen_test_le {S : Type*} [Fintype S] [Nonempty S] (X : S → Ω → ℝ)
    {k : ℕ} (hk : 0 < k) (hcard : Fintype.card S = 2 ^ k)
    (hX : ∀ s, HasSubgaussianMGF (X s) ((k : ℝ≥0) ^ 2) P) (σ : Ω → S)
    (hσ : Integrable (fun ω ↦ X (σ ω) ω) P) :
    (∫ ω, X (σ ω) ω ∂P) ≤ 3 * k * √(k : ℝ) := by
  have hint : Integrable (fun ω ↦ ⨆ i, |X i ω|) P := by
    have hsum := integrable_finsetSum univ (fun i _ ↦ (hX i).integrable.abs)
    have hm : AEMeasurable (fun ω ↦ ⨆ i, |X i ω|) P :=
      AEMeasurable.iSup (fun i ↦ (hX i).integrable.abs.aemeasurable)
    refine hsum.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨i, he⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ |X i ω|)
    rw [← he, Real.norm_eq_abs, abs_abs]
    exact single_le_sum (f := fun j ↦ |X j ω|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have hmax := CrossMask.integral_max_abs_le X hX hk hcard
    (t := (√(k : ℝ))⁻¹) (by positivity) (by
      simp only [NNReal.coe_pow, NNReal.coe_natCast, inv_pow, sq_sqrt (Nat.cast_nonneg _)]
      have hpos : 0 < (k : ℝ) := by positivity
      field_simp)
  rw [inv_mul_le_iff₀ (by positivity), mul_comm] at hmax
  refine (integral_mono hσ hint (fun ω ↦ ?_)).trans hmax
  exact (le_abs_self _).trans
    (le_ciSup (Set.finite_range (fun i ↦ |X i ω|)).bddAbove (σ ω))

end Concentration

section Replica

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset V}

private def pairDeficit (μ : Law V) (i j : V) : ℝ :=
  1 - μ.expect (fun s ↦
    (Tilt.sign (s.1 i) * Tilt.sign (s.2 i)) * (Tilt.sign (s.1 j) * Tilt.sign (s.2 j)))

private theorem pairDeficit_self (μ : Law V) (i : V) : pairDeficit μ i i = 0 := by
  have h (x y : Bool) :
      (Tilt.sign x * Tilt.sign y) * (Tilt.sign x * Tilt.sign y) = 1 := by
    cases x <;> cases y <;> norm_num [Tilt.sign]
  simp only [pairDeficit, h, Weight.expect_const, sub_self]

private theorem sum_pairDeficit (μ : Law V) (hA : A.Nonempty) :
    (∑ e : ↥A × ↥A, pairDeficit μ e.1 e.2) =
      mass A ^ 2 * (1 - μ.expect (fun s ↦ overlap A s ^ 2)) := by
  have hm : 0 < mass A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hexp (s : Pair V) :
      (∑ e : ↥A × ↥A, (Tilt.sign (s.1 e.1) * Tilt.sign (s.2 e.1)) *
        (Tilt.sign (s.1 e.2) * Tilt.sign (s.2 e.2))) = mass A ^ 2 * overlap A s ^ 2 := by
    rw [overlap, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hm.ne'), ← sum_coe_sort A,
      sq, sum_mul, Fintype.sum_prod_type]
    simp only [mul_sum]
  unfold pairDeficit
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_mul, mul_one, mul_sub, mul_one,
    show (A.card : ℝ) * A.card = mass A ^ 2 by rw [mass, sq]]
  congr 1
  simp only [Weight.expect_prob, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sum, hexp, mul_left_comm]

end Replica

/-- Terminal estimate for the second moment. Both orders of a pair contribute to
the replica square, whereas each nonzero score occurs only once in the signed sum. -/
theorem score_terminal_second {V : Type*} [Fintype V] [DecidableEq V] {μ : Law V}
    {A : Finset V} {a : ℝ} (hA : A.Nonempty) (ha : 0 < a) (h : ScoreWitness μ A a) :
    mass A * (1 - μ.expect (fun s ↦ overlap A s ^ 2)) ≤ (6 / a) * √(mass A) := by
  obtain @⟨Ω, m, P, hp, σ, hσ, Z, hm, hi, hc, hb, ho, hr⟩ := h
  let T (e : ↥A × ↥A) (ω : Ω) := Z e ω * (Tilt.sign (σ ω e.1) * Tilt.sign (σ ω e.2))
  have hT (e : ↥A × ↥A) : Integrable (T e) P := by
    have hs (i : ↥A) : Measurable (fun ω ↦ Tilt.sign (σ ω i)) :=
      (measurable_of_finite Tilt.sign).comp (hσ i)
    refine Integrable.of_bound ((hm e).mul ((hs e.1).mul (hs e.2))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pairSign, mul_one]
    exact hb e ω
  let R (e : ↥A × ↥A) := ∫ ω, T e ω ∂P
  have hpair (e : ↥A × ↥A) : a * pairDeficit μ e.1 e.2 ≤ R e + R e.swap := by
    obtain ⟨i, j⟩ := e
    unfold R
    rw [← integral_add (hT _) (hT _)]
    by_cases hij : i = j
    · subst j
      have hz : Z (i, i) = 0 := (ho i i).elim id id
      simp [T, hz, pairDeficit_self]
    refine (hr i j hij).trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    dsimp only [T, Pi.add_apply, Prod.swap]
    ring
  have hsum := sum_le_sum (s := univ) fun e _ ↦ hpair e
  have hswap : (∑ e, R (Prod.swap e)) = ∑ e, R e := Equiv.sum_comp (Equiv.prodComm _ _) R
  rw [← mul_sum, sum_pairDeficit μ hA, sum_add_distrib, hswap, ← two_mul] at hsum
  have htotal : (∑ e, R e) ≤ 3 * mass A * √(mass A) := by
    unfold R
    rw [← integral_finsetSum univ (fun e _ ↦ hT e)]
    refine chosen_test_le (signedTotal Z) (card_pos.mpr hA) (by simp) (fun u ↦ ?_) σ
      (integrable_finsetSum univ (fun e _ ↦ hT e))
    simpa only [Fintype.card_coe] using signedTotal_mgf hm hi hc hb u
  have hmass : 0 < mass A := Nat.cast_pos.mpr (card_pos.mpr hA)
  apply le_of_mul_le_mul_left _ (mul_pos ha hmass)
  calc
    _ = a * (mass A ^ 2 * (1 - μ.expect (fun s ↦ overlap A s ^ 2))) := by ring
    _ ≤ 2 * (3 * mass A * √(mass A)) :=
      hsum.trans (mul_le_mul_of_nonneg_left htotal (by norm_num))
    _ = _ := by field_simp; ring

/-- The weighted mean absolute-overlap deficit in a nonempty terminal block. -/
theorem score_terminal {V : Type*} [Fintype V] [DecidableEq V] {μ : Law V}
    {A : Finset V} {a : ℝ} (hA : A.Nonempty) (ha : 0 < a) (h : ScoreWitness μ A a) :
    mass A * gap μ A ≤ (6 / a) * Real.sqrt (mass A) := by
  have : Nonempty ↥A := hA.to_subtype
  have hsq (s : Pair V) : overlap A s ^ 2 ≤ |overlap A s| := by
    have hu := ReplicaVariance.abs_siteOverlap_le_one
      (fun i : ↥A ↦ s.1 i) (fun i : ↥A ↦ s.2 i)
    rw [siteOverlap, Fintype.card_coe, sum_coe_sort A
      (fun i ↦ Tilt.sign (s.1 i) * Tilt.sign (s.2 i))] at hu
    rw [← sq_abs, sq]
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (mul_one _)
  refine le_trans ?_ (score_terminal_second hA ha h)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (μ.expect_mono hsq) 1)
    (by unfold mass; positivity)

end StatMech.SpinGlass.PowerLaw.Metric
