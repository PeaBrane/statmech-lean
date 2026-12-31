module

public import StatMech.SpinGlass.PowerLaw.BondSeparation
public import StatMech.SpinGlass.PowerLaw.MetricScores

/-!
# Rank scores from independent bonds

The terminal step of Pei, *Power-law spin-glass order on positive-density sets without
moment assumptions*, using the rank argument of ChatGPT and Chan (QRS df3c65a, §8.2).
We require the two disintegration identities at a single edge. The response estimate
and the probabilistic properties of the scores then follow for the whole block.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace StatMech.SpinGlass.PowerLaw.Metric

/-- For a bond of law `ρ`, the prior freezes all other inputs. The same frozen law
and weights must account for both the replica defect `D` and the rank statistic `T`. -/
structure EdgeSlice (ρ : Measure ℝ) (a D T : ℝ) where
  Ξ : Type
  [space : MeasurableSpace Ξ]
  Q : Measure Ξ
  prob : IsProbabilityMeasure Q
  w : Ξ → BondPrior
  plus : Measurable fun ξ ↦ (w ξ).plus
  minus : Measurable fun ξ ↦ (w ξ).minus
  ν : Measure ℝ
  component : IsProbabilityMeasure ν
  p : ℝ
  M : ℝ
  s : ℝ
  θ : ℝ
  hp : 0 < p
  hM : 0 < M
  hs : 0 < s
  hθ : 0 ≤ θ
  dominated : ENNReal.ofReal p • ν ≤ ρ
  bounded : ∀ᵐ x ∂ν, x ∈ Set.Icc (-M) M
  spread : s ^ 2 ≤ variance id ν
  scale : a ≤ responseConstant (p * s ^ 2 / (16 * M ^ 2)) (s / 2) * min 1 θ
  defect : D = ∫ z, (1 - (w z.1).mean (θ * z.2) ^ 2) ∂Q.prod ρ
  rank : T = ∫ z, bondScore ρ z.2 * (w z.1).mean (θ * z.2) ∂Q.prod ρ

/-- Lowering the coefficient to the common block value is valid since the
conditional spin product has mean in the unit interval in absolute value. -/
theorem EdgeSlice.response {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a D T : ℝ}
    (h : EdgeSlice ρ a D T) : a * D ≤ T := by
  obtain @⟨Ξ, m, Q, hQ, w, hplus, hminus, ν, hν, p, M, s, θ, hp, hM, hs, hθ, hdom,
    hb, hv, ha, hD, hT⟩ := h
  rw [hD, hT]
  refine (mul_le_mul_of_nonneg_right ha ?_).trans
    (terminalResponse_mixture_prod ρ ν Q w hplus hminus hp hM hs hθ hdom hb hv)
  exact integral_nonneg fun z ↦ sub_nonneg.mpr
    ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ((w z.1).mean_mem _)))

/-- The array stores one bond for each unordered pair. Unused entries may be
deterministic padding. The sampled spin may depend on the entire array. -/
structure EdgeData {V : Type} [Fintype V] [DecidableEq V] (μ : Law V)
    (A : Finset V) (a : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  P : Measure Ω
  prob : IsProbabilityMeasure P
  σ : Ω → (↥A → Bool)
  σmeas : ∀ i, Measurable (fun ω ↦ σ ω i)
  X : (↥A × ↥A) → Ω → ℝ
  meas : ∀ e, Measurable (X e)
  indep : iIndepFun X P
  active : ↥A → ↥A → Prop
  asymm : ∀ i j, active i j → ¬active j i
  total : ∀ i j, i ≠ j → active i j ∨ active j i
  slice : ∀ i j, active i j → EdgeSlice (P.map (X (i, j))) a
    (1 - μ.expect (fun s ↦
      (Tilt.sign (s.1 i) * Tilt.sign (s.2 i)) * (Tilt.sign (s.1 j) * Tilt.sign (s.2 j))))
    (∫ ω, bondScore (P.map (X (i, j))) (X (i, j) ω) *
      (Tilt.sign (σ ω i) * Tilt.sign (σ ω j)) ∂P)

/-- Apply the rank transform separately to each active bond and put zero elsewhere. -/
theorem edge_scores {V : Type} [Fintype V] [DecidableEq V] {μ : Law V} {A : Finset V}
    {a : ℝ} (h : EdgeData μ A a) : Nonempty (ScoreWitness μ A a) := by
  classical
  obtain @⟨Ω, m, P, hp, σ, hσ, X, hX, hi, active, ha, ht, hs⟩ := h
  let S (e : ↥A × ↥A) : ℝ → ℝ := if active e.1 e.2 then bondScore (P.map (X e)) else 0
  let Z (e : ↥A × ↥A) := S e ∘ X e
  have hm (e) : Measurable (S e) := by
    unfold S
    split
    · exact bondScore_measurable _
    exact measurable_const
  have hz (i j) (hij : ¬active i j) : Z (i, j) = 0 := by
    funext ω
    simp [Z, S, hij]
  have hr (i j) (hij : active i j) :
      a * (1 - μ.expect (fun s ↦
        (Tilt.sign (s.1 i) * Tilt.sign (s.2 i)) * (Tilt.sign (s.1 j) * Tilt.sign (s.2 j)))) ≤
        ∫ ω, (Z (i, j) ω + Z (j, i) ω) * (Tilt.sign (σ ω i) * Tilt.sign (σ ω j)) ∂P := by
    rw [hz j i (ha i j hij)]
    simpa only [Z, S, Function.comp_apply, ite_eq_left hij, Pi.zero_apply, add_zero] using
      (hs i j hij).response
  refine ⟨@ScoreWitness.mk V _ _ μ A a Ω m P hp σ hσ Z
    (fun e ↦ (hm e).comp (hX e)) (hi.comp S hm) ?_ ?_ ?_ ?_⟩
  · intro e
    change (∫ ω, S e (X e ω) ∂P) = 0
    rw [← integral_map (hX e).aemeasurable (hm e).aestronglyMeasurable]
    unfold S
    split
    · exact bondScore_centered _
    simp
  · intro e ω
    dsimp only [Z, Function.comp_apply, S]
    split
    · exact bondScore_abs_le _ _
    simp
  · intro i j
    by_cases hij : active i j
    · exact Or.inr (hz j i (ha i j hij))
    exact Or.inl (hz i j hij)
  · intro i j hij
    rcases ht i j hij with h | h
    · exact hr i j h
    simpa only [mul_comm, add_comm] using hr j i h

end StatMech.SpinGlass.PowerLaw.Metric
