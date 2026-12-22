module

public import StatMech.Percolation.SiteBond.Recursion

/-!
# Site-bond percolation with inverse-square pair probabilities

One-dimensional site-bond percolation has an infinite cluster when sites are present with
probability close to `1`, neighbors are joined with probability close to `1`, and sites at distance
`d ≥ 2` are joined with probability at least `1 - exp (-a / (d + 1) ^ 2)` with `a > 1`. The proof is
the renormalization of Duminil-Copin, Garban and Tassion (arXiv:2011.04642, Lemma 2), with absent
sites and with probabilities that may vary from site to site and pair to pair.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical
open OAI.ProductCylinder (law)
namespace StatMech.SiteBond

/-- **Site-bond ordering criterion.** Let `a > 1` and `ε > 0`. There are `pstar < 1` and `D` such
that the following holds. Sites `x` are present with probabilities `p x ≥ pstar`, pairs are open
with probabilities `q s(x, y)`, and all these events are independent. Neighbors are joined with
probability at least `1 - exp (-D)`, and sites at distance `d ≥ 2` with probability at least
`1 - exp (-a / (d + 1) ^ 2)`. Then every site lies in an infinite cluster with probability at least
`1 - ε`. -/
theorem exists_infinite_cluster {a : ℝ} (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ pstar D : ℝ, pstar < 1 ∧
      ∀ (p : ℤ → Set.Icc (0 : ℝ) 1) (q : Sym2 ℤ → Set.Icc (0 : ℝ) 1),
        (∀ x, pstar ≤ p x) →
        (∀ x y : ℤ, |x - y| = 1 → 1 - Real.exp (-D) ≤ q s(x, y)) →
        (∀ x y : ℤ, 2 ≤ |x - y| → 1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ q s(x, y)) →
        ∀ x, 1 - ε ≤ ((law p).prod (law q)).real {c | (cluster c.1 c.2 x).Infinite} := by
  obtain ⟨pstar, D, h1, h⟩ := exists_infinite_link ha hε
  refine ⟨pstar, D, h1, fun p q hp hD hq x ↦ ?_⟩
  have hne {u v : ℤ} (h : 1 ≤ |u - v|) : u ≠ v := by
    rintro rfl
    simp at h
  have h2 := h (join p q) (by simpa using hp)
    (fun u v huv ↦ by rw [join_of_ne _ _ (hne huv.ge)]; exact hD u v huv)
    (fun u v huv ↦ by rw [join_of_ne _ _ (hne (by omega))]; exact hq u v huv) x
  rwa [Measure.real_def, infinite_eq_join, ← Measure.real_def]

/-- Independent events with probabilities `p i` have the product law as their joint law. -/
private theorem map_events {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℤ → Set Ω} (hG : ∀ i, MeasurableSet (G i)) (h : iIndepSet G μ) :
    μ.map (fun w i ↦ decide (w ∈ G i)) =
      law fun i ↦ ⟨μ.real (G i), measureReal_nonneg, measureReal_le_one⟩ := by
  have hT (i : ℤ) : (fun w ↦ decide (w ∈ G i)) ⁻¹' {true} = G i := by ext w; simp
  have hF (i : ℤ) : (fun w ↦ decide (w ∈ G i)) ⁻¹' {false} = (G i)ᶜ := by ext w; simp
  have hbit (i : ℤ) : Measurable fun w ↦ decide (w ∈ G i) :=
    measurable_to_bool (by rw [hT]; exact hG i)
  have hgen (i : ℤ) : Measurable[MeasurableSpace.generateFrom {G i}] fun w ↦ decide (w ∈ G i) :=
    @measurable_to_bool _ (MeasurableSpace.generateFrom {G i}) _
      (by rw [hT]; exact MeasurableSpace.measurableSet_generateFrom rfl)
  have hone (i : ℤ) : μ.map (fun w ↦ decide (w ∈ G i)) =
      bernoulliMeasure true false ⟨μ.real (G i), measureReal_nonneg, measureReal_le_one⟩ := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply (hbit i) (measurableSet_singleton _), ← ofReal_measureReal,
      ← ofReal_measureReal (μ := bernoulliMeasure _ _ _),
      bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    cases b
    · rw [hF, probReal_compl_eq_one_sub (hG i)]
      simp [unitInterval.coe_symm_eq]
    · rw [hT]
      simp
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (Measurable.of_eval hbit) (MeasurableSet.pi s.countable_toSet
    fun i _ ↦ ht i)]
  have hpre : (fun w i ↦ decide (w ∈ G i)) ⁻¹' Set.pi s t =
      ⋂ i ∈ s, (fun w ↦ decide (w ∈ G i)) ⁻¹' t i := by
    ext w; simp
  rw [hpre, iIndep.meas_biInter h fun i _ ↦ hgen i (ht i)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hone, Measure.map_apply (hbit i) (ht i)]

/-- **Criterion in a random environment.** The environment `w` has law `μ`. Site `i` is present
when `w ∈ G i`; these events are independent with probability at least `pstar`. Given `w`, pairs are
open independently with probabilities `q w`, which may depend on all of `w`. The lower bounds are
assumed only for pairs of present sites. Then every site lies in an infinite cluster with
probability at least `1 - ε`, where the probability is the `μ`-average of the conditional one. -/
theorem exists_infinite_cluster_of_environment {a : ℝ} (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ pstar D : ℝ, pstar < 1 ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (G : ℤ → Set Ω)
        (q : Ω → Sym2 ℤ → Set.Icc (0 : ℝ) 1),
        (∀ i, MeasurableSet (G i)) → iIndepSet G μ → (∀ i, pstar ≤ μ.real (G i)) →
        (∀ w, ∀ x y : ℤ, w ∈ G x → w ∈ G y → |x - y| = 1 → 1 - Real.exp (-D) ≤ q w s(x, y)) →
        (∀ w, ∀ x y : ℤ, w ∈ G x → w ∈ G y → 2 ≤ |x - y| →
          1 - Real.exp (-a / (|x - y| + 1 : ℝ) ^ 2) ≤ q w s(x, y)) →
        ∀ x, ENNReal.ofReal (1 - ε) ≤
          ∫⁻ w, law (q w) {ω | (cluster (fun i ↦ decide (w ∈ G i)) ω x).Infinite} ∂μ := by
  obtain ⟨pstar, D, h1, h⟩ := exists_infinite_cluster ha hε
  refine ⟨pstar, D, h1, fun Ω _ μ G q hG hind hp hD hq x ↦ ?_⟩
  have := hind.isProbabilityMeasure
  let low : ℤ → ℝ := fun d ↦
    if |d| = 1 then 1 - Real.exp (-D) else 1 - Real.exp (-a / (|d| + 1 : ℝ) ^ 2)
  have hlow (d : ℤ) : low d ≤ 1 := by
    dsimp only [low]
    split_ifs <;> linarith [Real.exp_pos (-D), Real.exp_pos (-a / (|d| + 1 : ℝ) ^ 2)]
  let q₀ : Sym2 ℤ → Set.Icc (0 : ℝ) 1 := Sym2.lift ⟨fun u v ↦
    ⟨max 0 (low (u - v)), le_max_left _ _, max_le zero_le_one (hlow _)⟩, fun u v ↦ by
      have : low (u - v) = low (v - u) := by simp only [low, abs_sub_comm]
      simp only [this]⟩
  have hq₀ (u v : ℤ) : (q₀ s(u, v) : ℝ) = max 0 (low (u - v)) := rfl
  have hmain := h (fun i ↦ ⟨μ.real (G i), measureReal_nonneg, measureReal_le_one⟩) q₀ hp
    (fun u v huv ↦ by
      rw [hq₀]
      refine le_max_of_le_right ?_
      simp only [low, huv, ite_true, le_refl])
    (fun u v huv ↦ by
      rw [hq₀]
      refine le_max_of_le_right ?_
      simp only [low, show ¬ |u - v| = 1 by omega, ite_false, le_refl]) x
  have hE := measurableSet_infinite x
  have hS : Measurable fun w i ↦ decide (w ∈ G i) :=
    Measurable.of_eval fun i ↦ measurable_to_bool (by
      have : (fun w ↦ decide (w ∈ G i)) ⁻¹' {true} = G i := by ext w; simp
      rw [this]; exact hG i)
  calc ENNReal.ofReal (1 - ε)
      ≤ ((law fun i ↦ ⟨μ.real (G i), measureReal_nonneg, measureReal_le_one⟩).prod (law q₀))
          {c | (cluster c.1 c.2 x).Infinite} := by
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hmain
    _ = ∫⁻ w, law q₀ {ω | (cluster (fun i ↦ decide (w ∈ G i)) ω x).Infinite} ∂μ := by
        rw [Measure.prod_apply hE, ← map_events hG hind,
          lintegral_map (measurable_measure_prodMk_left hE) hS]
        rfl
    _ ≤ _ := by
        refine lintegral_mono fun w ↦ infinite_cluster_mono _ (fun u v huv hu hv ↦ ?_) x
        rw [hq₀]
        refine max_le (q w _).2.1 ?_
        have h1 : 1 ≤ |u - v| := Int.one_le_abs (sub_ne_zero.mpr huv)
        by_cases h2 : |u - v| = 1
        · simp only [low, h2, ite_true]
          exact hD w u v (by simpa using hu) (by simpa using hv) h2
        · simp only [low, h2, ite_false]
          exact hq w u v (by simpa using hu) (by simpa using hv) (by omega)

end StatMech.SiteBond
