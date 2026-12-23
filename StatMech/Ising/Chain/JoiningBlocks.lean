module

public import StatMech.Ising.Chain.JoiningCriterion

/-!
# Large components of intervals

Three facts about the probability that the free random-cluster measure of an interval has a large
component. Among many intervals placed side by side one has such a component with probability close
to `1`. The probability is continuous in the inverse temperature. It tends to `1` for large inverse
temperature if all couplings at large distances are positive.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open StatMech.RandomCurrent.Mixing (isingFK event activity activity_nonneg)
open Peapods.LongRange (Config)
open StatMech.Excess StatMech.Excess.ThresholdBlocks StatMech.Excess.ThresholdRenorm
namespace StatMech.IsingChain

open JoiningLaw

variable {J K : ℕ → ℝ≥0}

namespace JoiningBlocks

theorem event_nonneg {E : Type*} [Fintype E] (μ : Weight (Finset E)) (P : Finset E → Prop) :
    0 ≤ event μ P := by
  rw [event_eq_sum]
  exact sum_nonneg fun A _ ↦ μ.prob_nonneg A

theorem event_le_one {E : Type*} [Fintype E] (μ : Weight (Finset E)) (P : Finset E → Prop) :
    event μ P ≤ 1 := by
  rw [event_eq_sum, ← μ.sum_prob]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ ↦ μ.prob_nonneg A

/-! ### The network with one edge for each ordered pair -/

/-- Edges without coupling can be left out. -/
theorem event_image {V E E' : Type*} [Fintype V] [Fintype E] [Fintype E'] {G : Network V E}
    {G' : Network V E'} {ι : E → E'} (hι : ι.Injective) (hs : ∀ e, G'.src (ι e) = G.src e)
    (hd : ∀ e, G'.dst (ι e) = G.dst e) {I : E → ℝ} {I' : E' → ℝ} (hI : ∀ e, 0 ≤ I e)
    (hI' : ∀ e, 0 ≤ I' e) (h : ∀ e, I' (ι e) = I e) (h0 : ∀ e, e ∉ Set.range ι → I' e = 0)
    (P : Finset E' → Prop) :
    event (isingFK G' I' hI') P = event (isingFK G I hI) fun A ↦ P (A.image ι) := by
  have hmass (A : Finset E) :
      (isingFK G I hI).mass A = (isingFK G' I' hI').mass (A.image ι) := by
    change (∏ e ∈ A, activity I e) * 2 ^ G.count A =
      (∏ e ∈ A.image ι, activity I' e) * 2 ^ G'.count (A.image ι)
    have hc := count_image (G := G') (G' := G) (f := id) Function.injective_id hs hd A
    rw [Nat.add_right_cancel hc, prod_image hι.injOn]
    simp only [activity, h]
  have hzero (B : Finset E') (hB : B ∉ Set.range fun A : Finset E ↦ A.image ι) :
      (isingFK G' I' hI').mass B = 0 := by
    obtain ⟨e, he, hr⟩ : ∃ e ∈ B, e ∉ Set.range ι := by
      by_contra! hno
      refine hB ⟨univ.filter fun e ↦ ι e ∈ B, ?_⟩
      ext e'
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact he
      · intro he'
        obtain ⟨e, rfl⟩ := hno e' he'
        exact ⟨e, he', rfl⟩
    change (∏ e ∈ B, activity I' e) * _ = 0
    rw [prod_eq_zero he (by simp [activity, h0 e hr]), zero_mul]
  have hinj : Function.Injective fun A : Finset E ↦ A.image ι := image_injective hι
  have htotal : (isingFK G I hI).total = (isingFK G' I' hI').total :=
    Fintype.sum_of_injective _ hinj _ _ hzero hmass
  unfold event Weight.expect
  rw [htotal]
  congr 1
  refine (Fintype.sum_of_injective _ hinj _ _ (fun B hB ↦ ?_) fun A ↦ ?_).symm
  · rw [hzero B hB, zero_smul]
  · rw [hmass]

/-- The two descriptions of the free random-cluster measure of an interval agree on the sizes of
components. -/
theorem event_line (K : ℕ → ℝ≥0) (N : ℕ) (r : ℝ) :
    event (isingFK (line N) (coupling K N) (coupling_nonneg K N))
      (fun A ↦ ∃ x, r ≤ {y | (line N).Linked A x y}.ncard) =
        event (chainFK K N) (HasLarge N r) := by
  have hι : Function.Injective (Subtype.val : IntervalEdge N → Fin N × Fin N) :=
    Subtype.val_injective
  rw [event_image (G := interval N) (G' := line N) hι (fun _ ↦ rfl) (fun _ ↦ rfl)
    (I := fun e ↦ (rate K N e : ℝ)) (fun _ ↦ NNReal.coe_nonneg _) (coupling_nonneg K N)
    (fun e ↦ by simp [coupling, rate, separation, e.2]) fun e he ↦ by
      have : ¬ e.1 < e.2 := fun h ↦ he ⟨⟨e, h⟩, rfl⟩
      simp [coupling, this]]
  refine congrArg _ (funext fun A ↦ propext (exists_congr fun x ↦ ?_))
  refine Iff.of_eq (congrArg (fun m : ℕ ↦ r ≤ (m : ℝ)) ?_)
  rw [← Set.ncard_coe_finset]
  refine congrArg Set.ncard (Set.ext fun y ↦ ?_)
  have h := linked_image_iff (G := line N) (G' := interval N) (f := id)
    Function.injective_id (fun _ ↦ rfl) (fun _ ↦ rfl) A x y
  simp only [id] at h
  rw [mem_coe, mem_filter, ← h]
  simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  exact Iff.of_eq (by congr!)

/-! ### Many blocks -/

/-- A large component of a block is part of a large component of the union of the blocks. -/
theorem hasLarge_of_block {N q j : ℕ} {r : ℝ} (hj : j < q) {ω : Config 1}
    (h : HasLarge N r (openBonds (see (((j : ℕ) : ℤ) * N) N ω))) :
    HasLarge (q * N) r (openBonds (see (((0 : ℤ)) * N) (q * N) ω)) := by
  have hle : j * N + N ≤ q * N := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N hj
  have hpull := Interface.pull_see (a := (0 : ℤ) * N) (a' := ((j : ℕ) : ℤ) * N) (b := j * N)
    (n := N) (N := q * N) hle (by push_cast; ring) ω
  obtain ⟨x, hx⟩ := h
  rw [← hpull] at hx
  exact ⟨shift (j * N) hle x, hx.trans (Nat.cast_le.mpr (size_pull (j * N) hle _ x))⟩

/-- If one block has a component with at least `r` points with probability at least `η`, then `q`
blocks side by side have one with probability at least `1 - (1 - η) ^ q`. -/
theorem one_sub_pow_le (K : ℕ → ℝ≥0) {N : ℕ} {r η : ℝ} (q : ℕ)
    (h : η ≤ event (chainFK K N) (HasLarge N r)) :
    1 - (1 - η) ^ q ≤ event (chainFK K (q * N)) (HasLarge (q * N) r) := by
  refine le_trans ?_ (blockLaw_le_event K 0 (hasLarge_mono (q * N) r))
  set S : Set (Config 1) :=
    {ω | HasLarge (q * N) r (openBonds (see (((0 : ℤ)) * N) (q * N) ω))} with hS
  have hSm : MeasurableSet S :=
    measurable_see _ _ (Set.toFinite {ξ | HasLarge (q * N) r (openBonds ξ)}).measurableSet
  set T : Finset ℤ := (range q).image fun j : ℕ ↦ (j : ℤ) with hT
  have hsub : assemble N ⁻¹' Sᶜ ⊆
      (⋂ k ∈ T, {c : ℤ → IntervalEdge N → Bool | ¬ HasLarge N r (openBonds (c k))}) ×ˢ
        Set.univ := by
    intro p hp
    refine ⟨Set.mem_iInter₂.mpr fun k hk hbad ↦ ?_, Set.mem_univ _⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    refine hp (hasLarge_of_block (mem_range.mp hj) ?_)
    rwa [assemble, see_splice, see_fill]
  have hprod := measure_biInter_samples (K := K) T fun _ B ↦ ¬ HasLarge N r B
  have hreal : (samples K N).real
      (⋂ k ∈ T, {c | ¬ HasLarge N r (openBonds (c k))}) ≤ (1 - η) ^ q := by
    rw [Measure.real_def, hprod, ENNReal.toReal_prod, hT,
      prod_image fun i _ j _ hij ↦ Nat.cast_injective hij]
    refine (prod_le_prod₀ (g := fun _ ↦ 1 - η) (fun _ _ ↦ ENNReal.toReal_nonneg)
      fun j _ ↦ ?_).trans_eq (by rw [prod_const, card_range])
    have hc : {c : ℤ → IntervalEdge N → Bool | ¬ HasLarge N r (openBonds (c (j : ℤ)))} =
        {c | HasLarge N r (openBonds (c (j : ℤ)))}ᶜ := rfl
    rw [← Measure.real_def, hc, probReal_compl_eq_one_sub (measurableSet_samples _ _),
      samples_real]
    linarith
  have h1 : (blockLaw K N).real Sᶜ ≤ (1 - η) ^ q := by
    rw [blockLaw, map_measureReal_apply measurable_assemble hSm.compl]
    refine (measureReal_mono hsub).trans ?_
    rwa [measureReal_prod_prod, probReal_univ, mul_one]
  rw [probReal_compl_eq_one_sub hSm] at h1
  linarith

/-! ### Dependence on the inverse temperature -/

/-- Probabilities in a fixed interval are continuous in the inverse temperature. -/
theorem continuous_event (J : ℕ → ℝ≥0) (N : ℕ) (P : Finset (IntervalEdge N) → Prop) :
    Continuous fun β : ℝ≥0 ↦ event (chainFK (β • J) N) P := by
  have hmass (A : Finset (IntervalEdge N)) :
      Continuous fun β : ℝ≥0 ↦ (chainFK (β • J) N).mass A := by
    change Continuous fun β : ℝ≥0 ↦ (∏ e ∈ A, (Real.exp (2 * (rate (β • J) N e : ℝ)) - 1)) *
      2 ^ (interval N).count A
    simp only [rate, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    fun_prop
  simp only [event, Weight.expect, smul_eq_mul]
  refine Continuous.mul (Continuous.inv₀ ?_ fun β ↦ (chainFK (β • J) N).total_pos.ne') ?_
  · exact continuous_finsetSum _ fun A _ ↦ hmass A
  · exact continuous_finsetSum _ fun A _ ↦ (hmass A).mul continuous_const

/-- The random-cluster measure dominates independent bonds with rates `K`. -/
theorem lineLaw_le_event (K : ℕ → ℝ≥0) (M : ℕ) {P : Finset (IntervalEdge (M * 1)) → Prop}
    (hP : Monotone P) : (lineLaw K).real {ω | P (openBonds (see 0 (M * 1) ω))} ≤
      event (chainFK K (M * 1)) P := by
  have h := blockLaw_le_event (N := 1) (M := M) K 0 hP
  rw [show ((0 : ℤ)) * ((1 : ℕ) : ℤ) = 0 by simp] at h
  refine le_trans (le_of_eq ?_) h
  have hm : MeasurableSet {ω : Config 1 | P (openBonds (see 0 (M * 1) ω))} :=
    measurable_see _ _ (Set.toFinite {ξ | P (openBonds ξ)}).measurableSet
  have hpre : assemble 1 ⁻¹' {ω | P (openBonds (see 0 (M * 1) ω))} =
      Set.univ ×ˢ {ω | P (openBonds (see 0 (M * 1) ω))} := by
    ext p
    have hsee : see 0 (M * 1) (assemble 1 p) = see 0 (M * 1) p.2 := by
      funext e
      have he : ¬ JoiningDomination.Inner 1 M e := by
        have : (e.1.1 : ℕ) < e.1.2 := e.2
        simp only [JoiningDomination.Inner, Nat.div_one]
        omega
      simpa using see_assemble_outer 0 he p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, hsee]
  rw [blockLaw, map_measureReal_apply measurable_assemble hm, hpre, measureReal_prod_prod,
    probReal_univ, one_mul]

/-- If `J d > 0` for `d ≥ n₀`, an interval with more than `2 n₀` points becomes one component as
the inverse temperature tends to infinity. -/
theorem tendsto_event {M n₀ : ℕ} (hn : 0 < n₀) (hM : 2 * n₀ < M) (hJ : ∀ d ≥ n₀, 0 < J d) :
    Tendsto (fun β : ℝ≥0 ↦ event (chainFK (β • J) (M * 1))
      (HasLarge (M * 1) (1 * (M * 1 : ℕ)))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (Threshold.tendsto_denseEvent (L := M * 1) (m := 1) hn (by omega) hJ) tendsto_const_nhds
    (fun β ↦ ?_) fun β ↦ event_le_one _ _
  refine le_trans (le_of_eq ?_) (lineLaw_le_event (β • J) M (hasLarge_mono _ _))
  congr 1
  ext ω
  exact JoiningCriterion.dense_iff (t := 1)

end JoiningBlocks
end StatMech.IsingChain
