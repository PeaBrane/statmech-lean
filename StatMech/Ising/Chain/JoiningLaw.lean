module

public import StatMech.Ising.Chain.JoiningDomination
public import StatMech.Percolation.HeavierKernels.LayerBlocks

/-!
# Percolation on the line with random-cluster samples in the blocks

The line is cut into blocks of `N` points. The blocks carry independent samples of the free
random-cluster measure with cluster weight `2`, all other pairs are open independently with
probability `1 - exp (-K d)`. On a union of blocks an increasing event is at most as likely under
this law as under the free random-cluster measure of the whole union.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset
open StatMech.Network (openBonds)
open StatMech.RandomCurrent.Mixing (event)
open OAI.ProductCylinder (law)
open Peapods.LongRange (Pair Config)
open StatMech.Excess StatMech.Excess.ThresholdBlocks StatMech.Excess.ThresholdRenorm
namespace StatMech.IsingChain

open JoiningDomination

variable {K : ℕ → ℝ≥0} {N M : ℕ}

namespace JoiningLaw

theorem mem_openBonds {E : Type*} [Fintype E] {ξ : E → Bool} {e : E} :
    e ∈ openBonds ξ ↔ ξ e = true := by simp [openBonds]

theorem openBonds_eq_iff {E : Type*} [Fintype E] [DecidableEq E] {ξ : E → Bool} {A : Finset E} :
    openBonds ξ = A ↔ ∀ e, ξ e = decide (e ∈ A) := by
  rw [Finset.ext_iff]
  refine forall_congr' fun e ↦ ?_
  rw [mem_openBonds]
  by_cases h : e ∈ A <;> simp [h]

theorem openBonds_bijective {E : Type*} [Fintype E] :
    Function.Bijective (openBonds : (E → Bool) → Finset E) := by
  refine ⟨fun ξ η h ↦ ?_, fun A ↦ ⟨fun e ↦ decide (e ∈ A), openBonds_eq_iff.mpr fun _ ↦ rfl⟩⟩
  funext e
  rw [openBonds_eq_iff.mp h e, Bool.eq_iff_iff, decide_eq_true_iff, mem_openBonds]

/-- The probability of an event as a sum of point masses. -/
theorem event_eq_sum {E : Type*} [Fintype E] (μ : Weight (Finset E)) (P : Finset E → Prop) :
    event μ P = ∑ A with P A, μ.prob A := by
  rw [event, Weight.expect_prob, sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  split_ifs <;> simp

/-! ### One block -/

/-- The free random-cluster measure of a block as a measure on bits. -/
def sampleLaw (K : ℕ → ℝ≥0) (N : ℕ) : Measure (IntervalEdge N → Bool) :=
  ∑ ξ, ENNReal.ofReal ((chainFK K N).prob (openBonds ξ)) • Measure.dirac ξ

theorem sampleLaw_real (P : Finset (IntervalEdge N) → Prop) :
    (sampleLaw K N).real {ξ | P (openBonds ξ)} = event (chainFK K N) P := by
  have h0 (ξ : IntervalEdge N → Bool) : 0 ≤ (chainFK K N).prob (openBonds ξ) :=
    (chainFK K N).prob_nonneg _
  have hm : MeasurableSet {ξ : IntervalEdge N → Bool | P (openBonds ξ)} :=
    (Set.toFinite _).measurableSet
  rw [event_eq_sum, sum_filter, ← openBonds_bijective.sum_comp, Measure.real_def, sampleLaw,
    _root_.sum_apply, ENNReal.toReal_sum fun ξ _ ↦ ?_]
  · refine sum_congr rfl fun ξ _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (h0 ξ)]
    by_cases h : P (openBonds ξ) <;> simp [h]
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

instance : IsProbabilityMeasure (sampleLaw K N) := by
  refine ⟨?_⟩
  rw [sampleLaw, _root_.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ ↦ (chainFK K N).prob_nonneg _,
    openBonds_bijective.sum_comp (chainFK K N).prob, Weight.sum_prob, ENNReal.ofReal_one]

/-! ### All blocks -/

/-- Independent samples in all blocks. -/
def samples (K : ℕ → ℝ≥0) (N : ℕ) : Measure (ℤ → IntervalEdge N → Bool) :=
  Measure.infinitePi fun _ ↦ sampleLaw K N

instance : IsProbabilityMeasure (samples K N) := by
  unfold samples; infer_instance

theorem samples_real (P : Finset (IntervalEdge N) → Prop) (k : ℤ) :
    (samples K N).real {c | P (openBonds (c k))} = event (chainFK K N) P := by
  rw [← sampleLaw_real]
  have h := (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ sampleLaw K N) k).measureReal_preimage
    (s := {ξ | P (openBonds ξ)}) (Set.toFinite _).measurableSet.nullMeasurableSet
  exact h

/-- Events in different blocks are independent. -/
theorem measure_biInter_samples (s : Finset ℤ) (P : ℤ → Finset (IntervalEdge N) → Prop) :
    samples K N (⋂ k ∈ s, {c | P k (openBonds (c k))}) =
      ∏ k ∈ s, samples K N {c | P k (openBonds (c k))} :=
  (iIndepFun_infinitePi (P := fun _ : ℤ ↦ sampleLaw K N) (X := fun _ ξ ↦ ξ)
    fun _ ↦ measurable_id).measure_inter_preimage_eq_mul s
      (sets := fun k ↦ {ξ | P k (openBonds ξ)}) fun _ _ ↦ (Set.toFinite _).measurableSet

theorem measurableSet_samples (P : Finset (IntervalEdge N) → Prop) (k : ℤ) :
    MeasurableSet {c : ℤ → IntervalEdge N → Bool | P (openBonds (c k))} :=
  (Set.toFinite {ξ | P (openBonds ξ)}).measurableSet.preimage (measurable_pi_apply k)

theorem iIndepSet_samples (P : Finset (IntervalEdge N) → Prop) :
    iIndepSet (fun k : ℤ ↦ {c | P (openBonds (c k))}) (samples K N) := by
  rw [iIndepSet_iff_meas_biInter fun k ↦ measurableSet_samples P k]
  exact fun s ↦ measure_biInter_samples s fun _ ↦ P

/-- The configuration on the line with the bits `c k` in the block `k` and all pairs between blocks
closed. -/
def fill (c : ℤ → IntervalEdge N → Bool) : Config 1 := fun e ↦
  decide (∃ (k : ℤ) (f : IntervalEdge N), linePair (k * N) N f = e ∧ c k f = true)

theorem measurable_fill : Measurable (fill (N := N)) := by
  refine Measurable.of_eval fun e ↦ measurable_to_bool ?_
  have : (fun c : ℤ → IntervalEdge N → Bool ↦ fill c e) ⁻¹' {true} =
      ⋃ (k : ℤ) (f : IntervalEdge N), {c | linePair (k * N) N f = e ∧ c k f = true} := by
    ext c
    simp [fill]
  rw [this]
  refine .iUnion fun k ↦ .iUnion fun f ↦
    (MeasurableSet.const (linePair (k * N) N f = e)).inter
      (s₂ := {c : ℤ → IntervalEdge N → Bool | c k f = true}) ?_
  exact measurableSet_eq_fun ((measurable_pi_apply f).comp (measurable_pi_apply k))
    measurable_const

theorem see_fill (c : ℤ → IntervalEdge N → Bool) (k : ℤ) : see (k * N) N (fill c) = c k := by
  funext f
  rw [Bool.eq_iff_iff]
  simp only [see, fill, decide_eq_true_iff]
  constructor
  · rintro ⟨k', f', h, hc⟩
    have hk := congrArg (Sym2.map (blockOf N)) h
    rw [map_linePair, map_linePair] at hk
    obtain rfl : k' = k := by simpa using hk
    rwa [linePair_injective _ _ h] at hc
  · exact fun h ↦ ⟨k, f, rfl, h⟩

/-- The configuration with the samples `c` in the blocks and the bits `η` elsewhere. -/
def assemble (N : ℕ) (p : (ℤ → IntervalEdge N → Bool) × Config 1) : Config 1 :=
  splice (inside N) (fill p.1, p.2)

theorem measurable_assemble : Measurable (assemble N) :=
  (measurable_splice _).comp ((measurable_fill.comp measurable_fst).prodMk measurable_snd)

/-- Independent random-cluster samples in the blocks of `N` points, and independent bits with rates
`K` for all other pairs. -/
def blockLaw (K : ℕ → ℝ≥0) (N : ℕ) : Measure (Config 1) :=
  ((samples K N).prod (lineLaw K)).map (assemble N)

instance : IsProbabilityMeasure (blockLaw K N) := by
  unfold blockLaw; infer_instance

/-! ### The law on a union of blocks -/

/-- The pairs of a union of blocks that lie inside a block. -/
theorem linePair_mem_inside (k : ℤ) (e : IntervalEdge (M * N)) :
    linePair (k * N) (M * N) e ∈ inside N ↔ Inner N M e := by
  have hN : (0 : ℤ) < N := by
    have := e.1.1.isLt
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at this
    · exact_mod_cast h
  have h (x : ℕ) : blockOf N (point (k * N + (x : ℤ))) = k + ((x / N : ℕ) : ℤ) := by
    change (k * N + (x : ℤ)) / (N : ℤ) = _
    rw [add_comm, Int.add_mul_ediv_right _ _ hN.ne', add_comm]
    rfl
  change (s(blockOf N (point (k * N + ((e.1.1 : ℕ) : ℤ))),
    blockOf N (point (k * N + ((e.1.2 : ℕ) : ℤ))))).IsDiag ↔ _
  rw [Sym2.mk_isDiag_iff, h, h, JoiningDomination.Inner]
  omega

theorem see_assemble_put (k : ℤ) (j : Fin M) (f : IntervalEdge N)
    (p : (ℤ → IntervalEdge N → Bool) × Config 1) :
    see (k * N) (M * N) (assemble N p) (put N M j f) = p.1 (k + (j : ℕ)) f := by
  have h := Interface.pull_see (a := k * N) (a' := (k + (j : ℕ)) * N)
    (b := j * N) (n := N) (N := M * N) (block_le j) (by push_cast; ring)
    (assemble N p)
  rw [assemble, see_splice, see_fill] at h
  exact congrFun h f

theorem see_assemble_outer (k : ℤ) {e : IntervalEdge (M * N)} (he : ¬ Inner N M e)
    (p : (ℤ → IntervalEdge N → Bool) × Config 1) :
    see (k * N) (M * N) (assemble N p) e = see (k * N) (M * N) p.2 e := by
  have : linePair (k * N) (M * N) e ∉ inside N := fun h ↦ he ((linePair_mem_inside k e).mp h)
  simp only [see, assemble, splice, this, ite_false]

/-- Independent bits: the probability of given values on the pairs between blocks. -/
theorem lineLaw_outer (K : ℕ → ℝ≥0) (k : ℤ) (A : Finset (IntervalEdge (M * N))) :
    (lineLaw K).real {η | ∀ e, ¬ Inner N M e → see (k * N) (M * N) η e = decide (e ∈ A)} =
      ∏ e with ¬ Inner N M e, if e ∈ A then 1 - Real.exp (-rate K (M * N) e)
        else Real.exp (-rate K (M * N) e) := by
  have h1 : {η : Config 1 | ∀ e, ¬ Inner N M e → see (k * N) (M * N) η e = decide (e ∈ A)} =
      see (k * N) (M * N) ⁻¹' Set.pi (univ.filter fun e ↦ ¬ Inner N M e)
        fun e ↦ {decide (e ∈ A)} := by
    ext η
    simp
  have hm : MeasurableSet (Set.pi ((univ.filter fun e ↦ ¬ Inner N M e : Finset _) : Set _)
      fun e : IntervalEdge (M * N) ↦ ({decide (e ∈ A)} : Set Bool)) :=
    (Set.toFinite _).measurableSet
  rw [h1, ← map_measureReal_apply (measurable_see _ _) hm, lineLaw_map_see, law,
    Measure.real_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [← Measure.real_def, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  by_cases h : e ∈ A <;> simp [h, unitInterval.coe_symm_eq, openProb, Bond.activation]

/-- The masses of the configurations on a union of blocks. -/
theorem blockLaw_real_eq (K : ℕ → ℝ≥0) (k : ℤ) (A : Finset (IntervalEdge (M * N))) :
    (blockLaw K N).real {ω | openBonds (see (k * N) (M * N) ω) = A} = blockMass K N M A := by
  have hm : MeasurableSet {ω : Config 1 | openBonds (see (k * N) (M * N) ω) = A} :=
    measurable_see _ _ (Set.toFinite {ξ | openBonds ξ = A}).measurableSet
  have hpre : assemble N ⁻¹' {ω | openBonds (see (k * N) (M * N) ω) = A} =
      (⋂ i ∈ univ.image fun j : Fin M ↦ k + ((j : ℕ) : ℤ),
        {c : ℤ → IntervalEdge N → Bool | ∀ j : Fin M, i = k + ((j : ℕ) : ℤ) →
          openBonds (c i) = part N M j A}) ×ˢ
        {η | ∀ e, ¬ Inner N M e → see (k * N) (M * N) η e = decide (e ∈ A)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_iInter, mem_image,
      mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h
      have h := openBonds_eq_iff.mp h
      refine ⟨fun j j' hj ↦ ?_, fun e he ↦ ?_⟩
      · obtain rfl : j = j' := Fin.ext (by omega)
        refine openBonds_eq_iff.mpr fun f ↦ ?_
        rw [← see_assemble_put, h]
        exact decide_eq_decide.mpr mem_part.symm
      · rw [← see_assemble_outer k he, h]
    · rintro ⟨h1, h2⟩
      refine openBonds_eq_iff.mpr fun e ↦ ?_
      by_cases he : Inner N M e
      · obtain ⟨f, hf⟩ := exists_put he
        rw [← hf, see_assemble_put, openBonds_eq_iff.mp (h1 _ _ rfl) f]
        exact decide_eq_decide.mpr mem_part
      · rw [see_assemble_outer k he, h2 e he]
  rw [blockLaw, map_measureReal_apply measurable_assemble hm, hpre, measureReal_prod_prod,
    lineLaw_outer, blockMass]
  congr 1
  have h := measure_biInter_samples (K := K) (univ.image fun j : Fin M ↦ k + ((j : ℕ) : ℤ))
    fun i B ↦ ∀ j : Fin M, i = k + ((j : ℕ) : ℤ) → B = part N M j A
  rw [Measure.real_def, h, prod_image fun i _ j _ hij ↦ Fin.ext (by
    have hij : k + ((i : ℕ) : ℤ) = k + ((j : ℕ) : ℤ) := hij
    omega), ENNReal.toReal_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← Measure.real_def]
  refine (samples_real (fun B ↦ ∀ j' : Fin M, k + ((j : ℕ) : ℤ) = k + ((j' : ℕ) : ℤ) →
    B = part N M j' A) _).trans ?_
  refine (event_eq_sum _ _).trans ((sum_congr (s₂ := {part N M j A}) ?_ fun _ _ ↦ rfl).trans
    (sum_singleton _ _))
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun h ↦ h j rfl, fun h j' hj ↦ ?_⟩
  obtain rfl : j = j' := Fin.ext (by omega)
  exact h

theorem blockLaw_real_eq_sum (K : ℕ → ℝ≥0) (k : ℤ) (P : Finset (IntervalEdge (M * N)) → Prop) :
    (blockLaw K N).real {ω | P (openBonds (see (k * N) (M * N) ω))} =
      ∑ A with P A, blockMass K N M A := by
  have h := sum_measureReal_preimage_singleton (μ := blockLaw K N) (univ.filter P)
    (f := fun ω ↦ openBonds (see (k * N) (M * N) ω)) fun A _ ↦
      measurable_see _ _ (Set.toFinite {ξ | openBonds ξ = A}).measurableSet
  have h2 : (fun ω : Config 1 ↦ openBonds (see (k * N) (M * N) ω)) ⁻¹' (univ.filter P : Finset _) =
      {ω | P (openBonds (see (k * N) (M * N) ω))} := by
    ext ω
    simp
  rw [← h2, ← h]
  exact sum_congr rfl fun A _ ↦ blockLaw_real_eq K k A

end JoiningLaw

open JoiningLaw

/-- **Domination by independent blocks.** On a union of blocks an increasing event is at most as
likely with independent samples in the blocks and independent bits elsewhere as under the free
random-cluster measure of the union. -/
theorem blockLaw_le_event (K : ℕ → ℝ≥0) (k : ℤ) {P : Finset (IntervalEdge (M * N)) → Prop}
    (hP : Monotone P) :
    (blockLaw K N).real {ω | P (openBonds (see (k * N) (M * N) ω))} ≤
      event (chainFK K (M * N)) P := by
  rw [blockLaw_real_eq_sum]
  refine sum_blockMass_le ?_ hP
  have h := blockLaw_real_eq_sum (N := N) (M := M) K k fun _ ↦ True
  simpa using h.symm

end StatMech.IsingChain
