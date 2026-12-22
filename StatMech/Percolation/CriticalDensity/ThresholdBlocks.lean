module

public import StatMech.Percolation.CriticalDensity.Defs
public import StatMech.Percolation.SiteBond
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent bits seen in blocks

Facts about a product law of bits that the renormalization at the threshold uses. Bits in disjoint
sets of pairs are independent. A configuration can be spliced from two independent ones. The law of
percolation on the line is invariant under translations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal
open OAI.ProductCylinder (law)
open Peapods.LongRange (Vertex Pair Config Connected InfiniteAt Adj)
namespace StatMech.Excess.ThresholdBlocks

variable {I E Ω : Type*}

/-- The bits in pairwise disjoint sets are independent families. -/
theorem iIndepFun_restrict (p : E → Set.Icc (0 : ℝ) 1) {T : I → Set E}
    (hT : Pairwise (Function.onFun Disjoint T)) :
    iIndepFun (fun i (η : E → Bool) (k : T i) ↦ η k) (law p) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  let ι : (Σ i, T i) → E := fun k ↦ k.2
  have hι : ι.Injective := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    obtain rfl : x = y := h
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.mp (hT hij) hx hy
    rfl
  have h1 := law_map_comp hι p
  have h2 := Measure.infinitePi_map_piCurry
    (fun i (k : T i) ↦ (bernoulliMeasure true false (p k) : Measure Bool))
  have h3 (i : I) : (law p).map (fun η (k : T i) ↦ η k) = law fun k : T i ↦ p k :=
    law_map_comp Subtype.val_injective p
  simp only [h3]
  refine Eq.trans ?_ h2
  change _ = (law fun k ↦ p (ι k)).map _
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Independent events have a product law of bits as their joint law. -/
theorem map_decide [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : I → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (h : iIndepFun (fun i w ↦ decide (w ∈ A i)) μ) :
    μ.map (fun w i ↦ decide (w ∈ A i)) =
      law fun i ↦ ⟨μ.real (A i), measureReal_nonneg, measureReal_le_one⟩ := by
  have hT (i : I) : (fun w ↦ decide (w ∈ A i)) ⁻¹' {true} = A i := by ext w; simp
  have hF (i : I) : (fun w ↦ decide (w ∈ A i)) ⁻¹' {false} = (A i)ᶜ := by ext w; simp
  have hbit (i : I) : Measurable fun w ↦ decide (w ∈ A i) :=
    measurable_to_bool (by rw [hT]; exact hA i)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hbit).mp h]
  unfold law
  congr 1
  funext i
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply (hbit i) (measurableSet_singleton _), ← ofReal_measureReal,
    ← ofReal_measureReal (μ := bernoulliMeasure _ _ _),
    bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases b
  · rw [hF, probReal_compl_eq_one_sub (hA i)]
    simp [unitInterval.coe_symm_eq]
  · rw [hT]
    simp

/-- The configuration that agrees with the first one on `S` and with the second one elsewhere. -/
def splice (S : Set E) (c : (E → Bool) × (E → Bool)) (e : E) : Bool :=
  if e ∈ S then c.1 e else c.2 e

theorem measurable_splice (S : Set E) : Measurable (splice S) := by
  refine Measurable.of_eval fun e ↦ ?_
  unfold splice
  split_ifs <;> fun_prop

/-- Splicing two independent configurations with the same law gives that law again. -/
theorem map_splice (S : Set E) (p : E → Set.Icc (0 : ℝ) 1) :
    ((law p).prod (law p)).map (splice S) = law p := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpre : splice S ⁻¹' Set.pi s t =
      Set.pi (s.filter (· ∈ S)) t ×ˢ Set.pi (s.filter (· ∉ S)) t := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, SetLike.mem_coe, Finset.mem_filter,
      splice]
    constructor
    · intro h
      exact ⟨fun e he ↦ by simpa [he.2] using h e he.1, fun e he ↦ by simpa [he.2] using h e he.1⟩
    · rintro ⟨h1, h2⟩ e he
      split_ifs with hS
      exacts [h1 e ⟨he, hS⟩, h2 e ⟨he, hS⟩]
  rw [Measure.map_apply (measurable_splice S) (.pi s.countable_toSet fun i _ ↦ ht i), hpre,
    Measure.prod_prod]
  unfold law
  rw [Measure.infinitePi_pi _ fun i _ ↦ ht _, Measure.infinitePi_pi _ fun i _ ↦ ht _,
    Finset.prod_filter_mul_prod_filter_not]

/-- At least one of the bits in a finite set `F` is on with probability
`1 - ∏ e ∈ F, (1 - p e)`. -/
theorem law_exists (p : E → Set.Icc (0 : ℝ) 1) (F : Finset E) :
    (law p).real {η | ∃ e ∈ F, η e = true} = 1 - ∏ e ∈ F, (1 - (p e : ℝ)) := by
  have hc : {η : E → Bool | ∃ e ∈ F, η e = true}ᶜ = Set.pi F fun _ ↦ {false} := by
    ext η
    simp
  have hm : MeasurableSet (Set.pi (F : Set E) fun _ ↦ ({false} : Set Bool)) :=
    .pi F.countable_toSet fun _ _ ↦ measurableSet_singleton _
  have hm' : MeasurableSet {η : E → Bool | ∃ e ∈ F, η e = true} := by
    rw [← hc] at hm
    exact hm.of_compl
  have h := probReal_compl_eq_one_sub (μ := law p) hm'
  have hp : (law p).real (Set.pi (F : Set E) fun _ ↦ ({false} : Set Bool)) =
      ∏ e ∈ F, (1 - (p e : ℝ)) := by
    unfold law
    rw [Measure.real_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← Measure.real_def, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
    simp [unitInterval.coe_symm_eq]
  rw [hc, hp] at h
  linarith

/-! ### Translations of the line -/

variable (K : ℕ → ℝ≥0)

/-- The probability that the cluster of a point is infinite does not depend on the point. -/
theorem lineLaw_infiniteAt (v : Vertex 1) : (lineLaw K).real (InfiniteAt v) = theta K := by
  have hinj : (Sym2.map fun x : Vertex 1 ↦ v + x).Injective :=
    Sym2.map.injective (add_right_injective v)
  have hmap : (lineLaw K).map (fun ω e ↦ ω (Sym2.map (fun x ↦ v + x) e)) = lineLaw K := by
    refine (law_map_comp hinj _).trans ?_
    unfold lineLaw
    congr 1
    funext e
    induction e using Sym2.ind with
    | _ x y => simp [pairRate_mk]
  have hm : Measurable fun (ω : Config 1) (e : Pair 1) ↦ ω (Sym2.map (fun x ↦ v + x) e) := by
    fun_prop
  rw [theta, ← hmap, map_measureReal_apply hm (Peapods.LongRange.measurableSet_infiniteAt 0)]
  rw [hmap]
  congr 1
  ext ω
  have hadj (x y : Vertex 1) :
      Adj (fun e ↦ ω (Sym2.map (fun x ↦ v + x) e)) x y ↔ Adj ω (v + x) (v + y) := by
    simp [Adj]
  have hconn (x : Vertex 1) :
      Connected (fun e ↦ ω (Sym2.map (fun x ↦ v + x) e)) 0 x ↔ Connected ω v (v + x) := by
    constructor
    · intro h
      have := Relation.ReflTransGen.lift (fun x ↦ v + x) (fun a b hab ↦ (hadj a b).mp hab) _ _ h
      simpa [Function.onFun, Connected] using this
    · intro h
      have := Relation.ReflTransGen.lift (p := Adj fun e ↦ ω (Sym2.map (fun x ↦ v + x) e))
        (fun x ↦ -v + x) (fun a b hab ↦ (hadj _ _).mpr (by simpa using hab)) _ _ h
      simpa [Function.onFun, Connected] using this
  have hset : Peapods.LongRange.cluster ω v =
      (fun x ↦ v + x) ''
        Peapods.LongRange.cluster (fun e ↦ ω (Sym2.map (fun x ↦ v + x) e)) 0 := by
    ext y
    simp only [Peapods.LongRange.cluster, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      exact ⟨-v + y, (hconn _).mpr (by simpa using h), by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hconn x).mp hx
  simp only [InfiniteAt, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [hset, Set.infinite_image_iff (add_right_injective v).injOn]

end StatMech.Excess.ThresholdBlocks
