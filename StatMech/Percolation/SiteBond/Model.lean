module

public import OAI.Probability.CriticalZ3.Conditioning
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Site-bond percolation on `ℤ`

Sites carry bits `σ : ℤ → Bool` and unordered pairs carry bits `ω : Sym2 ℤ → Bool`. The two product
laws are combined into one law on `Sym2 ℤ → Bool`, in which the diagonal bit `s(x, x)` is the bit of
the site `x`. Infinite clusters are more likely when the pair probabilities increase.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical
open OAI.ProductCylinder (law)
namespace StatMech.SiteBond

/-- Two distinct sites that are both present (`σ`) and whose pair is open (`ω`). -/
def Adj (σ : ℤ → Bool) (ω : Sym2 ℤ → Bool) (x y : ℤ) : Prop :=
  x ≠ y ∧ σ x = true ∧ σ y = true ∧ ω s(x, y) = true

/-- The sites joined to `x` by a path of present sites and open pairs. The cluster of an absent
site is the site alone. -/
def cluster (σ : ℤ → Bool) (ω : Sym2 ℤ → Bool) (x : ℤ) : Set ℤ :=
  {y | Relation.ReflTransGen (Adj σ ω) x y}

/-- Sanity check: an absent site is alone in its cluster. -/
theorem cluster_of_absent {σ : ℤ → Bool} {x : ℤ} (h : σ x = false) (ω : Sym2 ℤ → Bool) :
    cluster σ ω x = {x} := by
  ext y
  simp only [cluster, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hy
    rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨z, hz, -⟩
    · rfl
    · exact absurd hz.2.1 (by simp [h])
  · rintro rfl
    exact .refl

theorem adj_symm {σ : ℤ → Bool} {ω : Sym2 ℤ → Bool} {x y : ℤ} (h : Adj σ ω x y) : Adj σ ω y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Sym2.eq_swap]; exact h.2.2.2⟩

/-- Sanity check: if every site is present and only neighboring pairs are open, all of `ℤ` is one
cluster. -/
theorem cluster_nearest_neighbor {ω : Sym2 ℤ → Bool} (h : ∀ x, ω s(x, x + 1) = true) (x : ℤ) :
    cluster (fun _ ↦ true) ω x = Set.univ := by
  have hs (y : ℤ) : Adj (fun _ ↦ true) ω y (y + 1) := ⟨by omega, rfl, rfl, h y⟩
  refine Set.eq_univ_of_forall fun y ↦ ?_
  change Relation.ReflTransGen _ x y
  induction y using Int.inductionOn' (b := x) with
  | zero => exact .refl
  | succ k _ ih => exact ih.tail (hs k)
  | pred k _ ih => exact ih.tail (adj_symm (by simpa using hs (k - 1)))

theorem measurableSet_infinite (x : ℤ) :
    MeasurableSet {c : (ℤ → Bool) × (Sym2 ℤ → Bool) | (cluster c.1 c.2 x).Infinite} := by
  refine OAI.CriticalZ3.measurableSet_infinite_fiber
    (fun (c : (ℤ → Bool) × (Sym2 ℤ → Bool)) y ↦ Relation.ReflTransGen (Adj c.1 c.2) x y)
    fun y ↦ OAI.CriticalZ3.measurableSet_rtg (fun c : (ℤ → Bool) × (Sym2 ℤ → Bool) ↦ Adj c.1 c.2)
      (fun u v ↦ ?_) x y
  have h1 (u : ℤ) : MeasurableSet {c : (ℤ → Bool) × (Sym2 ℤ → Bool) | c.1 u = true} :=
    measurableSet_eq_fun ((measurable_pi_apply u).comp measurable_fst) measurable_const
  have h2 : MeasurableSet {c : (ℤ → Bool) × (Sym2 ℤ → Bool) | c.2 s(u, v) = true} :=
    measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const
  exact (MeasurableSet.const _).inter ((h1 u).inter ((h1 v).inter h2))

theorem measurableSet_infinite_section (σ : ℤ → Bool) (x : ℤ) :
    MeasurableSet {ω : Sym2 ℤ → Bool | (cluster σ ω x).Infinite} :=
  measurable_prodMk_left (measurableSet_infinite x)

/-! ### One product law for sites and pairs -/

/-- Two distinct sites joined in the combined configuration, whose diagonal bits are the sites. -/
def Link (η : Sym2 ℤ → Bool) (x y : ℤ) : Prop :=
  x ≠ y ∧ η s(x, x) = true ∧ η s(y, y) = true ∧ η s(x, y) = true

/-- Put the site values on the diagonal of `Sym2 ℤ`. -/
def join {α : Type*} (σ : ℤ → α) (ω : Sym2 ℤ → α) : Sym2 ℤ → α :=
  Sym2.lift ⟨fun x y ↦ if x = y then σ x else ω s(x, y), fun x y ↦ by
    by_cases h : x = y
    · subst h; rfl
    · simp only [h, Ne.symm h, ite_false, Sym2.eq_swap]⟩

@[simp] theorem join_diag {α : Type*} (σ : ℤ → α) (ω : Sym2 ℤ → α) (x : ℤ) :
    join σ ω s(x, x) = σ x := by simp [join]

theorem join_of_ne {α : Type*} (σ : ℤ → α) (ω : Sym2 ℤ → α) {x y : ℤ} (h : x ≠ y) :
    join σ ω s(x, y) = ω s(x, y) := by simp [join, h]

theorem link_join (σ : ℤ → Bool) (ω : Sym2 ℤ → Bool) : Link (join σ ω) = Adj σ ω := by
  funext x y
  by_cases h : x = y
  · simp [Link, Adj, h]
  · simp [Link, Adj, h, join_of_ne]

theorem measurable_join :
    Measurable fun c : (ℤ → Bool) × (Sym2 ℤ → Bool) ↦ join c.1 c.2 := by
  refine Measurable.of_eval fun e ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : x = y
    · subst h
      simp only [join_diag]
      exact (measurable_pi_apply x).comp measurable_fst
    · simp only [join_of_ne _ _ h]
      exact (measurable_pi_apply s(x, y)).comp measurable_snd

/-- The combined configuration has a product law, with the site probabilities on the diagonal. -/
theorem map_join (p : ℤ → Set.Icc (0 : ℝ) 1) (q : Sym2 ℤ → Set.Icc (0 : ℝ) 1) :
    ((law p).prod (law q)).map (fun c ↦ join c.1 c.2) = law (join p q) := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  let d : ℤ → Sym2 ℤ := fun x ↦ s(x, x)
  have hd : Function.Injective d := fun x y h ↦ by simpa [d] using h
  let A : Finset ℤ := s.preimage d hd.injOn
  let B : Finset (Sym2 ℤ) := s.filter fun e ↦ ¬ e.IsDiag
  have hs : s = A.image d ∪ B := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases h : x = y
      · subst h
        simp [A, B, d]
      · have : ∀ z ∈ A, d z ≠ s(x, y) := fun z _ hz ↦ h (by
          rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        simp only [Finset.mem_union, Finset.mem_image, B, Finset.mem_filter, Sym2.mk_isDiag_iff, h,
          not_false_eq_true, and_true]
        exact ⟨Or.inr, fun hh ↦ hh.elim (fun ⟨z, hz, hz'⟩ ↦ absurd hz' (this z hz)) id⟩
  have hdis : Disjoint (A.image d) B := by
    rw [Finset.disjoint_left]
    rintro e he hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hB).2 (by simp [d])
  have hpre : (fun c : (ℤ → Bool) × (Sym2 ℤ → Bool) ↦ join c.1 c.2) ⁻¹' (Set.pi s t) =
      Set.pi A (fun x ↦ t (d x)) ×ˢ Set.pi B t := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, SetLike.mem_coe]
    constructor
    · intro h
      refine ⟨fun x hx ↦ by simpa [d] using h (d x) (by simpa [A] using hx), fun e he ↦ ?_⟩
      have h1 := h e (Finset.mem_filter.mp he).1
      have h2 := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ x y => rwa [join_of_ne _ _ (by simpa using h2)] at h1
    · rintro ⟨h1, h2⟩ e he
      induction e using Sym2.ind with
      | _ x y =>
        by_cases h : x = y
        · subst h
          simpa using h1 x (by simpa [A, d] using he)
        · rw [join_of_ne _ _ h]
          exact h2 _ (Finset.mem_filter.mpr ⟨he, by simpa using h⟩)
  rw [Measure.map_apply measurable_join
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpre, Measure.prod_prod]
  unfold law
  rw [Measure.infinitePi_pi _ fun i _ ↦ ht _, Measure.infinitePi_pi _ fun i _ ↦ ht _, hs,
    Finset.prod_union hdis, Finset.prod_image fun x _ y _ h ↦ hd h]
  congr 1
  · exact Finset.prod_congr rfl fun x _ ↦ by simp [d]
  · refine Finset.prod_congr rfl fun e he ↦ ?_
    have h2 := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ x y => rw [join_of_ne _ _ (by simpa using h2)]

/-- The infinite-cluster event for sites and pairs is an event of the combined configuration. -/
theorem infinite_eq_join (p : ℤ → Set.Icc (0 : ℝ) 1) (q : Sym2 ℤ → Set.Icc (0 : ℝ) 1) (x : ℤ) :
    ((law p).prod (law q)) {c | (cluster c.1 c.2 x).Infinite} =
      law (join p q) {η | {y | Relation.ReflTransGen (Link η) x y}.Infinite} := by
  have hm : MeasurableSet {η : Sym2 ℤ → Bool |
      {y | Relation.ReflTransGen (Link η) x y}.Infinite} := by
    refine OAI.CriticalZ3.measurableSet_infinite_fiber
      (fun (η : Sym2 ℤ → Bool) y ↦ Relation.ReflTransGen (Link η) x y)
      fun y ↦ OAI.CriticalZ3.measurableSet_rtg Link (fun u v ↦ ?_) x y
    have h1 (e : Sym2 ℤ) : MeasurableSet {η : Sym2 ℤ → Bool | η e = true} :=
      measurableSet_eq_fun (measurable_pi_apply e) measurable_const
    exact (MeasurableSet.const _).inter ((h1 _).inter ((h1 _).inter (h1 _)))
  rw [← map_join, Measure.map_apply measurable_join hm]
  simp only [Set.preimage_ofPred_eq, link_join]
  rfl

/-! ### Monotonicity in the pair probabilities -/

private theorem measurable_threshold (p : Set.Icc (0 : ℝ) 1) :
    Measurable fun u : unitInterval ↦ decide (u ≤ p) :=
  measurable_to_bool (by
    have : (fun u : unitInterval ↦ decide (u ≤ p)) ⁻¹' {true} = Set.Iic p := by ext u; simp
    rw [this]; exact measurableSet_Iic)

/-- The Bernoulli law is the law of a threshold of a uniform variable. -/
private theorem map_threshold (p : Set.Icc (0 : ℝ) 1) :
    (volume : Measure unitInterval).map (fun u ↦ decide (u ≤ p)) =
      bernoulliMeasure true false p := by
  have hm := measurable_threshold p
  have ht : (fun u : unitInterval ↦ decide (u ≤ p)) ⁻¹' {true} = Set.Iic p := by ext u; simp
  have hf : (fun u : unitInterval ↦ decide (u ≤ p)) ⁻¹' {false} = Set.Ioi p := by ext u; simp
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton _),
    bernoulliMeasure_apply p (measurableSet_singleton _)]
  cases b
  · rw [hf, unitInterval.volume_Ioi]
    simp only [ENNReal.ofReal, unitInterval.toNNReal, Set.mem_singleton_iff, Bool.true_eq_false,
      ite_false, ite_true]
    exact congrArg _ (Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2))
  · rw [ht, unitInterval.volume_Iic]
    simp only [ENNReal.ofReal, unitInterval.toNNReal, Set.mem_singleton_iff, Bool.false_eq_true,
      ite_false, ite_true]
    exact congrArg _ (Real.toNNReal_of_nonneg p.2.1)

/-- For a fixed set of present sites, the probability of an infinite cluster increases with the
pair probabilities. Only pairs of distinct present sites matter. -/
theorem infinite_cluster_mono (σ : ℤ → Bool) {q q' : Sym2 ℤ → Set.Icc (0 : ℝ) 1}
    (h : ∀ x y, x ≠ y → σ x = true → σ y = true → (q s(x, y) : ℝ) ≤ q' s(x, y)) (x : ℤ) :
    law q {ω | (cluster σ ω x).Infinite} ≤ law q' {ω | (cluster σ ω x).Infinite} := by
  have hlaw (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) :
      (Measure.infinitePi fun _ : Sym2 ℤ ↦ (volume : Measure unitInterval)).map
        (fun u e ↦ decide (u e ≤ r e)) = law r := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : Sym2 ℤ ↦ (volume : Measure unitInterval))
      (f := fun e u ↦ decide (u ≤ r e)) fun e ↦ measurable_threshold (r e)]
    simp only [map_threshold]
    rfl
  have hmeas (r : Sym2 ℤ → Set.Icc (0 : ℝ) 1) :
      Measurable fun (u : Sym2 ℤ → unitInterval) e ↦ decide (u e ≤ r e) :=
    Measurable.of_eval fun e ↦ (measurable_threshold (r e)).comp (measurable_pi_apply e)
  rw [← hlaw q, ← hlaw q', Measure.map_apply (hmeas q) (measurableSet_infinite_section σ x),
    Measure.map_apply (hmeas q') (measurableSet_infinite_section σ x)]
  refine measure_mono fun u hu ↦ Set.Infinite.mono (fun y hy ↦ ?_) hu
  refine Relation.ReflTransGen.mono (fun v w hvw ↦ ?_) _ _ hy
  refine ⟨hvw.1, hvw.2.1, hvw.2.2.1, ?_⟩
  have h1 := hvw.2.2.2
  simp only [decide_eq_true_eq] at h1 ⊢
  exact h1.trans (h v w hvw.1 hvw.2.1 hvw.2.2.1)

end StatMech.SiteBond
