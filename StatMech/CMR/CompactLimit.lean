module

public import StatMech.CMR.LocalSupport
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Compactness for finite-volume CMR experiments on a common countable vertex set.
Retain the overlap and adjacency coordinates, so every finite-window event is clopen. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal
namespace StatMech.CMR.Canonical

variable {V : Type*}

/-- The second coordinate records both orientations of each edge. -/
abbrev Config (V : Type*) := (V → Bool) × (V → V → Bool)

def q (ω : Config V) : V → Bool := ω.1

def b (ω : Config V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ω.2 x y = true ∧ ω.2 y x = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

open Classical in
def encode (r : V → Bool) (g : SimpleGraph V) : Config V :=
  (r, fun x y ↦ decide (g.Adj x y))

@[simp] theorem q_encode (r : V → Bool) (g : SimpleGraph V) : q (encode r g) = r := rfl

@[simp] theorem b_encode (r : V → Bool) (g : SimpleGraph V) : b (encode r g) = g := by
  ext x y
  simp only [b, encode, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨h.ne, h, h.symm⟩⟩

theorem measurable_q (x : V) : Measurable (fun ω : Config V ↦ q ω x) :=
  (measurable_pi_apply x).comp measurable_fst

theorem measurable_b (x y : V) : MeasurableSet {ω : Config V | (b ω).Adj x y} := by
  have h (i j : V) : MeasurableSet {ω : Config V | ω.2 i j = true} := by
    have hm : Measurable (fun ω : Config V ↦ ω.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hm (measurableSet_singleton true)
  by_cases hxy : x = y
  · simp [hxy]
  · simpa [b, hxy, Set.ofPred_and] using (h x y).inter (h y x)

section Finite
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (w : ι → ℝ) (Y : ι → Ω)
  (c : ℝ) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (ht : ∑ i, w i = c)

open Classical in
private theorem atoms_apply (S : Set Ω) (hS : MeasurableSet S) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    (∑ i, ENNReal.ofReal (w i / c) • Measure.dirac (Y i)) S =
      ENNReal.ofReal ((∑ i, if Y i ∈ S then w i else 0) / c) := by
  rw [sum_div, ENNReal.ofReal_sum_of_nonneg]
  · rw [_root_.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : Y i ∈ S <;> simp [Measure.dirac_apply' _ hS, h]
  · intro i _
    exact div_nonneg (by split; exact hw i; exact le_rfl) hc.le

/-- Push forward a normalized finite weight to a finite atomic probability law. -/
def atoms (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (ht : ∑ i, w i = c) :
    ProbabilityMeasure Ω :=
  ⟨∑ i, ENNReal.ofReal (w i / c) • Measure.dirac (Y i), ⟨by
    rw [atoms_apply w Y c Set.univ MeasurableSet.univ hw hc]
    simp [ht, hc.ne']⟩⟩

open Classical in
private theorem atoms_real (S : Set Ω) (hS : MeasurableSet S) :
    (atoms w Y c hw hc ht : Measure Ω).real S =
      (∑ i, if Y i ∈ S then w i else 0) / c := by
  unfold Measure.real
  change ((∑ i, ENNReal.ofReal (w i / c) • Measure.dirac (Y i)) S).toReal = _
  rw [atoms_apply w Y c S hS hw hc, ENNReal.toReal_ofReal]
  exact div_nonneg (sum_nonneg fun i _ ↦ by split; exact hw i; exact le_rfl) hc.le

end Finite

variable (F : LocalVolume V) (H : SimpleGraph V) (β : ℝ) (hβ : 0 ≤ β)

/-- Draw fair disorder, a Gibbs pair given that disorder, and conditionally
independent blue bonds. Project the labels and graph to the common sample space. -/
def law : ProbabilityMeasure (Config V) :=
  atoms (ι := (F.T → Bool) × (F.T → Bool) × (F.E → Bool) × Finset F.E)
    (fun z ↦ annealedMass F.G β z.2.2.1 z.1 z.2.1 z.2.2.2)
    (fun z ↦ encode (fun x ↦ z.1 (F.π x) ^^ z.2.1 (F.π x)) (F.graph H z.2.2.2))
    (Fintype.card (F.E → Bool)) (fun _ ↦ annealedMass_nonneg F.G β hβ _ _ _ _)
    (by exact_mod_cast Fintype.card_pos) (by
      simpa only [Fintype.sum_prod_type] using annealedMass_total F.G β)

open Classical in
theorem law_apply (S : Set (Config V)) (hS : MeasurableSet S) :
    (law F H β hβ : Measure (Config V)).real S =
      (∑ σ, ∑ τ, ∑ η, ∑ A,
        if encode (fun x ↦ σ (F.π x) ^^ τ (F.π x)) (F.graph H A) ∈ S
        then annealedMass F.G β η σ τ A else 0) / Fintype.card (F.E → Bool) := by
  rw [law, atoms_real _ _ _ _ _ _ S hS]
  simp only [Fintype.sum_prod_type]

/-- Finite graph predicates factor through a finite discrete sample space. -/
theorem clopen_local (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop) (hP : LocalOn K P) :
    IsClopen {ω : Config V | P (q ω) (b ω)} := by
  let read : Config V → (↥K → Bool) × (↥K → ↥K → Bool) :=
    fun ω ↦ (fun x ↦ ω.1 x, fun x y ↦ ω.2 x y)
  have hc : Continuous read :=
    (continuous_pi fun x ↦ (continuous_apply x.val).comp continuous_fst).prodMk
      (continuous_pi fun x ↦ continuous_pi fun y ↦
        (continuous_apply_apply x.val y.val).comp continuous_snd)
  let E := {ω : Config V | P (q ω) (b ω)}
  have he : E = read ⁻¹' (read '' E) := by
    apply Set.Subset.antisymm (Set.subset_preimage_image _ _)
    rintro ω ⟨ω', hω', heq⟩
    have hb (x : ↥K) (y : ↥K) : ω'.2 x y = ω.2 x y :=
      congrFun (congrFun (congrArg Prod.snd heq) x) y
    refine (hP _ _ _ _ ?_ ?_).mp hω'
    · exact fun x hx ↦ congrFun (congrArg Prod.fst heq) ⟨x, hx⟩
    · intro x hx y hy
      simp only [b, hb ⟨x, hx⟩ ⟨y, hy⟩, hb ⟨y, hy⟩ ⟨x, hx⟩]
  change IsClopen E
  rw [he]
  exact (isClopen_discrete _).preimage hc

variable [Countable V]

theorem law_local (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop) (hP : LocalOn K P) :
    (law F H β hβ : Measure (Config V)).real {ω | P (q ω) (b ω)} = F.prob H β P := by
  rw [law_apply F H β hβ _ (clopen_local K P hP).isOpen.measurableSet]
  unfold LocalVolume.prob
  congr 1
  refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ sum_congr rfl fun η _ ↦
    sum_congr rfl fun A _ ↦ ?_
  split <;> rename_i h <;> simp only [Set.mem_ofPred_eq, b_encode, q_encode] at h <;> simp [h]

theorem subsequence (W : ℕ → LocalVolume V) :
    ∃ μ : ProbabilityMeasure (Config V), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ law (W (φ n)) H β hβ) atTop (𝓝 μ) :=
  CompactSpace.tendsto_subseq (fun n ↦ law (W n) H β hβ)

/-- Weak convergence transfers every finite graph test, without assumptions
about the probabilities of infinite clusters. -/
theorem tendsto_local (W : ℕ → LocalVolume V) {μ : ProbabilityMeasure (Config V)}
    (hw : Tendsto (fun n ↦ law (W n) H β hβ) atTop (𝓝 μ))
    (K : Finset V) (P : (V → Bool) → SimpleGraph V → Prop) (hP : LocalOn K P) :
    Tendsto (fun n ↦ (W n).prob H β P) atTop
      (𝓝 ((μ : Measure (Config V)).real {ω | P (q ω) (b ω)})) := by
  let E := {ω : Config V | P (q ω) (b ω)}
  have he : (μ : Measure (Config V)) (frontier E) = 0 := by
    rw [(clopen_local K P hP).frontier_eq, measure_empty]
  have h : Tendsto (fun n ↦ (law (W n) H β hβ : Measure (Config V)).real E) atTop
      (𝓝 ((μ : Measure (Config V)).real E)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw he)
  simpa only [E, law_local _ H β hβ K P hP] using h

/-- Any weak limit of faithful, bounded-degree experiments realizes the local limit. -/
def localLimit (W : ℕ → LocalVolume V) {D : ℕ} {μ : ProbabilityMeasure (Config V)}
    (hw : Tendsto (fun n ↦ law (W n) H β hβ) atTop (𝓝 μ))
    (hd : ∀ᶠ n in atTop, (W n).Bounded D)
    (hf : ∀ K : Finset V, ∀ᶠ n in atTop, (W n).Faithful H K) :
    LocalLimit H β D (μ : Measure (Config V)) q b where
  vol := W
  bounded := hd
  faithful := hf
  conv := tendsto_local H β hβ W hw

theorem exists_localLimit (W : ℕ → LocalVolume V) {D : ℕ}
    (hd : ∀ᶠ n in atTop, (W n).Bounded D)
    (hf : ∀ K : Finset V, ∀ᶠ n in atTop, (W n).Faithful H K) :
    ∃ μ : ProbabilityMeasure (Config V), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ law (W (φ n)) H β hβ) atTop (𝓝 μ) ∧
      Nonempty (LocalLimit H β D (μ : Measure (Config V)) q b) := by
  obtain ⟨μ, φ, hφ, hw⟩ := subsequence H β hβ W
  exact ⟨μ, φ, hφ, hw, ⟨localLimit H β hβ (W ∘ φ) hw (hφ.tendsto_atTop.eventually hd)
    (fun K ↦ hφ.tendsto_atTop.eventually (hf K))⟩⟩

end StatMech.CMR.Canonical
