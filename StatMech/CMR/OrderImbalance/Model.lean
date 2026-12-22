module

public import StatMech.CMR.OrderImbalance.Component
public import StatMech.CMR.OrderImbalance.Sample
public import StatMech.CMR.LocalSupport

/-! Expectations in the finite-volume law as averages over the disorder of `ClusterSample` and
`StarSample` data. The disorder is a uniform choice of signs, one for each edge. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace StatMech.CMR.OrderImbalance
open Canonical

section Atoms

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (w : ι → ℝ) (Y : ι → Ω) (c : ℝ) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (ht : ∑ i, w i = c)

theorem integrable_atoms (f : Ω → ℝ) :
    Integrable f (atoms w Y c hw hc ht : Measure Ω) := by
  change Integrable f (∑ i, ENNReal.ofReal (w i / c) • Measure.dirac (Y i))
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_atoms (f : Ω → ℝ) :
    ∫ ω, f ω ∂(atoms w Y c hw hc ht : Measure Ω) = (∑ i, w i * f (Y i)) / c := by
  change ∫ ω, f ω ∂(∑ i, ENNReal.ofReal (w i / c) • Measure.dirac (Y i)) = _
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (div_nonneg (hw i) hc.le),
    smul_eq_mul, div_mul_eq_mul_div]

end Atoms

section Signs

variable (E : Type*) [Fintype E] [DecidableEq E]

/-- Uniform independent signs `±1`, listed in an enumeration of the edges. -/
def signLaw : ProbabilityMeasure (Fin (Fintype.card E) → ℝ) :=
  atoms (fun _ : E → Bool ↦ 1) (fun η i ↦ spin (η ((Fintype.equivFin E).symm i)))
    (Fintype.card (E → Bool)) (fun _ ↦ zero_le_one) (by exact_mod_cast Fintype.card_pos)
    (by simp)

variable {E}

omit [DecidableEq E] in
/-- The sign bit of each coupling. -/
def signBit (J : Fin (Fintype.card E) → ℝ) (e : E) : Bool := decide (J (Fintype.equivFin E e) < 0)

omit [DecidableEq E] in
theorem signBit_spin (η : E → Bool) :
    signBit (fun i ↦ spin (η ((Fintype.equivFin E).symm i))) = η := by
  funext e
  cases h : η e <;> simp [signBit, h, spin, Tilt.sign]

/-- Finite data that depend on the disorder through the signs of the couplings. -/
def signVolume {A : Type} (s : (E → Bool) → A) : Volume A :=
  ⟨Fintype.card E, signLaw E, fun J ↦ s (signBit J)⟩

theorem signVolume_integrable {A : Type} (s : (E → Bool) → A) (f : A → ℝ) :
    (signVolume s).integrable f := by
  change Integrable _ (signLaw E).toMeasure
  unfold signLaw
  apply integrable_atoms

theorem signVolume_average {A : Type} (s : (E → Bool) → A) (f : A → ℝ) :
    (signVolume s).average f = (∑ η, f (s η)) / Fintype.card (E → Bool) := by
  change ∫ J, f (s (signBit J)) ∂(signLaw E).toMeasure = _
  unfold signLaw
  rw [integral_atoms]
  simp only [one_mul, signBit_spin]

end Signs

section Law

variable {V : Type*} [Countable V] (F : LocalVolume V) (H : SimpleGraph V) (β : ℝ) (hβ : 0 ≤ β)

open Classical in
theorem setIntegral_law {S : Set (Config V)} (hS : MeasurableSet S) (f : Config V → ℝ) :
    ∫ ω in S, f ω ∂(law F H β hβ : Measure (Config V)) = (∑ η, ∑ σ, ∑ τ, ∑ B,
      if encode (fun x ↦ σ (F.π x) ^^ τ (F.π x)) (F.graph H B) ∈ S then
        annealedMass F.G β η σ τ B * f (encode (fun x ↦ σ (F.π x) ^^ τ (F.π x)) (F.graph H B))
      else 0) / Fintype.card (F.E → Bool) := by
  rw [← integral_indicator hS, law, integral_atoms]
  congr 1
  simp only [Fintype.sum_prod_type, Set.indicator_apply, mul_ite, mul_zero]
  refine (sum_congr rfl fun σ _ ↦ sum_comm).trans ?_
  exact sum_comm

/-- The product of the overlaps at `y` and at the root. -/
def overlapPair (o y : V) (ω : Config V) : ℝ := spin (q ω y) * spin (q ω o)

variable {F H}

/-- In a faithful volume the overlap pairing on a shape event is the disorder average of the
expectations in the cut models. -/
theorem shape_integral [H.LocallyFinite] {K A : Finset V} {o y : V} (hF : F.Faithful H K)
    (ho : o ∈ A) (hA : A ⊆ K) (hN : ∀ x ∈ A, ∀ y, H.Adj x y → y ∈ K) (hy : y ∉ A) (hyK : y ∈ K) :
    ∫ ω in blueShape o (fun x ↦ H.neighborFinset x) blueBit A, overlapPair o y ω
        ∂(law F H β hβ : Measure (Config V)) =
      (∑ η, (clusterSample F.G (A.image F.π) β η (F.π y) hβ
        (mem_image_of_mem F.π ho)).overlap) / Fintype.card (F.E → Bool) := by
  have hy' : F.π y ∉ A.image F.π := by
    intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    exact hy (hF.inj (hA ha) hyK he ▸ ha)
  have hS : MeasurableSet (blueShape o (fun x ↦ H.neighborFinset x) (blueBit (V := V)) A) := by
    refine (blueShape_clopen o _ _ (fun i j ↦ ?_) A).isOpen.measurableSet
    have hc (x y : V) : Continuous fun ω : Config V ↦ ω.2 x y :=
      (continuous_apply_apply x y).comp continuous_snd
    exact continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2) |>.comp
      ((hc i j).prodMk (hc j i))
  rw [setIntegral_law F H β hβ hS]
  congr 1
  refine sum_congr rfl fun η _ ↦ ?_
  rw [clusterSample_overlap F.G _ β η _ hβ _ hy']
  classical
  exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ sum_congr rfl fun B _ ↦
    if_congr (encode_mem_blueShape hF ho hA hN _ B) rfl rfl

/-- For the singleton shape the cut models are the stars of the root. -/
theorem star_integral [H.LocallyFinite] {K : Finset V} {o y : V} (hF : F.Faithful H K)
    (ho : {o} ⊆ K) (hN : ∀ x ∈ ({o} : Finset V), ∀ y, H.Adj x y → y ∈ K) (hy : y ≠ o)
    (hyK : y ∈ K) (hl : ∀ e, ¬(F.G.src e = F.π o ∧ F.G.dst e = F.π o)) :
    ∫ ω in blueShape o (fun x ↦ H.neighborFinset x) blueBit {o}, overlapPair o y ω
        ∂(law F H β hβ : Measure (Config V)) =
      (∑ η, (starSample F.G β η (F.π o) (F.π y) hβ).singleton) /
        Fintype.card (F.E → Bool) := by
  have hne : F.π y ≠ F.π o := fun h ↦ hy (hF.inj hyK (ho (mem_singleton_self o)) h)
  rw [shape_integral β hβ hF (mem_singleton_self o) ho hN (by simpa using hy) hyK]
  congr 1
  refine sum_congr rfl fun η _ ↦ ?_
  rw [starSample_singleton F.G β η _ _ hl hβ hne,
    clusterSample_overlap F.G _ β η _ hβ _ (by simpa using hne)]
  classical
  exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ sum_congr rfl fun B _ ↦
    if_congr (by rw [image_singleton]) rfl rfl

/-- The unrestricted overlap pairing is the disorder average of the Gibbs expectations. -/
theorem pair_integral (o y : V) :
    ∫ ω, overlapPair o y ω ∂(law F H β hβ : Measure (Config V)) =
      (∑ η, ∑ σ, ∑ τ, pairMass F.G β η σ τ * pairSign (F.π o) (F.π y) σ τ) /
        Fintype.card (F.E → Bool) := by
  rw [← setIntegral_univ, setIntegral_law F H β hβ .univ]
  congr 1
  refine sum_congr rfl fun η _ ↦ sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ ?_
  simp only [Set.mem_univ, ite_true, annealedMass]
  change ∑ B, pairMass F.G β η σ τ * bondMass F.G (fun _ ↦ β) η σ τ B *
    pairSign (F.π o) (F.π y) σ τ = _
  rw [← sum_mul, ← mul_sum, Walsh.bond_total, mul_one]

end Law

end StatMech.CMR.OrderImbalance
