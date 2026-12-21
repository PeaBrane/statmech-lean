module

public import StatMech.CFT.MixedMoments
public import StatMech.Potts.ThreeStateLimit

/-!
# Spatial integrals of mixed spin moments

Each test sum includes one mesh area. A negative slot conjugates the whole
observation, so its test is conjugated in the spatial product as well. Restriction
to a finite window covering all nonzero tests is exact even with repeated sites.

For disjoint compact supports the product stays off all diagonals. The spatial
limit then follows from the arm input alone. Identifying it with an expectation
in a proposed law also uses joint weak convergence and marginal moment bounds.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace StatMech.ThreeState.MixedMoments
open SquareBox SpinExhaustion

variable {n : ℕ} {h : Fin n → ℂ → ℂ} {K : Fin n → Set ℂ}

/-- The complex test multiplying a signed spin kernel. -/
def spatialTest (h : Fin n → ℂ → ℂ) (s : Fin n → Bool) (x : Fin n → ℂ) : ℂ :=
  word s (fun i ↦ h i (x i))

theorem continuous_spatialTest (hc : ∀ i, Continuous (h i)) (s : Fin n → Bool) :
    Continuous (spatialTest h s) := by
  unfold spatialTest word
  apply continuous_finsetProd
  intro i _
  have hi := (hc i).comp (show Continuous (fun x : Fin n → ℂ ↦ x i) from continuous_apply i)
  cases s i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact hi.star
  exact hi

private theorem spatialTest_zero (s : Fin n → Bool) (x : Fin n → ℂ)
    (i : Fin n) (hi : h i (x i) = 0) : spatialTest h s x = 0 := by
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem spatialTest_support (hs : ∀ i, Function.support (h i) ⊆ K i) (s : Fin n → Bool) :
    Function.support (spatialTest h s) ⊆ Set.univ.pi K := by
  intro x hx i _
  apply hs i
  exact fun hz ↦ hx (spatialTest_zero s x i hz)

/-- To pair both charges complex-linearly against the displayed tests, preconjugate
the tests in negative slots before applying the signed word. -/
theorem spatialTest_preconjugate (h : Fin n → ℂ → ℂ) (s : Fin n → Bool) (x : Fin n → ℂ) :
    spatialTest (fun i z ↦ if s i then h i z else conj (h i z)) s x =
      ∏ i, h i (x i) := by
  unfold spatialTest word
  apply prod_congr rfl
  intro i _
  cases hi : s i <;> simp [hi]

private theorem product_separated (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    Set.univ.pi K ⊆ {x | Function.Injective x} := by
  intro x hx i j hij
  by_contra hne
  exact Set.disjoint_left.mp (hd hne) (hx i (Set.mem_univ i))
    (hij.symm ▸ hx j (Set.mem_univ j))

/-- One finite window shared by all the tests at mesh `1/(k+1)`. -/
def Covers (h : Fin n → ℂ → ℂ) (k : ℕ) (J : Finset (ℤ × ℤ)) : Prop :=
  ∀ i p, h i (squarePoint k p) ≠ 0 → p ∈ J

/-- Compact supports provide a common finite window at every mesh. -/
theorem exists_windows (hK : ∀ i, IsCompact (K i)) (hs : ∀ i, Function.support (h i) ⊆ K i) :
    ∃ J : ℕ → Finset (ℤ × ℤ), ∀ k, Covers h k (J k) := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion hK).isBounded.subset_closedBall 0
  let interval (k : ℕ) := Icc ⌊(k + 1 : ℝ) * -R⌋ ⌊(k + 1 : ℝ) * R⌋
  refine ⟨fun k ↦ interval k ×ˢ interval k, ?_⟩
  intro k i p hp
  have hb : squarePoint k p ∈ Metric.closedBall (0 : ℂ) R :=
    hR (Set.mem_iUnion.mpr ⟨i, hs i hp⟩)
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hmem (t : ℝ) (ht : |t| ≤ R) : ⌊(k + 1 : ℝ) * t⌋ ∈ interval k := by
    have hk : 0 ≤ (k + 1 : ℝ) := by positivity
    exact mem_Icc.mpr ⟨Int.floor_mono (mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hk),
      Int.floor_mono (mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hk)⟩
  rw [← cell_point k p]
  exact mem_product.mpr ⟨hmem _ ((Complex.abs_re_le_norm _).trans hb),
    hmem _ ((Complex.abs_im_le_norm _).trans hb)⟩

def grid (k : ℕ) (J : Finset (ℤ × ℤ)) (p : J) : ℂ := squarePoint k p.val

def coefficients (h : Fin n → ℂ → ℂ) (k : ℕ) (J : Finset (ℤ × ℤ)) (i : Fin n) (p : J) : ℂ :=
  ((1 / (k + 1 : ℝ)) ^ 2) • h i (grid k J p)

def spatialTerm (h : Fin n → ℂ → ℂ) (s : Fin n → Bool) (k : ℕ) (p : Fin n → ℤ × ℤ) : ℂ :=
  (1 / (k + 1 : ℝ)) ^ (2 * n) •
    (spatialTest h s (squarePoint k ∘ p) * unitPlane k n s (squarePoint k ∘ p))

private theorem word_smul (s : Fin n → Bool) (a : ℝ) (z : Fin n → ℂ) :
    word s (fun i ↦ a • z i) = (a ^ n) • word s z := by
  have he (i) : (if s i then a • z i else conj (a • z i)) =
      (a : ℂ) * (if s i then z i else conj (z i)) := by
    cases s i <;> simp [Complex.real_smul]
  unfold word
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Complex.real_smul,
    Complex.ofReal_pow]

/-- Exact lattice series for the volume-exhausted finite test product. -/
theorem hasSum_spatial {k : ℕ} {J : Finset (ℤ × ℤ)} (hc : Covers h k J) (s : Fin n → Bool) :
    HasSum (spatialTerm h s k)
      (smearedMoment (unitPlane k) (grid k J) (coefficients h k J) s) := by
  let e : (Fin n → J) → Fin n → ℤ × ℤ := fun p i ↦ (p i).val
  have he : Function.Injective e :=
    fun _ _ eq ↦ funext fun i ↦ Subtype.ext (congrFun eq i)
  have hz (p) (hp : p ∉ Set.range e) : spatialTerm h s k p = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ J := by
      by_contra! hall
      exact hp ⟨fun i ↦ ⟨p i, hall i⟩, rfl⟩
    have h0 : h i (squarePoint k (p i)) = 0 := by
      by_contra hh
      exact hi (hc i (p i) hh)
    rw [spatialTerm, spatialTest_zero s _ i h0, zero_mul, smul_zero]
  apply (he.hasSum_iff hz).mp
  unfold smearedMoment
  refine (hasSum_fintype _).congr_fun fun p ↦ ?_
  simp only [coefficients, Function.comp_apply, spatialTerm, spatialTest]
  rw [word_smul, ← pow_mul, smul_mul_assoc]
  rfl

variable {J : ℕ → Finset (ℤ × ℤ)}

/-- Each finite product is integrated against the limiting kernel on separated supports. -/
theorem tendsto_spatial (A : ArmInput) (hc : ∀ i, Continuous (h i))
    (hK : ∀ i, IsCompact (K i)) (hs : ∀ i, Function.support (h i) ⊆ K i)
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hJ : ∀ k, Covers h k (J k))
    (s : Fin n → Bool) :
    Tendsto (fun k ↦ smearedMoment (unitPlane k) (grid k (J k)) (coefficients h k (J k)) s)
      atTop (𝓝 (∫ x, spatialTest h s x * A.F n s x)) := by
  have ht := (A.normalized_lattice_sums s (isCompact_univ_pi hK) (product_separated hd)
    (continuous_spatialTest hc s) (spatialTest_support hs s)).2
  exact ht.congr' (.of_forall fun k ↦ (hasSum_spatial (hJ k) s).tsum_eq)

/-- Volume before mesh. The inner convergence is for the actual finite Potts expectation,
with all insertions evaluated on one sample. -/
theorem iterated_spatial (A : ArmInput) (hc : ∀ i, Continuous (h i))
    (hK : ∀ i, IsCompact (K i)) (hs : ∀ i, Function.support (h i) ⊆ K i)
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hJ : ∀ k, Covers h k (J k))
    (s : Fin n → Bool) :
    ∃ L : ℕ → ℂ, (∀ k, Tendsto (fun r ↦ (spinLaw (normalized k r)).expect
      (fun σ ↦ word s (smear (normalized k r) (grid k (J k)) (coefficients h k (J k)) σ)))
        atTop (𝓝 (L k))) ∧ Tendsto L atTop (𝓝 (∫ x, spatialTest h s x * A.F n s x)) := by
  refine ⟨_, ?_, tendsto_spatial A hc hK hs hd hJ s⟩
  exact fun k ↦ tendsto_smearedMoment (nested unitScale unitScale_pos k) _ _ _

/-- The same hierarchy obtained from the geometric input works for all separated
compactly supported tests, with one common finite window per mesh for all signs. -/
theorem square_spatial {D : BallData} (H : D.LocalInput) :
    ∃ F, SeparatedLimit F ∧ ChargedTest F ∧
      ∀ {n : ℕ} (h : Fin n → ℂ → ℂ), (∀ i, Continuous (h i)) →
        (∀ i, HasCompactSupport (h i)) →
        (Pairwise fun i j ↦ Disjoint (tsupport (h i)) (tsupport (h j))) →
        ∃ J : ℕ → Finset (ℤ × ℤ), (∀ k, Covers h k (J k)) ∧
          ∀ s : Fin n → Bool, Integrable (fun x ↦ spatialTest h s x * F n s x) volume ∧
            ∃ L : ℕ → ℂ, (∀ k, Tendsto (fun r ↦ (spinLaw (normalized k r)).expect
              (fun σ ↦ word s (smear (normalized k r) (grid k (J k)) (coefficients h k (J k)) σ)))
                atTop (𝓝 (L k))) ∧ Tendsto L atTop (𝓝 (∫ x, spatialTest h s x * F n s x)) := by
  have he := H.estimates.separated
  refine ⟨_, he, he.charged, ?_⟩
  intro n h hc hK hd
  have ht (i) : IsCompact (tsupport (h i)) := hK i
  have hs (i) := subset_tsupport (h i)
  obtain ⟨J, hJ⟩ := exists_windows ht hs
  let A := H.estimates.armInput
  refine ⟨J, hJ, fun s ↦ ⟨?_, iterated_spatial A hc ht hs hd hJ s⟩⟩
  exact (A.normalized_smeared_snap (μ := volume) s (isCompact_univ_pi ht)
    (product_separated hd) (continuous_spatialTest hc s)
    (spatialTest_support hs s)).integrable_limit

/-- With a joint weak limit and the individual order-`2n` bounds, the random expectation
equals the spatial integral. The marginal bounds may include coincident insertions. -/
theorem integral_eq_spatial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → Fin n → ℂ} (A : ArmInput)
    (hc : ∀ i, Continuous (h i)) (hK : ∀ i, IsCompact (K i))
    (hs : ∀ i, Function.support (h i) ⊆ K i)
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (hJ : ∀ k, Covers h k (J k))
    (hZ : Measurable Z)
    (hw : ∀ g : (Fin n → ℂ) → ℝ, Continuous g → (∃ C, ∀ z, |g z| ≤ C) →
      Tendsto (fun p : ℕ × ℕ ↦ (boxLaw p).expect (fun σ ↦
        g (smear (normalized p.1 p.2) (grid p.1 (J p.1)) (coefficients h p.1 (J p.1)) σ)))
          volumeFirst (𝓝 (∫ ω, g (Z ω) ∂μ)))
    (hb : ∀ i, ∃ C, ∀ᶠ k in atTop, absoluteMoment (unitPlane k)
      (grid k (J k)) (coefficients h k (J k) i) n ≤ C)
    (s : Fin n → Bool) :
    Integrable (fun ω ↦ word s (Z ω)) μ ∧
    Integrable (fun x ↦ spatialTest h s x * A.F n s x) volume ∧
    (∫ ω, word s (Z ω) ∂μ) = ∫ x, spatialTest h s x * A.F n s x := by
  let x := fun k ↦ grid k (J k)
  let f := fun k ↦ coefficients h k (J k)
  obtain ⟨hi, ht, _⟩ := square_of_joint (J := fun k ↦ ↥(J k)) (x := x) (f := f)
    hZ hw (box_bound_of_volume (J := fun k ↦ ↥(J k)) (x := x) (f := f) hb) s
  have hsp := A.normalized_smeared_snap (μ := volume) s (isCompact_univ_pi hK)
    (product_separated hd) (continuous_spatialTest hc s) (spatialTest_support hs s)
  exact ⟨hi, hsp.integrable_limit, tendsto_nhds_unique ht (tendsto_spatial A hc hK hs hd hJ s)⟩

end StatMech.ThreeState.MixedMoments
