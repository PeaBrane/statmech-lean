module

public import StatMech.CFT.Reflection.PairKernel
public import StatMech.CFT.Reflection.Turn

/-!
# Substitution on dimensionless pair vectors

The domain excludes the diagonal but includes pairs meeting the origin.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace StatMech.ThreeState.OS
open ThermalPair

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {W : ℂ → ℂ → H} {F : Correlations}
  {x y a s : ℂ} {f g : ℂ → ℂ} {T U : H →L[ℂ] H}

/-- A contraction taking every normalized pair to the pair at the image points. -/
structure Acts (W : ℂ → ℂ → H) (T : H →L[ℂ] H) (f : ℂ → ℂ) : Prop where
  bound : ‖T‖ ≤ 1
  good : ∀ {x y : ℂ}, Good x y → Good (f x) (f y)
  map : ∀ {x y : ℂ}, Good x y → T (unitPair W x y) = unitPair W (f x) (f y)

theorem Acts.comp (ht : Acts W T f) (hu : Acts W U g) :
    Acts W (T.comp U) (fun z ↦ f (g z)) where
  bound := (T.opNorm_comp_le U).trans
    ((mul_le_mul ht.bound hu.bound (norm_nonneg U) zero_le_one).trans_eq (mul_one _))
  good h := ht.good (hu.good h)
  map h := by rw [ContinuousLinearMap.comp_apply, hu.map h, ht.map (hu.good h)]

theorem Acts.congr (ht : Acts W T f) (he : ∀ z : ℂ, ‖z‖ < 1 → f z = g z) :
    Acts W T g where
  bound := ht.bound
  good h := by rw [← he _ h.1, ← he _ h.2.1]; exact ht.good h
  map h := by rw [← he _ h.1, ← he _ h.2.1, ht.map h]

theorem Good.turn_pair (h : Good x y) (ha : ‖a‖ < 1) : Good (turn a x) (turn a y) :=
  ⟨turn_mem ha h.1, turn_mem ha h.2.1, turn_ne ha h.1 h.2.1 h.2.2⟩

theorem Good.mul (h : Good x y) (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1) : Good (s*x) (s*y) := by
  refine ⟨?_, ?_, fun he ↦ h.2.2 (mul_left_cancel₀ hs he)⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans_lt h.1
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans_lt h.2.1

theorem unitPair_tendsto (R : PairSpace F W K) {ι : Type*} {l : Filter ι}
    {u v : ι → ℂ} (hx : Tendsto u l (𝓝 x)) (hy : Tendsto v l (𝓝 y))
    (h : Good x y) (h' : ∀ᶠ i in l, Good (u i) (v i)) :
    Tendsto (fun i ↦ unitPair W (u i) (v i)) l (𝓝 (unitPair W x y)) := by
  have hw := (R.continuity (x,y) h).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx.prodMk_nhds hy, h'⟩)
  exact (((hx.sub hy).norm.rpow_const (Or.inl (norm_sub_pos_iff.mpr h.2.2).ne')).ofReal).smul hw

theorem acts_dilation [CompleteSpace H] (I : SquareBox.ArmInput) (R : PairSpace I.F W K)
    (hu : NeutralPairUpper I.F) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Acts W (R.dilation I hu r) (fun z ↦ r * z) where
  bound := R.dilation_norm I hu r
  good h := h.mul (Complex.ofReal_ne_zero.mpr hr.ne')
    (by rw [Complex.norm_of_nonneg hr.le]; exact hr'.le)
  map {x y} h := by
    rw [unitPair, map_smul, R.dilation_pair I hu x y h.1 h.2.1 h.2.2 r hr hr', unitPair,
      ← mul_sub, norm_mul, Complex.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _),
      smul_smul, Complex.ofReal_mul, mul_comm]

end StatMech.ThreeState.OS
