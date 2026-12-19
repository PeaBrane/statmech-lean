module

public import StatMech.CFT.SpinReconstruction
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Comparing scalar factorizations in a common right frame

The right blocks and their unitary changes of coordinates are fixed independently of
the correlations. Each theory supplies scalar identities on the physical slice, both
at regular points and on the punctured pair cover. Polarization forces the changes
of coordinates of the left columns. This applies on the pair cover as well, where
the cleared right germs inherit independence from the regular charts.
`Factorization.of_scaling` recovers the left Euler equation from scaling of the
scalar correlations and right germs under positive real dilations.

The two theories can start with different three-point couplings. The low-point
theorem identifies them before the descendant series are subtracted.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech.ThreeState
namespace Fusion

abbrev Points (n : ℕ) := Fin (n + 1) → ℂ
abbrev Pair (n : ℕ) := Fin (n + 1) × Fin (n + 1)

variable {n d : ℕ} {s : Fin (n + 1) → Bool} {p : Pair n} {y : Points n}

def contract (v : Column d) (b : Fin d → ℂ) : ℂ := ∑ k, v k * b k

theorem contract_sub (u v : Column d) (b : Fin d → ℂ) :
    contract (u - v) b = contract u b - contract v b := by
  simp [contract, sub_mul, sum_sub_distrib]

theorem contract_scale (a : ℂ) (v : Column d) (b : Fin d → ℂ) :
    contract (a • v) b = a * contract v b := by
  simp [contract, mul_sum, mul_assoc]

theorem coordinate {f : Points n → Column d} (h : AnalyticAt ℂ f y) (k : Fin d) :
    AnalyticAt ℂ (fun z ↦ f z k) y :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d ↦ ℂ) k).analyticAt (f y)).comp h

private theorem transform (T : Column d ≃ₗᵢ[ℂ] Column d) {f : Points n → Column d}
    (h : AnalyticAt ℂ f y) : AnalyticAt ℂ (fun z ↦ T (f z)) y :=
  (T.toLinearIsometry.toContinuousLinearMap.analyticAt (f y)).comp h

/-- A frame of independent right germs. Changes of basis are specified by their
dual action on test vectors, locally constant on each overlap. -/
structure RightCharts (n : ℕ) where
  Index : Type
  domain : Index → Set (Points n)
  isOpen : ∀ i, IsOpen (domain i)
  separated : ∀ i y, y ∈ domain i → Function.Injective y
  cover : ∀ y, Function.Injective y → ∃ i, y ∈ domain i
  dim : ℕ
  B : Index → Fin dim → Points n → ℂ
  analytic : ∀ i y, y ∈ domain i → ∀ k, AnalyticAt ℂ (B i k) (star y)
  independent : ∀ i y, y ∈ domain i → IndependentAt (B i) (star y)
  overlap : ∀ i j y, y ∈ domain i → y ∈ domain j →
    ∃ T : Column dim ≃ₗᵢ[ℂ] Column dim, ∀ᶠ z in 𝓝 y, ∀ v,
      contract v (fun k ↦ B i k (star z)) = contract (T v) (fun k ↦ B j k (star z))

variable {C : RightCharts n} {D E : Points n → ℂ}

theorem RightCharts.extract {i : C.Index} (hy : y ∈ C.domain i)
    {U V : Points n → Column C.dim} (hu : AnalyticAt ℂ U y) (hv : AnalyticAt ℂ V y)
    (he : ∀ᶠ z in 𝓝 y, contract (U z) (fun k ↦ C.B i k (star z)) =
      contract (V z) (fun k ↦ C.B i k (star z))) : U y = V y := by
  have h := extract_real (L := fun z k ↦ (U z - V z) k)
    (coordinate (hu.sub hv)) (C.analytic i y hy) (C.independent i y hy)
    (he.mono fun z hz ↦ (contract_sub _ _ _).trans (sub_eq_zero.mpr hz))
  exact sub_eq_zero.mp (PiLp.ext fun k ↦ h.self_of_nhds k)

/-- A single scalar correlation in the regular charts. No left transition
or regular-to-collision transition is included. -/
structure Factorization (C : RightCharts n) (D : Points n → ℂ) where
  left : C.Index → Points n → Column C.dim
  analytic : ∀ i y, y ∈ C.domain i → AnalyticAt ℂ (left i) y
  euler : ∀ i y, y ∈ C.domain i →
    fderiv ℂ (left i) y y = ((-((n + 1 : ℕ) : ℝ) / 15 : ℝ) : ℂ) • left i y
  scalar : ∀ i y, y ∈ C.domain i →
    D y = contract (left i y) (fun k ↦ C.B i k (star y))

namespace Factorization

def scale (f : Factorization C D) (a : ℂ) : Factorization C (fun z ↦ a * D z) where
  left i z := a • f.left i z
  analytic i y h := (f.analytic i y h).const_smul (c := a)
  euler i y h := by
    rw [fderiv_fun_const_smul (f.analytic i y h).differentiableAt, smul_apply,
      f.euler i y h, smul_comm]
  scalar i y h := by rw [f.scalar i y h, contract_scale]

def sub (f : Factorization C D) (r : Factorization C E) :
    Factorization C (fun z ↦ D z - E z) where
  left i z := f.left i z - r.left i z
  analytic i y h := (f.analytic i y h).sub (r.analytic i y h)
  euler i y h := by
    rw [fderiv_fun_sub (f.analytic i y h).differentiableAt (r.analytic i y h).differentiableAt,
      sub_apply, f.euler i y h, r.euler i y h, smul_sub]
  scalar i y h := by rw [f.scalar i y h, r.scalar i y h, contract_sub]

def atlas (f : Factorization C D) : ChiralAtlas D where
  Index := C.Index
  domain := C.domain
  isOpen := C.isOpen
  separated := C.separated
  cover := C.cover
  dim _ := C.dim
  left := f.left
  right i z k := C.B i k (star z)
  holomorphic i y h := (f.analytic i y h).differentiableAt
  factor := f.scalar
  overlap i j y hi hj := by
    obtain ⟨T, ht⟩ := C.overlap i j y hi hj
    refine ⟨T, RightCharts.extract hj (transform T (f.analytic i y hi)) (f.analytic j y hj) ?_⟩
    filter_upwards [ht, (C.isOpen i).mem_nhds hi, (C.isOpen j).mem_nhds hj] with z hz h₁ h₂
    exact (hz _).symm.trans ((f.scalar i z h₁).symm.trans (f.scalar j z h₂))

theorem dilation (f : Factorization C D) :
    f.atlas.Dilation (-((n + 1 : ℕ) : ℝ) / 15) := f.euler

end Factorization

/-- Scaling of the common right germs along positive real dilations close to one. -/
def RightCharts.Scales (C : RightCharts n) (d : ℝ) : Prop :=
  ∀ i y, y ∈ C.domain i → ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ z in 𝓝 y, ∀ k,
    C.B i k (star ((Real.exp t : ℂ) • z)) =
      (Real.exp (t * d) : ℂ) * C.B i k (star z)

/-- The spin primary scaling law for a scalar correlation at separated points. -/
def ScalarScaling (D : Points n → ℂ) (d : ℝ) : Prop :=
  ∀ z, Function.Injective z → ∀ t : ℝ,
    D ((Real.exp t : ℂ) • z) = (Real.exp (t * d) : ℂ) ^ 2 * D z

/-- Scalar covariance suffices to recover the chiral Euler equation. Only the
real direction of the complex derivative is needed. -/
theorem RightCharts.euler_of_scaling {d : ℝ} (hc : C.Scales d) (hd : ScalarScaling D d)
    {i : C.Index} (hy : y ∈ C.domain i) {U : Points n → Column C.dim}
    (ha : ∀ z, z ∈ C.domain i → AnalyticAt ℂ U z)
    (hs : ∀ z, z ∈ C.domain i → D z = contract (U z) (fun k ↦ C.B i k (star z))) :
    fderiv ℂ U y y = (d : ℂ) • U y := by
  let scale (t : ℝ) (z : Points n) := (Real.exp t : ℂ) • z
  have hz : HasDerivAt (fun t ↦ scale t y) y 0 := by
    simpa [scale] using (Real.hasDerivAt_exp 0).ofReal_comp.smul_const y
  have h₀ : scale 0 y = y := by simp [scale]
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), scale t y ∈ C.domain i :=
    hz.continuousAt.eventually ((C.isOpen i).mem_nhds (show scale 0 y ∈ _ by rwa [h₀]))
  have he : (fun t ↦ U (scale t y)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ (Real.exp (t * d) : ℂ) • U y) := by
    filter_upwards [hc i y hy, ht] with t hright hty
    let a := (Real.exp (t * d) : ℂ)
    have hua : AnalyticAt ℂ (fun z ↦ U (scale t z)) y :=
      (ha _ hty).comp (f := scale t) (analyticAt_id.const_smul (c := (Real.exp t : ℂ)))
    have hva : AnalyticAt ℂ (fun z ↦ a • U z) y := (ha y hy).const_smul (c := a)
    refine RightCharts.extract hy hua hva ?_
    have ht' : Continuous (scale t) := continuous_const_smul (Real.exp t : ℂ)
    filter_upwards [hright, (C.isOpen i).mem_nhds hy,
      ht'.continuousAt.eventually ((C.isOpen i).mem_nhds hty)] with z hB hi hi'
    have hone : D (scale t z) = a ^ 2 * D z := hd z (C.separated i z hi) t
    rw [hs _ hi', hs z hi] at hone
    have hne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    apply mul_left_cancel₀ hne
    calc
      _ = contract (U (scale t z)) (fun k ↦ C.B i k (star (scale t z))) := by
        rw [contract, contract, mul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [hB k, mul_left_comm]
      _ = a ^ 2 * contract (U z) (fun k ↦ C.B i k (star z)) := hone
      _ = _ := by simp [contract, mul_sum, sq, mul_assoc]
  have hder : HasDerivAt (fun t ↦ U (scale t y)) (fderiv ℂ U y y) 0 := by
    have hU := ((ha y hy).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have hU' : HasFDerivAt U ((fderiv ℂ U y).restrictScalars ℝ) (scale 0 y) := by
      rw [h₀]
      exact hU
    exact hU'.comp_hasDerivAt 0 hz
  have hscalar : HasDerivAt (fun t : ℝ ↦ (Real.exp (t * d) : ℂ)) (d : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const d).exp.ofReal_comp
  exact hder.unique ((hscalar.smul_const (U y)).congr_of_eventuallyEq he)

/-- A constructor using only the two scaling laws and local analytic factorizations. -/
def Factorization.of_scaling (hc : C.Scales (-((n + 1 : ℕ) : ℝ) / 15))
    (hd : ScalarScaling D (-((n + 1 : ℕ) : ℝ) / 15)) (U : C.Index → Points n → Column C.dim)
    (ha : ∀ i z, z ∈ C.domain i → AnalyticAt ℂ (U i) z)
    (hs : ∀ i z, z ∈ C.domain i → D z = contract (U i z) (fun k ↦ C.B i k (star z))) :
    Factorization C D where
  left := U
  analytic := ha
  euler i _ h := RightCharts.euler_of_scaling hc hd h (ha i) (hs i)
  scalar := hs

/-- A regular point on the fifteenth-root cover. -/
def Sheet (p : Pair n) (w : Points n × ℂ) : Prop :=
  Function.Injective w.1 ∧ w.2 ^ 15 = w.1 p.1 - w.1 p.2

private theorem branch {w : Points n × ℂ} (hp : p ∈ pairs (n + 1)) (hw : Sheet p w) :
    ∃ ξ : Points n → ℂ, AnalyticAt ℂ ξ w.1 ∧ ξ w.1 = w.2 ∧ ξ w.1 ≠ 0 ∧
      ∀ z, ξ z ^ 15 = z p.1 - z p.2 := by
  have hn : w.2 ^ 15 ≠ 0 := hw.2.symm ▸ sub_ne_zero.mpr (hw.1.ne (mem_filter.mp hp).2.ne)
  let q (z : Points n) := (z p.1 - z p.2) / w.2 ^ 15
  have hq : q w.1 = 1 := by simp only [q, ← hw.2, div_self hn]
  have ha : AnalyticAt ℂ q w.1 := by
    exact (((ContinuousLinearMap.proj p.1 : Points n →L[ℂ] ℂ).analyticAt w.1).sub
      ((ContinuousLinearMap.proj p.2 : Points n →L[ℂ] ℂ).analyticAt w.1)).div
      analyticAt_const hn
  let ξ (z : Points n) := w.2 * q z ^ (((15 : ℕ) : ℂ)⁻¹)
  have he : ξ w.1 = w.2 := by simp [ξ, hq]
  refine ⟨ξ, analyticAt_const.mul (ha.cpow analyticAt_const (by simp [hq])), he, ?_, ?_⟩
  · rw [he]
    exact fun h ↦ hn (by simp [h])
  · intro z
    dsimp only [ξ, q]
    rw [mul_pow, Complex.cpow_nat_inv_pow _ (by decide), mul_div_cancel₀ _ hn]

/-- Every collision is approached by regular points of the pair cover.
Choose the parameter on a line so that the root itself is the parameter upstairs. -/
private theorem approach (hp : p ∈ pairs (n + 1)) (hy : y p.1 = y p.2)
    {P : Points n × ℂ → Prop} (h : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), P w) :
    ∃ w, Sheet p w ∧ P w := by
  let b (i : Fin (n + 1)) := (i.val : ℂ)
  have hb : Function.Injective b := fun _ _ e ↦ Fin.ext (Nat.cast_injective (R := ℂ) e)
  have hn := sub_ne_zero.mpr (hb.ne (mem_filter.mp hp).2.ne)
  let t (ξ : ℂ) := ξ ^ 15 / (b p.1 - b p.2)
  have ht : Tendsto t (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
    simpa [t] using ((continuous_id.pow 15).div_const (b p.1 - b p.2)).continuousWithinAt
      (x := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ) |>.tendsto
  have hl : Tendsto (fun ξ ↦ line y b (t ξ)) (𝓝[≠] 0) (𝓝 y) := by
    have h₀ : line y b 0 = y := by ext i; simp [line]
    simpa only [h₀, Function.comp_def] using
      (differentiable_line y b 0).continuousAt.tendsto.comp ht
  let S := (pairs (n + 1)).image (collisionTime y b)
  have he : 0 ∉ S.erase 0 := notMem_erase _ _
  have hS := ht.eventually ((S.erase 0).finite_toSet.isClosed.isOpen_compl.eventually_mem he)
  obtain ⟨ξ, hh, hs, hx⟩ := (((hl.prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually h).and
      (hS.and self_mem_nhdsWithin)).exists
  have htne : t ξ ≠ 0 := div_ne_zero (pow_ne_zero _ hx) hn
  refine ⟨(line y b (t ξ), ξ), ⟨injective_line hb fun e ↦ hs (mem_erase.mpr ⟨htne, e⟩), ?_⟩, hh⟩
  dsimp only
  rw [line_sub y hb hp, show collisionTime y b p = 0 by simp [collisionTime, hy], sub_zero]
  exact (mul_div_cancel₀ _ hn).symm

/-- The dual test of a pair germ uses the conjugate root. Equal pairs allow
a simple pole, neutral pairs a double pole. -/
def pairValue (s : Fin (n + 1) → Bool) (p : Pair n) (B : Fin d → Points n → ℂ)
    (w : Points n × ℂ) (v : Column d) : ℂ :=
  (star w.2) ^ (if s p.1 = s p.2 then (-1 : ℤ) else -2) *
    contract v (fun k ↦ B k (star (lifted p w)))

/-- Right germs in the collision frame and their continuation to nearby charts.
The unitary map acts on arbitrary test vectors independently of the physical left data. -/
structure PairChart (C : RightCharts n) (s : Fin (n + 1) → Bool) (p : Pair n)
    (y : Points n) where
  B : Fin C.dim → Points n → ℂ
  analytic : ∀ k, AnalyticAt ℂ (B k) (star y)
  transition : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Sheet p w →
    ∃ i, w.1 ∈ C.domain i ∧ ∃ T : Column C.dim ≃ₗᵢ[ℂ] Column C.dim,
      ∀ᶠ u in 𝓝 w, Sheet p u → ∀ v, pairValue s p B u v =
        contract (T v) (fun k ↦ C.B i k (star u.1))

namespace PairChart
variable (A : PairChart C s p y)

private theorem section_tendsto {w : Points n × ℂ} {ξ : Points n → ℂ}
    (ha : AnalyticAt ℂ ξ w.1) (he : ξ w.1 = w.2) :
    Tendsto (fun z ↦ (z, ξ z)) (𝓝 w.1) (𝓝 w) := by
  simpa only [he, Prod.mk.eta, id_eq] using tendsto_id.prodMk_nhds ha.continuousAt.tendsto

/-- A relation between cleared germs descends to one regular chart along a
local analytic section of the cover. There the right frame detects every vector. -/
theorem independent (hp : p ∈ pairs (n + 1)) (hy : y p.1 = y p.2) :
    IndependentAt A.B (star y) := by
  intro c hc k
  let v : Column C.dim := WithLp.toLp 2 c
  obtain ⟨w, hw, ht, hz⟩ := approach hp hy
    (A.transition.and ((lifted_tendsto hy).star.eventually hc).eventually_nhds)
  obtain ⟨i, hi, T, hT⟩ := ht hw
  obtain ⟨ξ, ha, he, _, hξ⟩ := branch hp hw
  have hsec := section_tendsto ha he
  have hzero : T v = T 0 := by
    refine RightCharts.extract (C := C) (U := fun _ ↦ T v) (V := fun _ ↦ T 0)
      hi analyticAt_const analyticAt_const ?_
    filter_upwards [hsec.eventually hT, hsec.eventually hz, (C.isOpen i).mem_nhds hi]
      with z h₁ h₂ h₃
    have hs : Sheet p (z, ξ z) := ⟨C.separated i _ h₃, hξ z⟩
    rw [← h₁ hs, ← h₁ hs]
    have hzero' : contract v (fun j ↦ A.B j (star (lifted p (z, ξ z)))) = 0 := h₂
    rw [pairValue, hzero', pairValue]
    simp [contract]
  exact congrArg (fun u : Column C.dim ↦ u k) (T.injective hzero)

/-- A scalar factorization on the cover determines the regular chiral length.
In particular the same frame works simultaneously for arbitrary subtractions. -/
theorem length (hp : p ∈ pairs (n + 1)) (f : Factorization C D)
    (P : Points n × ℂ → Column C.dim)
    (ha : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Sheet p w → AnalyticAt ℂ P w)
    (he : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Sheet p w → D w.1 = pairValue s p A.B w (P w)) :
    ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Sheet p w → f.atlas.length w.1 = ‖P w‖ := by
  filter_upwards [A.transition, ha, he.eventually_nhds] with w ht hw' hne
  intro hw
  obtain ⟨i, hi, T, hT⟩ := ht hw
  obtain ⟨ξ, hξa, hξe, _, hξ⟩ := branch hp hw
  have hsec := section_tendsto hξa hξe
  have han : AnalyticAt ℂ (fun z ↦ P (z, ξ z)) w.1 := by
    have hag : AnalyticAt ℂ P (w.1, ξ w.1) := by rw [hξe]; exact hw' hw
    exact hag.comp (f := fun z ↦ (z, ξ z)) (analyticAt_id.prod hξa)
  have hleft : f.left i w.1 = T (P (w.1, ξ w.1)) := by
    refine RightCharts.extract hi (f.analytic i _ hi) (transform T han) ?_
    filter_upwards [hsec.eventually hT, hsec.eventually hne, (C.isOpen i).mem_nhds hi]
      with z h₁ h₂ h₃
    have hs : Sheet p (z, ξ z) := ⟨C.separated i _ h₃, hξ z⟩
    exact (f.scalar i z h₃).symm.trans ((h₂ hs).trans (h₁ hs _))
  rw [hξe, Prod.mk.eta] at hleft
  exact (f.atlas.length_eq (i := i) hi).trans ((congrArg norm hleft).trans (T.norm_map _))

end PairChart

theorem analytic_lifted (p : Pair n) (w : Points n × ℂ) :
    AnalyticAt ℂ (lifted p) w := by
  have ha (j : Fin (n + 1)) : AnalyticAt ℂ (fun v : Points n × ℂ ↦ v.1 j) w :=
    ((ContinuousLinearMap.proj j : Points n →L[ℂ] ℂ).analyticAt w.1).comp
      (f := Prod.fst) analyticAt_fst
  refine AnalyticAt.pi (f := fun i z ↦ lifted p z i) fun i ↦ ?_
  by_cases hi : i = p.2
  · simp only [lifted, hi, Function.update_self]
    exact (ha p.1).sub analyticAt_snd
  · simpa only [lifted, Function.update_of_ne hi] using ha i

/-- The two summands on the left of the tensor product. -/
def channel (s : Fin (n + 1) → Bool) (p : Pair n) (L R : Points n → Column d)
    (w : Points n × ℂ) : Column d :=
  w.2 ^ (-1 : ℤ) • L (lifted p w) + w.2 ^ (-order s p) • R (lifted p w)

theorem channel_scale (a : ℂ) (s : Fin (n + 1) → Bool) (p : Pair n)
    (L R : Points n → Column d) (w : Points n × ℂ) :
    channel s p (fun z ↦ a • L z) (fun z ↦ a • R z) w = a • channel s p L R w := by
  rw [channel, channel, smul_add, smul_comm _ a, smul_comm (w.2 ^ (-order s p)) a]

theorem analytic_channel (hp : p ∈ pairs (n + 1)) (hy : y p.1 = y p.2)
    {L R : Points n → Column d} (hl : AnalyticAt ℂ L y) (hr : AnalyticAt ℂ R y) :
    ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Sheet p w → AnalyticAt ℂ (channel s p L R) w := by
  filter_upwards [(lifted_tendsto hy).eventually hl.eventually_analyticAt,
    (lifted_tendsto hy).eventually hr.eventually_analyticAt] with w h₁ h₂
  intro hw
  have hn : w.2 ≠ 0 := by
    intro hz
    exact hw.1.ne (mem_filter.mp hp).2.ne (sub_eq_zero.mp (hw.2.symm.trans (by simp [hz])))
  have ha : AnalyticAt ℂ Prod.snd w := analyticAt_snd
  exact ((ha.zpow (n := -1) hn).smul (h₁.comp (analytic_lifted p w))).add
    ((ha.zpow (n := -order s p) hn).smul (h₂.comp (analytic_lifted p w)))

variable {F G : Correlations} {g : ℂ} {A : PairChart C s p y} {W : WardData p}

/-- One theory's scalar identities. Both the full correlation and the spin
projection are tested only with the physical conjugate right argument. -/
structure Expansion (A : PairChart C s p y) (W : WardData p) (F : Correlations) (g : ℂ) where
  L : Points n → Column C.dim
  R : Points n → Column C.dim
  spin : AnalyticAt ℂ L y
  residual : AnalyticAt ℂ R y
  scalar : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Sheet p w →
    F (n + 1) s w.1 = pairValue s p A.B w (channel s p L R w)
  ward : s p.1 = s p.2 → ∀ᶠ z in 𝓝 y,
    HasSum (level W g F s z) (contract (L z) (fun k ↦ A.B k (star z)))
  neutral : s p.1 ≠ s p.2 → L = 0

theorem Expansion.compare (hp : p ∈ pairs (n + 1)) (hy : y p.1 = y p.2)
    (f : Factorization C (F (n + 1) s)) (r : Factorization C (G (n + 1) s))
    (a : Expansion A W F g) (b : Expansion A W G g) :
    PairExpansion F G g s (f.sub r).atlas.length p y := by
  let L (z : Points n) := a.L z - b.L z
  let R (z : Points n) := a.R z - b.R z
  have hl : AnalyticAt ℂ L y := a.spin.sub b.spin
  have hr : AnalyticAt ℂ R y := a.residual.sub b.residual
  have hres : ContinuousAt (fun w ↦ R (lifted p w)) (y, (0 : ℂ)) := by
    have h₀ : lifted p (y, 0) = y := by simp [lifted, hy]
    exact (show ContinuousAt R (lifted p (y, 0)) by rw [h₀]; exact hr.continuousAt).comp
      (analytic_lifted _ _).continuousAt
  refine ⟨C.dim, L, fun w ↦ R (lifted p w), ?_, hres, ?_⟩
  · split
    next he =>
      refine ⟨W, A.B, coordinate hl, A.analytic, A.independent hp hy, ?_⟩
      filter_upwards [a.ward he, b.ward he] with z ha hb
      change HasSum _ (contract (a.L z - b.L z) (fun k ↦ A.B k (star z)))
      rw [contract_sub]
      exact ha.sub hb
    next hne =>
      funext z
      simp [L, a.neutral hne, b.neutral hne]
  · have h := A.length hp (f.sub r) (channel s p L R) (analytic_channel hp hy hl hr)
    refine (h ?_).mono fun w hw hinj hpow ↦ hw ⟨hinj, hpow⟩
    filter_upwards [a.scalar, b.scalar] with w ha hb
    intro hw
    have he : channel s p L R w = channel s p a.L a.R w - channel s p b.L b.R w := by
      simp only [channel, L, R, smul_sub]
      abel
    rw [ha hw, hb hw, he, pairValue, pairValue, pairValue, contract_sub, mul_sub]

/-- The same simple collision, used to index both theories' expansions. -/
structure Collision (n : ℕ) where
  p : Pair n
  mem : p ∈ pairs (n + 1)
  y : Points n
  diagonal : y p.1 = y p.2
  simple : ∀ q ∈ pairs (n + 1), y q.1 = y q.2 → q = p

/-- Common geometric and Ward data for one charge word. -/
structure Basis (s : Fin (n + 1) → Bool) where
  regular : RightCharts n
  pair : ∀ c : Collision n, PairChart regular s c.p c.y
  ward : ∀ c : Collision n, WardData c.p

def Basis.Realizes (B : Basis s) (F : Correlations) (g : ℝ) : Prop :=
  Nonempty (Factorization B.regular (F (n + 1) s)) ∧
    ∀ c, Nonempty (Expansion (B.pair c) (B.ward c) F g)

end Fusion

/-- Only one representative of each neutral orbit above order four is needed. -/
structure FusionFamily where
  basis : ∀ n : ℕ, 4 < n + 1 → ∀ s : Fin (n + 1) → Bool, s 0 = true →
    ∑ i, clock (s i) = 0 → Fusion.Basis s

def FusionFamily.Realizes (C : FusionFamily) (F : Correlations) (g : ℝ) : Prop :=
  ∀ n hn s hs hz, (C.basis n hn s hs hz).Realizes F g

variable {C : FusionFamily} {F G : Correlations} {g g' : ℝ}

theorem FusionFamily.higherFusion (hf : C.Realizes F g) (hr : C.Realizes G g) :
    HigherFusion F G g := by
  intro n hn s hs hz
  obtain ⟨⟨f⟩, a⟩ := hf n hn s hs hz
  obtain ⟨⟨r⟩, b⟩ := hr n hn s hs hz
  refine ⟨(f.sub r).atlas, (f.sub r).dilation, ?_⟩
  intro p hp y hy hu
  let c : Fusion.Collision n := ⟨p, hp, y, hy, hu⟩
  exact Fusion.Expansion.compare hp hy f r (a c).some (b c).some

/-- All orders with independent scalar realizations in a common family of right frames.
The low-point data need not be supplied in a common normalization. -/
theorem SpinLimit.reconstruct_of_fusionFamily {M : ℕ → SpinMesh}
    (h : SpinLimit M F) (hp : PairScaling M) (hg : SpinLaws G) (hb : SpinBase G)
    (hf : SpinForms F g) (hr : SpinForms G g') (hpos : 0 ≤ g')
    (f : C.Realizes F g) (r : C.Realizes G g') :
    g = g' ∧ 0 < g ∧ ∀ k, Agree F G k := by
  have he := h.amplitude_eq hf.three hpos (hf.data.unique (hr.data.rebase hf.N)).1
  subst g'
  exact h.reconstruct hp hg hb hf hr hpos (FusionFamily.higherFusion f r)

theorem SpinExhaustion.reconstruct_of_fusionFamily {L : ℕ → ℕ → SpinMesh}
    {B : ℕ → Correlations} (W : SpinExhaustion L) (ht : IteratedSpinLimit L B F)
    (hb : SpinBase F) (hg : SpinLaws G) (hb' : SpinBase G) (hf : SpinForms F g)
    (hr : SpinForms G g') (hpos : 0 ≤ g') (f : C.Realizes F g) (r : C.Realizes G g') :
    g = g' ∧ 0 < g ∧ ∀ k, Agree F G k := by
  obtain ⟨_, _, h, hp⟩ := W.diagonal ht hb
  exact h.reconstruct_of_fusionFamily hp hg hb' hf hr hpos f r

end StatMech.ThreeState
