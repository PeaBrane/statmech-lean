module

public import StatMech.CFT.SpinDescendants
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The first Ward contour in coordinates at zero, one and infinity

For a negative mode `m`, the vector field `z^(m+1) - z` has one designated mode at zero
and vanishes at both spectators. In the reciprocal chart its coefficient acquires the
Jacobian of inversion. The spectator entries below are the negatives of the Taylor
coefficients of degree `k+1`, as the two contours move to the opposite side of the identity.
The tensor satisfying these Ward identities is still an input.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.SpinAnchor
open GradeTransfer ProductSupport ProbeSewing SquareBox

namespace FirstContour

def field (m : ℤ) (z : ℂ) : ℂ := z ^ (m + 1) - z

/-- Remove the designated mode even for `m = -1`, when it is constant. -/
def remainder (m : ℤ) (z : ℂ) : ℂ := field m z - z ^ (m + 1)

theorem remainder_eq (m : ℤ) : remainder m = fun z ↦ -z := by
  funext z
  simp [remainder, field]

theorem remainder_deriv (m : ℤ) : HasDerivAt (remainder m) (-1) 0 := by
  rw [remainder_eq]
  exact (hasDerivAt_id' (0 : ℂ)).neg

theorem field_one (m : ℤ) : field m 1 = 0 := by simp [field]

theorem field_deriv_one (m : ℤ) : HasDerivAt (field m) (m : ℂ) 1 := by
  simpa using!
    (hasDerivAt_zpow (m + 1) (1 : ℂ) (Or.inl one_ne_zero)).fun_sub (hasDerivAt_id' 1)

/-- The polynomial continuation in the chart `w = 1/z` for `m < 0`. -/
def reciprocal (m : ℤ) (w : ℂ) : ℂ := w - w ^ ((-m).toNat + 1)

theorem reciprocal_eq {m : ℤ} (hm : m < 0) {w : ℂ} (hw : w ≠ 0) :
    reciprocal m w = -(w ^ 2) * field m w⁻¹ := by
  have hp : w ^ 2 * (w⁻¹) ^ (m + 1) = w ^ ((-m).toNat + 1) := by
    rw [inv_zpow', ← zpow_natCast w 2, ← zpow_add₀ hw, ← zpow_natCast w ((-m).toNat + 1)]
    congr 1
    omega
  have hi : w ^ 2 * w⁻¹ = w := by rw [sq, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  rw [reciprocal, field, neg_mul, mul_sub, hp, hi, neg_sub]

theorem reciprocal_transform {m : ℤ} (hm : m < 0) {w : ℂ} (hw : w ≠ 0) :
    reciprocal m w = deriv (fun z : ℂ ↦ z⁻¹) w⁻¹ * field m w⁻¹ := by
  rw [reciprocal_eq hm hw, (hasDerivAt_inv (inv_ne_zero hw)).deriv, inv_pow, inv_inv]

theorem reciprocal_zero (m : ℤ) : reciprocal m 0 = 0 := by simp [reciprocal]

theorem reciprocal_deriv_zero {m : ℤ} (hm : m < 0) :
    HasDerivAt (reciprocal m) 1 0 := by
  have hn : (-m).toNat ≠ 0 := by omega
  simpa [zero_pow hn] using!
    (hasDerivAt_id' (0 : ℂ)).fun_sub (hasDerivAt_pow ((-m).toNat + 1) 0)

/-- Moving mode `k` at a spectator across the equality negates its coefficient. -/
def signedCoeff (f : ℂ → ℂ) (c : ℂ) (k : ℕ) : ℂ :=
  -(((k + 1).factorial : ℂ)⁻¹ * iteratedDeriv (k + 1) f c)

theorem signedCoeff_zero (f : ℂ → ℂ) (c : ℂ) : signedCoeff f c 0 = -deriv f c := by
  simp [signedCoeff, iteratedDeriv_one]

/-- The two chiralities use the same formula in their respective coordinates. -/
def residues : Residues where
  self _ m := -deriv (remainder m) 0
  next _ m := signedCoeff (field m) 1
  last _ m := signedCoeff (reciprocal m) 0

theorem standardFirst : StandardFirst residues := by
  intro s m hm
  simp only [residues, signedCoeff_zero, (remainder_deriv m).deriv,
    (field_deriv_one m).deriv, (reciprocal_deriv_zero hm).deriv, neg_neg, and_self]

theorem expansion_zero (s : Bool) (m : ℤ) (z : ℂ) :
    field m z = z ^ (m + 1) - residues.self s m * z := by
  simp [field, residues, (remainder_deriv m).deriv]

private theorem signed_expansion {f : ℂ → ℂ} {c z : ℂ} (hf : f c = 0)
    (ht : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c)
      (f z)) :
    HasSum (fun k : ℕ ↦ signedCoeff f c k * (z - c) ^ (k + 1)) (-f z) := by
  rw [← hasSum_nat_add_iff' 1] at ht
  simp only [Finset.sum_range_one, iteratedDeriv_zero, hf, smul_zero, sub_zero] at ht
  refine ht.neg.congr_fun fun k ↦ ?_
  simp only [signedCoeff, smul_eq_mul]
  ring

/-- The series at one converges throughout the disk avoiding the active puncture. -/
theorem expansion_one (s : Bool) (m : ℤ) {z : ℂ} (hz : ‖z - 1‖ < 1) :
    HasSum (fun k : ℕ ↦ residues.next s m k * (z - 1) ^ (k + 1)) (-field m z) := by
  have h0 : (0 : ℂ) ∉ Metric.ball (1 : ℂ) 1 := by simp
  have hd : DifferentiableOn ℂ (field m) (Metric.ball 1 1) :=
    (differentiableOn_zpow (m + 1) _ (Or.inl h0)).sub differentiableOn_id
  exact signed_expansion (field_one m)
    (Complex.hasSum_taylorSeries_on_ball hd (mem_ball_iff_norm.mpr hz))

/-- The reciprocal chart gives an entire polynomial. -/
theorem expansion_infinity (s : Bool) (m : ℤ) (w : ℂ) :
    HasSum (fun k : ℕ ↦ residues.last s m k * w ^ (k + 1)) (-reciprocal m w) := by
  have hd : Differentiable ℂ (reciprocal m) :=
    differentiable_id.sub (differentiable_id.pow _)
  simpa only [sub_zero] using! signed_expansion (reciprocal_zero m)
    (Complex.hasSum_taylorSeries_of_entire hd 0 w)

/-- At one, only the power term contributes above the linear coefficient. -/
theorem next_positive (s : Bool) (m : ℤ) {k : ℕ} (hk : 0 < k) :
    residues.next s m k =
      -(((k + 1).factorial : ℂ)⁻¹ * ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 1 - i)) := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (m + 1)) 1 :=
    analyticAt_id.fun_zpow one_ne_zero
  have hi : ContDiffAt ℂ (k + 1 : ℕ) (fun z : ℂ ↦ z) 1 := contDiffAt_id
  simp only [residues, signedCoeff]
  unfold field
  rw [iteratedDeriv_fun_sub ha.contDiffAt hi, iteratedDeriv_fun_id, iteratedDeriv_eq_iterate,
    iter_deriv_zpow]
  simp [hk.ne']

/-- At infinity the only positive mode appearing is `-m`, with unit coefficient. -/
theorem last_positive (s : Bool) (m : ℤ) {k : ℕ} (hk : 0 < k) :
    residues.last s m k = if (k : ℤ) = -m then 1 else 0 := by
  have hi : ContDiffAt ℂ (k + 1 : ℕ) (fun z : ℂ ↦ z) 0 := contDiffAt_id
  simp only [residues, signedCoeff]
  unfold reciprocal
  rw [iteratedDeriv_fun_sub hi (hi.pow _), iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
  by_cases he : (k : ℤ) = -m
  · have hn : (-m).toNat = k := by omega
    simp [hn, hk.ne', he, Nat.factorial_ne_zero]
  have hn : k ≠ (-m).toNat := by omega
  simp [he, hk.ne', hn]

open Filter Topology

/-- Local expansions on punctured neighborhoods suffice. The last sum represents the
negative of the transformed field, so the two minus signs there cancel. -/
structure Expands (c : Residues) : Prop where
  zero : ∀ s m, m < 0 → ∀ᶠ z : ℂ in 𝓝[≠] 0,
    field m z = z ^ (m + 1) - c.self s m * z
  one : ∀ s m, m < 0 → ∀ᶠ u : ℂ in 𝓝[≠] 0,
    HasSum (fun k : ℕ ↦ c.next s m k * u ^ (k + 1)) (-field m (1 + u))
  infinity : ∀ s m, m < 0 → ∀ᶠ w : ℂ in 𝓝[≠] 0,
    HasSum (fun k : ℕ ↦ c.last s m k * w ^ (k + 1)) (w ^ 2 * field m w⁻¹)

theorem expands : Expands residues where
  zero s m _ := Eventually.of_forall (expansion_zero s m)
  one s m _ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)] with u hu
    have h : ‖1 + u - 1‖ < 1 := by simpa [mem_ball_iff_norm] using hu
    simpa using expansion_one s m h
  infinity s m hm := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa only [reciprocal_eq hm (show w ≠ 0 from hw), neg_mul, neg_neg]
      using expansion_infinity s m w

private theorem unique_series {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun k ↦ a k * z ^ (k + 1)) (f z))
    (hb : ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun k ↦ b k * z ^ (k + 1)) (f z)) :
    a = b := by
  -- The difference has no constant term, so its zero sum extends across the puncture.
  let d : ℕ → ℂ := fun n ↦ Nat.casesOn n 0 (fun k ↦ a k - b k)
  have h : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n ↦ d n * z ^ n) 0 := by
    rw [eventually_nhdsWithin_iff] at ha hb
    filter_upwards [ha, hb] with z hz hz'
    rw [← hasSum_nat_add_iff' 1]
    rw [Finset.sum_range_one, show d 0 = 0 from rfl, zero_mul, sub_zero]
    change HasSum (fun k ↦ (a k - b k) * z ^ (k + 1)) 0
    by_cases he : z = 0
    · simp [he]
    simpa only [sub_self, sub_mul] using (hz he).sub (hz' he)
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp h
  -- Convergence at one nonzero point bounds the formal series' radius from below.
  obtain ⟨w, hw, hwr⟩ := NormedField.exists_norm_lt ℂ hr
  have hp : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
    refine ⟨‖w‖₊, ?_, ?_, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable
      simpa only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow]
        using (hs (show dist w 0 < r by simpa using hwr)).summable.norm
    · exact ENNReal.coe_pos.mpr (by exact_mod_cast hw)
    intro z hz
    rw [Metric.eball_coe, Metric.mem_ball] at hz
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply]
      using hs (hz.trans hwr)
  funext k
  apply sub_eq_zero.mp
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hp.eq_zero) (k + 1)

/-- Local chart identities force all coefficients queried by the Ward move.
Values at nonnegative input modes are never queried and need not coincide. -/
theorem Expands.unique {a b : Residues} (ha : Expands a) (hb : Expands b)
    (s : Bool) {m : ℤ} (hm : m < 0) :
    a.self s m = b.self s m ∧ a.next s m = b.next s m ∧ a.last s m = b.last s m := by
  obtain ⟨z, h₁, h₂, hz⟩ :=
    ((ha.zero s m hm).and ((hb.zero s m hm).and self_mem_nhdsWithin)).exists
  exact ⟨mul_right_cancel₀ (show z ≠ 0 from hz) (sub_right_inj.mp (h₁.symm.trans h₂)),
    unique_series (ha.one s m hm) (hb.one s m hm),
    unique_series (ha.infinity s m hm) (hb.infinity s m hm)⟩

theorem Expands.standardFirst {c : Residues} (hc : Expands c) : StandardFirst c := by
  intro s m hm
  obtain ⟨h₀, h₁, h₂⟩ := hc.unique expands s hm
  rw [h₀, h₁, h₂]
  exact FirstContour.standardFirst s m hm

end FirstContour

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {A : Frame H} {T : Tensor H}
  {S : ArmInput} {P : Probes Label} {L : Realization P S.F} {q : Bool}

/-- For the actual first contour, no separate zero-mode convention is needed.
The remaining two legs can use any coefficients compatible with the given tensor. -/
theorem Calibration.descendants_firstContour (ha : Calibration P q) (ch : Channels S.F S.K)
    {b c : Residues} (h : SphereTensor L A ![FirstContour.residues, b, c] T)
    (w : Modes) (hw : ∀ a ∈ w, a.2 < 0) :
    let z := T (A.word w (A.top (spin q))) (A.top (spin q)) (A.top (spin q))
    z = (descendantFactor 0 w : ℂ) * S.K ∧ 0 < z.re :=
  ha.descendants ch h FirstContour.standardFirst w hw

end StatMech.ThreeState.SpinAnchor
