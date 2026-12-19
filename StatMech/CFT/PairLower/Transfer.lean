module

public import StatMech.CFT.PairLower.ArmRatio
public import StatMech.CFT.PairLower.Reflected
public import StatMech.Potts.PairLower.Defs
import Mathlib.Tactic.FinCases

/-!
# Taking the mesh limit in the lower estimate

The outer scale is M = k + 1. For a pair at ±r/2 seen against ±2 the distance
to the nearest spectator is between 1 and 2, so fixed-factor comparisons can
be included in the constants. The three filters in the finite hypotheses keep
box exhaustion, mesh refinement and collision in that order.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState

namespace NeutralPair

theorem reflected_separated {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Function.Injective (reflected r) := by
  intro i j h
  have e := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [reflected] at e
  all_goals linarith

theorem cross_separated {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Function.Injective (cross r) := by
  have h : cross r = reflected r ∘ (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact (reflected_separated hr hu).comp (Equiv.swap 2 3).injective

def diagonal (M : SpinMesh) (r : ℝ) :=
  M.centeredFK true ![true,false] ↑(r / 2) (-↑(r / 2)) ![-2,2]

def exchanged (M : SpinMesh) (r : ℝ) :=
  M.centeredFK false ![true,false] ↑(r / 2) (-↑(r / 2)) ![-2,2]

private theorem gap_norm {r : ℝ} (hr : 0 < r) : ‖(↑(r / 2) : ℂ) - -↑(r / 2)‖ = r := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show r/2 - -(r/2) = r by ring, abs_of_pos hr]

variable {M : ℕ → SpinMesh} {F : Correlations}

theorem diagonal_limit (hs : SpinLimit M F) (hp : PairScaling M)
    {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Tendsto (fun k ↦ r ^ ((4 : ℝ) / 15) * diagonal (M k) r)
      atTop (𝓝 (centered F (reflected r)).re) := by
  have ht := lattice_limit hs hp (reflected_separated hr hu)
  have hf : factor (reflected r) = r ^ ((4 : ℝ) / 15) := congrArg (· ^ ((4 : ℝ) / 15)) (gap_norm hr)
  rw [hf] at ht
  exact ht

/-- The other inner charge assignment has the same positions, with the
last two slots of the alternating continuum word interchanged. -/
theorem exchanged_limit (hs : SpinLimit M F) (hp : PairScaling M)
    {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Tendsto (fun k ↦ r ^ ((4 : ℝ) / 15) * exchanged (M k) r)
      atTop (𝓝 (centered F (cross r)).re) := by
  let e : Equiv.Perm (Fin 4) :=
    ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 2 3)
  have hw : withPair false true ![true,false] = fourWord 1 ∘ e := by
    funext i; fin_cases i <;> rfl
  have he : withPair (↑(r/2) : ℂ) (-↑(r/2)) ![-2,2] = cross r ∘ e := by
    funext i; fin_cases i <;> rfl
  have hx := cross_separated hr hu
  have ht := hs.centered_tendsto hp false ![true,false] ↑(r/2 : ℝ) (-↑(r/2 : ℝ)) ![-2,2]
    (he.symm ▸ hx.comp e.injective)
  have hperm := hs.laws.permute (fourWord 1) hx e
  simp only [Bool.not_false, hw, he, hperm, gap_norm hr] at ht
  have hc : ‖cross r 2 - cross r 3‖ = r := by rw [norm_sub_rev]; exact gap_norm hr
  rw [centered, normalized, Complex.sub_re, Complex.re_ofReal_mul, hc]
  exact ht

end NeutralPair

namespace SquareBox

/-- Only a fixed-ratio lower liminf is needed. The functions Δ r k represent
the boost at separation ratio r and lattice scale k + 1. -/
structure PairScale where
  Δ : ℝ → ℕ → ℝ
  attachment : ℝ
  gain : ℝ
  attachment_pos : 0 < attachment
  gain_pos : 0 < gain
  thermal : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∀ᶠ k in atTop, 0 ≤ Δ r k) ∧ c * r ^ ((4 : ℝ) / 5) ≤ liminf (Δ r) atTop

namespace ArmInput

variable (A : ArmInput) (B : PairScale)

def outer (k : ℕ) : ℝ := B.attachment * A.π (k + 1 : ℝ) ^ 2

def boost (r : ℝ) (k : ℕ) : ℝ := B.gain * A.π (innerIndex r k + 1 : ℝ) ^ 2 * B.Δ r k

/-- Successful histories and conditional coupling data for both orientations.
There is no four-arm estimate in this hypothesis. -/
def SumData : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ᶠ R in atTop,
    (mesh A.paperScale A.paperScale_pos k R).PairBoost ![true,false]
      ↑(r/2 : ℝ) (-↑(r/2 : ℝ)) ![-2,2] (A.outer B k) (A.boost B r k)

/-- In one orientation the extra joined-wiring witness costs at most a
positive power of the ratio times the boost, as in the relative arm estimate. -/
def ReflectedData : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ᶠ R in atTop,
    (mesh A.paperScale A.paperScale_pos k R).PairLower ![true,false]
      ↑(r/2 : ℝ) (-↑(r/2 : ℝ)) ![-2,2] (A.outer B k) (A.boost B r k)
      (C * r ^ δ * A.boost B r k)

theorem ReflectedData.sum {A : ArmInput} {B : PairScale} (h : A.ReflectedData B) : A.SumData B := by
  obtain ⟨_, _, _, _, he⟩ := h
  exact he.mono fun _ hr => hr.mono fun _ hk => hk.mono fun _ hR => hR.toPairBoost

/-- Cancellation of the two pair scales against the field normalization. -/
theorem arm_product {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => r ^ ((4 : ℝ) / 15) * A.paperScale k ^ 4 *
      A.π (k + 1 : ℝ) ^ 2 * A.π (innerIndex r k + 1 : ℝ) ^ 2) atTop (𝓝 (1 / A.C₂ ^ 2)) := by
  have h := ((A.arm_ratio_sq hr).const_mul (r ^ ((4 : ℝ) / 15))).div_const (A.C₂ ^ 2)
  rw [← Real.rpow_add hr, show (4 : ℝ) / 15 + -4 / 15 = 0 by norm_num, Real.rpow_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have hl := A.π_pos (k + 1 : ℝ) (by positivity)
  have hc := A.C₂_pos
  have hs := Real.sqrt_pos.mpr hc
  unfold paperScale
  field_simp
  ring_nf
  rw [show Real.sqrt A.C₂ ^ 4 = A.C₂ ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hc.le]]

/-- The finite-volume cutoff can depend on both the mesh and the pair separation. -/
private theorem mesh_diagonal {p : ℕ → ℕ → Prop}
    (h : ∀ᶠ k in atTop, ∀ᶠ R in atTop, p k R) :
    ∃ R : ℕ → ℕ, SpinLimit (fun k => mesh A.paperScale A.paperScale_pos k (R k)) A.F ∧
      ∀ᶠ k in atTop, p k (R k) := by
  classical
  obtain ⟨S, _, hs⟩ := (exhaustion A.paperScale A.paperScale_pos).threshold A.paper_limit
  have hx : ∀ᶠ k in atTop, ∃ R, S k ≤ R ∧ p k R :=
    h.mono fun k hk => ((eventually_ge_atTop (S k)).and hk).exists
  let R (k : ℕ) := if he : ∃ R, S k ≤ R ∧ p k R then he.choose else S k
  have hy : ∀ᶠ k in atTop, S k ≤ R k ∧ p k (R k) := by
    filter_upwards [hx] with k hk
    simp only [R, dite_eq_left hk]
    exact hk.choose_spec
  exact ⟨R, hs R (hy.mono fun _ h => h.1), hy.mono fun _ h => h.2⟩

/-- Apply the fixed-ratio boost estimate *after* passing to arbitrarily
large free boxes. No simultaneous control as r and the mesh go to zero
is required. -/
theorem lower_transfer (obs : SpinMesh → ℝ → ℝ) (f : ℝ → ℝ)
    (hlim : ∀ M, SpinLimit M A.F → ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun k => r ^ ((4 : ℝ) / 15) * obs (M k) r) atTop (𝓝 (f r)))
    (hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ᶠ R in atTop,
      A.paperScale k ^ 4 * (A.outer B k * A.boost B r k) / 4 ≤
        obs (mesh A.paperScale A.paperScale_pos k R) r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ ((4 : ℝ) / 5) ≤ f r := by
  obtain ⟨c, hc, hm⟩ := B.thermal
  have ha := B.attachment_pos
  have hg := B.gain_pos
  have hc₂ := A.C₂_pos
  refine ⟨(1 / A.C₂ ^ 2) * B.attachment * B.gain * c / 8, by positivity, ?_⟩
  filter_upwards [hfin, hm, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with r hR ht (hr : 0 < r) (hu : r < 1)
  obtain ⟨R, hs, hR⟩ := A.mesh_diagonal hR
  have hx := Real.rpow_pos_of_pos hr ((4 : ℝ) / 5)
  have hd : ∀ᶠ k in atTop, c * r ^ ((4 : ℝ)/5) / 2 < B.Δ r k :=
    eventually_lt_of_lt_liminf ((half_lt_self (mul_pos hc hx)).trans_le ht.2)
      (isBoundedUnder_of_eventually_ge ht.1)
  have hw := (A.arm_product hr).mul_const
    (B.attachment * B.gain * (c * r ^ ((4 : ℝ) / 5) / 2) / 4)
  refine le_trans (le_of_eq (by ring : _ = (1 / A.C₂ ^ 2) *
    (B.attachment * B.gain * (c * r ^ ((4 : ℝ) / 5) / 2) / 4)))
    (le_of_tendsto_of_tendsto hw (hlim _ hs r hr hu) ?_)
  filter_upwards [hd, hR] with k hk hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr.le ((4 : ℝ) / 15)))
  unfold outer boost
  have hp := Real.rpow_pos_of_pos hr ((4 : ℝ) / 15)
  have hmul := mul_le_mul_of_nonneg_left hk.le
    (show 0 ≤ r ^ ((4 : ℝ) / 15) * A.paperScale k ^ 4 * A.π (k + 1 : ℝ) ^ 2 *
      A.π (innerIndex r k + 1 : ℝ) ^ 2 * B.attachment * B.gain / 4 by positivity)
  linarith only [hmul]

end ArmInput
end SquareBox
end StatMech.ThreeState
