module

public import StatMech.CFT.Reflection.ChargedFloor
public import StatMech.CFT.Reflection.CrossGeometry
public import StatMech.CFT.Reflection.CrossGram
public import StatMech.CFT.Reflection.CrossLimit
import Mathlib.Tactic.NormNum

/-!
# From finite charged comparisons to the simple charged floor

Section 3 of the three-state paper. For each disk word compare it with the
origin spin, both as the shrinking insertion and as the reflected spectator.
Take the box limit at fixed mesh and the mesh limit at fixed positive ratio.
Only then let the ratio tend to zero.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState
open OS

/-- A finite geometric criterion. The constants can depend on the word, and
the threshold for the volume can depend on both the radius and the mesh. -/
def SquareBox.ChargedData (a : Bool) (η : ℝ) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : DiskSites n), (∑ i, clock (s i)) = clock a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hr : 0 < r) (hr' : r < 1),
      ∀ᶠ k in atTop, ∀ᶠ R in atTop,
        BoxGeometry k R (chartWord s x) (chartWord s (dilSites x r hr hr'))
          (chartOrigin a) (chartOrigin a) (C * r ^ η)

namespace SquareBox.ArmInput
variable (I : ArmInput) (a : Bool) {η : ℝ}

/-- Derive the relative diagonal bound even when the overlap is zero. -/
theorem charged_cross (hη : 0 < η) (h : ChargedData a η) :
    ChargedCross I I.reflectedSpace a η := by
  intro n s x hs
  obtain ⟨C, hC, hbox⟩ := h s x hs
  have hlim : Tendsto (fun r : ℝ ↦ C * r ^ η) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.rpow_const_nhds_zero hη)).const_mul C
  refine ⟨64 * C, ?_⟩
  filter_upwards [hbox, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))] with r hB hr hr' hδ
  change 0 < r at hr
  change r < 1 at hr'
  have hd := mul_nonneg hC (Real.rpow_nonneg hr.le η)
  rw [mul_assoc 64 C]
  apply cross_diagonal I a s x hr hr' (add_nonneg zero_le_one (mul_nonneg (by norm_num) hd))
  have hu : (∑ i, clock ((chartOrigin a).s i)) = clock a := by
    change (∑ _ : Fin 1, clock a) = clock a
    simp
  apply gram_cross_of_box
  filter_upwards [hB hr hr'] with k hk
  filter_upwards [hk] with R hR
  exact (hR.toBoxCross a hs hs hu hu).bound hd (le_of_lt hδ)

private theorem reverse_disk {m n : ℕ} (s : Fin m → Bool) (x : DiskSites m)
    (t : Fin n → Bool) (y : DiskSites n) :
    ⟪diskVec I I.reflectedSpace (fun i ↦ !s i) x,
      diskVec I I.reflectedSpace (fun i ↦ !t i) y⟫_ℂ =
    ⟪diskVec I I.reflectedSpace s x, diskVec I I.reflectedSpace t y⟫_ℂ := by
  obtain ⟨_, h⟩ := I.finite
  let X := chartWord s x
  let Y := chartWord t y
  have he : signs (chartWord (fun i ↦ !s i) x) (chartWord (fun i ↦ !t i) y) =
      fun i ↦ !(signs X Y i) := by
    funext i
    change Fin (m+n) at i
    cases i using Fin.addCases <;>
      simp only [X, Y, signs, chartWord, upperWord, Fin.append_left, Fin.append_right]
  have hg : gram I.F (chartWord (fun i ↦ !s i) x) (chartWord (fun i ↦ !t i) y) =
      gram I.F X Y := by
    rw [gram, he]
    exact h.reverse (signs X Y) (points_injective X Y)
  simp only [diskVec, inner_smul_left, inner_smul_right, I.reflectedSpace.inner]
  rw [show gram I.F (upperWord (fun i ↦ !s i) (chart x))
    (upperWord (fun i ↦ !t i) (chart y)) = _ from hg]
  rfl

/-- The finite geometric estimates for a single choice of charge control both
sectors. Charge reversal is applied after passing to the point limits. -/
theorem charged_cross_both (hη : 0 < η) (h : ChargedData a η) (b : Bool) :
    ChargedCross I I.reflectedSpace b η := by
  rcases show b = a ∨ b = !a by cases a <;> cases b <;> decide with rfl | rfl
  · exact I.charged_cross b hη h
  intro n s x hs
  have hn : ∀ c : Bool, clock (!c) = -clock c := by intro c; cases c <;> decide
  have ht : (∑ i, clock (!(s i))) = clock a := by
    simp_rw [hn]
    rw [Finset.sum_neg_distrib, hs, hn, neg_neg]
  obtain ⟨C, hC⟩ := I.charged_cross a hη h (fun i ↦ !s i) x ht
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr h0 h1
  have hu := I.reverse_disk (fun _ ↦ !a) originSite s x
  simp only [Bool.not_not] at hu
  rw [radVec_eq I _ _ _ h0 h1, inner_smul_right, reverse_disk, originSpin, hu] at hr
  rw [radVec_eq I _ _ _ h0 h1, inner_smul_right]
  exact hr

/-- Data for a single sign give a simple first line in each charged sector.
All spectral cutoffs within the gap act by projection onto the corresponding origin spin. -/
theorem charged_floor (hη : 0 < η) (h : ChargedData a η) (sign : Bool) :
    Module.finrank ℂ ((sector I I.reflectedSpace (clock sign)).map
      (I.radial.S.P (2/15)).toLinearMap) = 1 ∧
    ∀ v ∈ sector I I.reflectedSpace (clock sign), I.radial.S.Above (2/15) v ∧
      ∀ b : ℝ, 2/15 ≤ b → b < 2/15 + η → I.radial.S.P b v =
        ⟪originSpin I I.reflectedSpace sign, v⟫_ℂ • originSpin I I.reflectedSpace sign := by
  have hc : ChargedCross I I.reflectedSpace sign η := I.charged_cross_both a hη h sign
  exact ⟨I.charged_rank sign hη hc, fun v hv ↦ ⟨I.charged_above sign hη hc v hv,
    fun _ hb hb' ↦ I.charged_projection_in_gap sign hη hc v hv hb hb'⟩⟩

/-- The same finite estimates give both equal-charge fusions in norm. -/
theorem charged_pair_limit (hη : 0 < η) (h : ChargedData a η) (sign : Bool)
    (p : domain) :
    Tendsto (fun r ↦ I.radial.S.scaled (2/15) r
      (diskVec I I.reflectedSpace (fun _ ↦ sign) (sites p))) (𝓝[>] 0)
      (𝓝 ((↑(I.K * ‖p.val.1 - p.val.2‖ ^ ((-2 : ℝ) / 15)) : ℂ) •
        originSpin I I.reflectedSpace (!sign))) :=
  I.charged_fusion sign p hη (I.charged_cross_both a hη h (!sign))

end SquareBox.ArmInput
end StatMech.ThreeState
