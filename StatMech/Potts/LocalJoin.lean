module

public import StatMech.Potts.SquareFlood
public import StatMech.Potts.WiredJoin
import Mathlib.Tactic.Linarith

/-!
# A local gluing probability from two floods and one arm

Under the law with distant bonds closed, both random interfaces and the connecting
arm use only local bonds. Positive association pays the product of the three
individual probabilities even when the explorations overlap.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.ThreeState.SquareBox.Increasing.Band
open DualFlood Reveal

variable {m p q r s : ℕ} {u v δ : ℝ}

theorem low_latticeLaw (B : Band m v) : LatticeLaw B.low := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have hh := h.under (OrderedHistories.fixed (beyond (4*v) m) (Finset.Subset.refl ∅))
    B.free B.free
  have hf : @Holley (Edge m) (Classical.typeDecidableEq _) _ B.low B.low := by
    convert! hh using 1
  exact hf

theorem low_product_le (B : Band m v) {P Q R H : Finset (Edge m) → Prop}
    (hp : Monotone P) (hq : Monotone Q) (hr : Monotone R)
    (join : ∀ A, shutEdges (beyond (4*v) m) A → P A → Q A → R A → H A) :
    event B.low P * event B.low Q * event B.low R ≤ event B.low H := by
  have hpq : Monotone (fun A ↦ P A ∧ Q A) :=
    fun _ _ h ha ↦ ⟨hp h ha.1, hq h ha.2⟩
  have law := B.low_latticeLaw
  apply (mul_le_mul_of_nonneg_right (sub_nonneg.mp (law.cov_nonneg hp hq))
    (event_nonneg B.low R)).trans
  apply (sub_nonneg.mp (law.cov_nonneg hpq hr)).trans
  rw [low, condition_event, condition_event]
  apply div_le_div_of_nonneg_right _ B.free.le
  apply (squareFK m).expect_mono
  intro A
  split
  · next ha =>
    have h : shutEdges (beyond (4*v) m) A ∧ H A :=
      ⟨ha.1, join A ha.1 ha.2.1.1 ha.2.1.2 ha.2.2⟩
    rw [ite_eq_left h]
  split <;> norm_num

/-- Two successful square floods and a crossing between their scales suffice for
the local gluing event, with no independence requirement. -/
theorem joinedBands_of_floods (B : Band m v) (hu : 0 < u) (hp : u ≤ (p : ℝ))
    (hp' : (p : ℝ) ≤ v) (hq : 2*v ≤ (q : ℝ))
    (hr : 2*(r : ℝ)^2 ≤ v^2) (hs : 2*(s : ℝ)^2 ≤ (4*v)^2) (hd : 0 < δ)
    (hl : δ ≤ event B.low (squareFlood (p : ℝ) r m).success)
    (hh : δ ≤ event B.low (squareFlood (q : ℝ) s m).success)
    (ha : δ ≤ event B.low ((cross (p : ℝ) (4*v)).atBox m)) :
    δ^3 ≤ event B.low (joinedBands u v m) := by
  have hv := B.pos
  rw [pow_succ, sq]
  refine (mul_le_mul (mul_le_mul hl hh hd.le (hd.le.trans hl)) ha hd.le
    (mul_nonneg (hd.le.trans hl) (hd.le.trans hh))).trans ?_
  apply B.low_product_le (success_mono _ _ _) (success_mono _ _ _) ((cross _ _).mono _)
  intro A shut h₁ h₂ h₃
  obtain ⟨C, hi, ho, hw⟩ := squareFlood_cut (hu.trans_le hp) hv hr h₁
  obtain ⟨D, hi', ho', hw'⟩ :=
    squareFlood_cut ((show 0 < 2*v by positivity).trans_le hq) (by positivity) hs h₂
  have hlocal : A \ beyond (4*v) m = A :=
    Finset.sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr shut)
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (outer_cross_box (hp'.trans (show v ≤ 4*v by linarith)) A).mp h₃
  refine joinedBands_of_wired C D (fun _ h ↦ hi (lt_of_lt_of_le h hp)) ho
    (fun _ h ↦ hi' (lt_of_lt_of_le h hq)) ho' ?_ ?_ ?_
  · rwa [hlocal]
  · rwa [hlocal]
  rw [hlocal]
  exact ⟨x, hi hx, y, fun h ↦ hy (ho' h), hxy⟩

end StatMech.ThreeState.SquareBox.Increasing.Band
