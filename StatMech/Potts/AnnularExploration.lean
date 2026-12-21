module

public import StatMech.Potts.ArmDilation
public import StatMech.Potts.ExteriorResponse

/-!
# Dilation comparisons from finite explorations

A single inner disc is tested against two outer circles. Use the nearer arm
condition for the reference response. It may vary with box size. A successful
cut and a relative failure bound suffice, without prescribing any arm ratio.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion Network Reveal

/-- Events used in the passage from finite explorations to the free law. -/
structure Increasing where
  carrier : Set BondSpace
  opened : IsOpen carrier
  upper : IsUpperSet carrier

namespace Increasing

def atBox (H : Increasing) (m : ℕ) (A : Finset (Edge m)) : Prop :=
  globalBonds m A ∈ H.carrier

theorem mono (H : Increasing) (m : ℕ) : Monotone (H.atBox m) :=
  fun _ _ h ↦ H.upper (globalBonds_mono m h)

def prob (H : Increasing) : ℝ := (freeLaw : Measure BondSpace).real H.carrier

theorem volume (H : Increasing) :
    Tendsto (fun m ↦ event (squareFK m) (H.atBox m)) atTop (𝓝 H.prob) := by
  refine (freeLaw_event _ H.opened H.upper).congr' (Eventually.of_forall fun m ↦ ?_)
  rw [boxLaw_event _ _ H.opened.measurableSet]
  exact squareFK_event 0 (H.atBox m)

def both (H X : Increasing) : Increasing where
  carrier := H.carrier ∩ X.carrier
  opened := H.opened.inter X.opened
  upper := fun _ _ h hA ↦ ⟨H.upper h hA.1, X.upper h hA.2⟩

def point (R : ℝ) : Increasing := ⟨planeArm R, isOpen_planeArm R, isUpperSet_planeArm R⟩

/-- The inner radius is in lattice units. It does not change with the outer circle. -/
def cross (u R : ℝ) : Increasing where
  carrier := {ω | ∃ x y : ℤ × ℤ, ‖squarePoint 0 x‖ < u ∧ R ≤ ‖squarePoint 0 y‖ ∧
    (openGraph squareLattice ω).Reachable x y}
  opened := by
    apply isOpen_iff_eventually.mpr
    rintro ω ⟨x, y, hx, hy, h⟩
    filter_upwards [(isOpen_reachable squareLattice x y).eventually_mem h] with η hη
    exact ⟨x, y, hx, hy, hη⟩
  upper := by
    rintro ω η hle ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, isUpperSet_reachable squareLattice x y hle h⟩

theorem point_subset {u R : ℝ} (hu : 0 < u) : (point R).carrier ⊆ (cross u R).carrier := by
  rintro ω ⟨y, hy, h⟩
  exact ⟨(0,0), y, by simpa [squarePoint] using hu, hy, h⟩

theorem cross_pos {u R : ℝ} (hu : 0 < u) (hR : 0 < R) : 0 < (cross u R).prob := by
  have h := euclideanArm_pos R hR
  rw [euclideanArm_eq] at h
  exact h.trans_le (measureReal_mono (point_subset hu))

def response (H X : Increasing) (m : ℕ) : ℝ :=
  event (squareFK m) ((H.both X).atBox m) / event (squareFK m) (H.atBox m)

theorem response_eq (H X : Increasing) {m : ℕ}
    (hm : 0 < event (squareFK m) (H.atBox m)) :
    H.response X m = event (condition (squareFK m) _ hm) (X.atBox m) :=
  (condition_event _ _ _ _).symm

/-- A surrounding circuit can join the arm to the intermediate circle to the
arm from the inner disc. Only its implication and probability are used. -/
def Bridge (u v R ε : ℝ) (m : ℕ) : Prop :=
  ∃ C : Finset (Edge m) → Prop, Monotone C ∧ 1 - ε ≤ event (squareFK m) C ∧
    ∀ A, (point v).atBox m A → (cross u R).atBox m A → C A → (point R).atBox m A

theorem bridge_bound {u v R ε θ : ℝ} {m : ℕ} (hu : 0 < u) (hv : v ≤ R)
    (he : 0 ≤ ε) (hs : ε ≤ 1/2) (hθ : 0 ≤ θ) (h : Bridge u v R ε m)
    (hp : 0 < event (squareFK m) ((cross u R).atBox m))
    (hc : |(cross u R).response (point v) m - θ| ≤ ε * θ) :
    |event (squareFK m) ((point R).atBox m) - θ * event (squareFK m) ((cross u R).atBox m)| ≤
      5 * ε * (θ * event (squareFK m) ((cross u R).atBox m)) := by
  let H := (cross u R).atBox m
  let P := (point R).atBox m
  let X := (point v).atBox m
  have hcut : (unscaled 0 m).CircuitSandwich H P X H P ε := by
    refine ⟨(point v).mono _, (cross u R).mono _, fun _ ↦ id, fun _ ↦ id, ?_, ?_, ?_⟩
    · intro A ha
      refine ⟨?_, point_subset hu ha⟩
      obtain ⟨y, hy, hl⟩ := ha
      exact ⟨y, hv.trans hy, hl⟩
    · refine ⟨fun _ ↦ True, fun _ _ _ _ ↦ trivial, ?_, fun _ h _ ↦ h, fun _ h _ ↦ h⟩
      simpa [SpinMesh.event, Weight.expect_const] using sub_le_self (1 : ℝ) he
    obtain ⟨C, hm, hb, hj⟩ := h
    exact ⟨C, hm, hb.trans_eq (squareFK_event 0 C).symm, fun A ha ↦ hj A ha.1 ha.2⟩
  have hstep : (unscaled 0 m).CircuitStep H P θ ε := by
    refine ⟨X, H, P, hcut, ?_⟩
    have hh := mul_le_mul_of_nonneg_right hc hp.le
    rw [← abs_of_pos hp, ← abs_mul, sub_mul, response, div_mul_cancel₀ _ hp.ne',
      mul_assoc, abs_of_pos hp] at hh
    have hx : (unscaled 0 m).event 0 (fun A ↦ X A ∧ H A) =
        event (squareFK m) (((cross u R).both (point v)).atBox m) := by
      refine (squareFK_event 0 (fun A ↦ X A ∧ H A)).trans ?_
      exact congrArg (event (squareFK m)) (funext fun _ ↦ propext and_comm)
    rw [hx, squareFK_event 0 H]
    exact hh
  have hh := hstep.bound ((cross u R).mono _) ((point R).mono _) hθ he hs
  rw [squareFK_event 0 H, squareFK_event 0 P] at hh
  exact hh

/-- A test on leaves of a finite exploration. The two histories have different
outer targets. Both test for a connection from zero to radius v. -/
def Cuts (u v R S ε : ℝ) (m : ℕ) : Prop :=
  ∃ (T : Reveal.Tree (Edge m)) (g : (Finset (Edge m) → Prop) → ℝ) (a b : ℝ),
    T.LeafControl (squareFK m) (squareFK m) g a b ((point v).atBox m)
      (fun _ ↦ True) ((cross u S).atBox m) ∧
    T.LeafControl (squareFK m) (squareFK m) g a b ((point v).atBox m)
      (fun _ ↦ True) ((cross u R).atBox m) ∧
    T.failureProbability (squareFK m) * (b - a) ≤ ε * (cross u R).response (point v) m

private theorem cuts_bound {u v R S ε : ℝ} {m : ℕ} (hc : Cuts u v R S ε m)
    (hR : 0 < event (squareFK m) ((cross u R).atBox m))
    (hS : 0 < event (squareFK m) ((cross u S).atBox m)) :
    |(cross u S).response (point v) m - (cross u R).response (point v) m| ≤
      ε * (cross u R).response (point v) m := by
  obtain ⟨T, g, a, b, l, l', hb⟩ := hc
  have hf : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  refine le_trans ?_ hb
  rw [response_eq _ _ hS, response_eq _ _ hR]
  have hc : @Holley (Edge m) (fun _ _ ↦ Classical.propDecidable _) _ (squareFK m) (squareFK m) := by
    convert! hf using 1
  exact Reveal.Tree.arm_response_bound hc hc ((cross u S).mono _) ((cross u R).mono _) hS hR l l'

/-- The volume limit of the inner response supplies one shared calibration.
The conditional probabilities are defined at all sufficiently large box sizes. -/
theorem comparison {u v R S ε : ℝ} (hu : 0 < u) (hR : 0 < R) (hS : R ≤ S)
    (hv : v ≤ R) (he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (h : ∀ᶠ m in atTop, Bridge u v R ε m ∧ Bridge u v S ε m ∧ Cuts u v R S ε m) :
    ∃ θ : ℝ,
      |euclideanArm S - θ * (cross u S).prob| ≤ 5 * ε * (θ * (cross u S).prob) ∧
      |euclideanArm R - θ * (cross u R).prob| ≤ 5 * ε * (θ * (cross u R).prob) := by
  have hr := cross_pos hu hR
  have ht := cross_pos hu (hR.trans_le hS)
  let θ := ((cross u R).both (point v)).prob / (cross u R).prob
  have hθ : Tendsto ((cross u R).response (point v)) atTop (𝓝 θ) :=
    ((cross u R).both (point v)).volume.div (cross u R).volume hr.ne'
  have hn (m : ℕ) : 0 ≤ (cross u R).response (point v) m :=
    div_nonneg (event_nonneg _ _) (event_nonneg _ _)
  have hp (x : ℝ) : Tendsto (fun m ↦ event (squareFK m) ((point x).atBox m)) atTop
      (𝓝 (euclideanArm x)) := by rw [euclideanArm_eq]; exact (point x).volume
  have h₁ := hθ.mul (cross u S).volume
  have h₂ := hθ.mul (cross u R).volume
  have hmr := (cross u R).volume.eventually (lt_mem_nhds hr)
  have hms := (cross u S).volume.eventually (lt_mem_nhds ht)
  refine ⟨θ, le_of_tendsto_of_tendsto ((hp S).sub h₁).abs (h₁.const_mul (5*ε)) ?_,
    le_of_tendsto_of_tendsto ((hp R).sub h₂).abs (h₂.const_mul (5*ε)) ?_⟩
  · filter_upwards [h, hmr, hms] with m hm mr ms
    exact bridge_bound hu (hv.trans hS) he hs (hn m) hm.2.1 ms (cuts_bound hm.2.2 mr ms)
  filter_upwards [h, hmr] with m hm mr
  exact bridge_bound hu hv he hs (hn m) hm.1 mr (by
    rw [sub_self, abs_zero]; exact mul_nonneg he (hn m))

end Increasing

open Increasing

/-- Sufficient geometric input for the two-length comparison. Boxes may start
at a scale depending on all the inner parameters. -/
def AnnularCuts : Prop :=
  ∀ t : ℝ, 1 < t → ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ ε r ∧ ∀ᶠ R in atTop, ∃ v : ℝ, R * r < v ∧ v ≤ R ∧
      ∀ᶠ m in atTop, Bridge (R * r) v R (ε r) m ∧ Bridge (R * r) v (t * R) (ε r) m ∧
        Cuts (R * r) v R (t * R) (ε r) m

theorem AnnularCuts.common (cuts : AnnularCuts) : CommonResponse := by
  intro t ht
  obtain ⟨ε, hε, hc⟩ := cuts t ht
  refine ⟨fun r ↦ 5 * ε r, by simpa using hε.const_mul 5, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin, hε.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with r h hr he
  filter_upwards [h.2, eventually_gt_atTop 0] with R hR hpos
  obtain ⟨v, _, hv, hm⟩ := hR
  have hle : R ≤ t * R := le_mul_of_one_le_left hpos.le ht.le
  have ha : annulus (t * R) (r / t) = (cross (R * r) (t * R)).prob := by
    change (cross (t * R * (r / t)) (t * R)).prob = _
    rw [show t * R * (r / t) = R * r by have := zero_lt_one.trans ht; field_simp]
  rw [ha]
  exact comparison (mul_pos hpos hr) hpos hle hv h.1 he.le hm

theorem AnnularCuts.input {p : ℝ → ℝ} {α : ℝ} (cuts : AnnularCuts)
    (pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < p r)
    (fixed : ∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun R ↦ annulus R r) atTop (𝓝 (p r)))
    (decay : Tendsto (fun R ↦ -Real.log (euclideanArm R) / Real.log R) atTop (𝓝 α)) :
    AnnularInput p α :=
  ⟨pos, fixed, decay, cuts.common⟩

end StatMech.ThreeState.SquareBox
