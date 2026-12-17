module

public import StatMech.CFT.Neutral
public import StatMech.CFT.Orbit
public import StatMech.Analysis.DistinctOrders
import Mathlib.Tactic.FinCases

/-!
# Six local germs from four explicit spin functions

The symmetric and antisymmetric combinations of the neutral functions
separate the two pairs of coincident full-loop eigenvalues. Everything
here takes place near the first collision. The second braid generator
and the global connection problem are separate.
-/
@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace StatMech.ThreeState.FourSpin
open Channel

/-- How far the first nonzero term lies above the initial power. -/
def offset (i : Fin 6) : ℕ := ![0, 3, 0, 1, 0, 0] i

def part (i : Fin 6) (z : ℂ) : ℂ :=
  ![neutral vacuum 0 1 z, 2106 * neutral vacuum 0 (-1) z,
    neutral energy (2/5) 1 z, 21 * neutral energy (2/5) (-1) z,
    residual spin z, residual parafermion z] i

def power (i : Fin 6) := scaledWeight i - 2

/-- The external power is taken before the cancellations in the neutral sector. -/
def six (i : Fin 6) (ξ : ℂ) :=
  ξ ^ (power i - 15 * (offset i : ℤ)) * part i (ξ ^ 15)

private theorem unit_of_jet {f : ℂ → ℂ} {p q r : ℂ} (h : Jet f 1 p q r) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ (0 : ℕ) * R z := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨fun z ↦ 1 + p*z + q*z^2 + r*z^3 + z^4*T z, by fun_prop, by simp, by simpa using he⟩

theorem part_factor (i : Fin 6) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), part i z = z ^ offset i * R z := by
  fin_cases i
  · exact unit_of_jet vacuum_even
  · obtain ⟨T, hT, he⟩ := vacuum_odd
    refine ⟨fun z ↦ 1 + 2106*z*T z, by fun_prop, by simp, ?_⟩
    filter_upwards [he] with z hz
    change 2106 * neutral vacuum 0 (-1) z = z ^ 3 * _
    rw [hz]
    ring
  · exact unit_of_jet energy_even
  · obtain ⟨T, hT, he⟩ := energy_odd
    refine ⟨fun z ↦ 1 + 7/10*z + 21*(6172/240975)*z^2 + 21*z^3*T z,
      by fun_prop, by simp, ?_⟩
    filter_upwards [he] with z hz
    change 21 * neutral energy (2/5) (-1) z = z ^ 1 * _
    rw [hz]
    ring
  · exact unit_of_jet (residual_jet spin)
  · exact unit_of_jet (residual_jet parafermion)

private theorem fifteenth :
    Tendsto (fun z : ℂ ↦ z ^ 15) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
  simpa using ((continuous_pow 15).tendsto (0 : ℂ)).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))

/-- Each normalized germ has the expected integer order on the cover. -/
theorem six_factor (i : Fin 6) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = 1 ∧
      ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), six i ξ = ξ ^ power i * R (ξ ^ 15) := by
  obtain ⟨R, hR, h0, h⟩ := part_factor i
  refine ⟨R, hR, h0, ?_⟩
  filter_upwards [fifteenth.eventually h, self_mem_nhdsWithin] with ξ he hn
  have hx : ξ ≠ 0 := hn
  rw [six, he, ← mul_assoc, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat,
    ← zpow_add₀ hx, sub_add_cancel]

theorem six_leading (i : Fin 6) :
    Tendsto (fun ξ : ℂ ↦ six i ξ / ξ ^ power i) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨R, hR, h0, h⟩ := six_factor i
  rw [← h0]
  refine (hR.continuousAt.tendsto.comp fifteenth).congr' ?_
  filter_upwards [h, self_mem_nhdsWithin] with ξ he hn
  rw [he, mul_div_cancel_left₀ _ (zpow_ne_zero _ (show ξ ≠ 0 from hn))]
  rfl

/-- Distinct first powers separate all six germs, including the two doublets. -/
theorem six_independent (v : Fin 6 → ℂ)
    (h : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∑ i, v i * six i ξ = 0) : ∀ i, v i = 0 := by
  have hi : ∀ i j, power i = power j → i = j := by decide
  exact independent_orders six power (fun _ ↦ 1) (fun _ _ ↦ hi _ _)
    (fun _ ↦ one_ne_zero) six_leading v h

theorem six_deck (i : Fin 6) (ξ : ℂ) :
    six i (deck * ξ) = phase i ^ 2 * six i ξ := by
  have he : deck ^ power i = phase i ^ 2 := by
    rw [deck, phase, spinRotation_pow]
    unfold spinRotation
    rw [← Complex.exp_int_mul, Int.cast_mul, Int.cast_natCast, power]
    congr 1
    push_cast
    ring
  have h : deck ^ (15 : ℤ) = 1 := by simpa using deck_pow
  have hn : deck ≠ 0 := Complex.exp_ne_zero _
  rw [six, six, mul_pow, deck_pow, one_mul, mul_zpow, zpow_sub₀ hn, zpow_mul,
    h, one_zpow, div_one, he, mul_assoc]

/-- The full-loop action on the six explicit functions is the square
of the unitary exchange in the path basis. -/
theorem six_turn (ξ : ℂ) :
    (fun i ↦ six i (deck * ξ)) = first (first (fun i ↦ six i ξ)) := by
  ext i
  rw [six_deck, first_apply, first_apply, sq, mul_assoc]

/-- First four unshifted branches in the order of the Gauss chart labels. -/
def primaryPart (q : Channel) := part (index q)
def weight : Channel → ℂ
  | spin => 1/15
  | parafermion => 2/3
  | vacuum => 0
  | energy => 2/5

/-- The first two nonconstant Taylor coefficients of each projected primary
agree with the descendant norms, for any unitary representation in which
the corresponding primary exists. No inverse of a singular Gram matrix is used. -/
theorem match_levels {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {S : Virasoro K (4 / 5)} {u : K} (q : Channel)
    (hu : S.IsUnitary) (hv : S.HighestWeight (weight q) u) (hn : ⟪u, u⟫_ℂ = 1) :
    ∃ v w : K, S.SpinJet (weight q) u v w ∧
      ∃ t, Jet (primaryPart q) 1 ⟪v, v⟫_ℂ ⟪w, w⟫_ℂ t := by
  obtain ⟨v, w, hj⟩ := Virasoro.SpinJet.exists_of_primary hv hn (by cases q <;> simp [weight])
  refine ⟨v, w, hj, ?_⟩
  cases q with
  | spin =>
    obtain ⟨h₁, h₂⟩ := hj.spin hu
    rw [h₁, h₂]
    refine ⟨r3 spin, ?_⟩
    change Jet (residual spin) _ _ _ _
    convert residual_jet spin using 1 <;> norm_num [r1, r2, g1, g2, a, b, c, exponent]
  | parafermion =>
    obtain ⟨h₁, h₂⟩ := hj.parafermion hu
    rw [h₁, h₂]
    refine ⟨r3 parafermion, ?_⟩
    change Jet (residual parafermion) _ _ _ _
    convert residual_jet parafermion using 1 <;> norm_num [r1, r2, g1, g2, a, b, c, exponent]
  | vacuum =>
    obtain ⟨h₁, h₂⟩ := hj.vacuum hu
    rw [h₁, h₂]
    exact ⟨_, vacuum_even⟩
  | energy =>
    obtain ⟨h₁, h₂⟩ := hj.thermal hu
    rw [h₁, h₂]
    exact ⟨_, energy_even⟩

end StatMech.ThreeState.FourSpin
