module

public import StatMech.Potts.Cubic.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discontinuous transitions with a stretched exponential bound on free connections
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

/-- `Discontinuous` with a weaker bound on free connections: at the threshold the probability of
reaching graph distance `r` in a free cube is at most `C * exp (-c * r ^ s)`, uniformly in the
cube. The onset, the jump of the order parameter, the convergence of the pressures and the unequal
one-sided derivatives are those of `Discontinuous`. The bound says nothing for `s = 0`. -/
structure StretchedDiscontinuous (d q : ℕ) [NeZero q] (s : ℝ) : Prop where
  onset : 0 < threshold d q
  jump : 1 / 1000 ≤ order d q (threshold d q)
  decay : ∃ C c : ℝ, 0 < c ∧ ∀ l r : ℕ,
    freeArm d q (threshold d q) l r ≤ C * Real.exp (-c * (r : ℝ) ^ s)
  volume : ∀ β, 0 ≤ β → Tendsto (fun l ↦ boxPressure d q β l) atTop (𝓝 (pressure d q β))
  latent : ∃ a b : ℝ, a < b ∧
    HasDerivWithinAt (pressure d q) a (Set.Iic (threshold d q)) (threshold d q) ∧
    HasDerivWithinAt (pressure d q) b (Set.Ici (threshold d q)) (threshold d q)

variable {d q : ℕ} [NeZero q]

/-- With exponent one the definition is `Discontinuous`. -/
theorem stretchedDiscontinuous_one : StretchedDiscontinuous d q 1 ↔ Discontinuous d q := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by simpa only [Real.rpow_one] using h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by simpa only [Real.rpow_one] using h3, h4, h5⟩

/-- A larger exponent gives a stronger statement. -/
theorem StretchedDiscontinuous.mono {s t : ℝ} (h : StretchedDiscontinuous d q t) (hs : 0 < s)
    (hst : s ≤ t) : StretchedDiscontinuous d q s := by
  obtain ⟨C, c, hc, hC⟩ := h.decay
  refine ⟨h.onset, h.jump, ⟨max C 0, c, hc, fun l r ↦ (hC l r).trans ?_⟩, h.volume, h.latent⟩
  refine mul_le_mul (le_max_left C 0) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (le_max_right C 0)
  have hr : (r : ℝ) ^ s ≤ (r : ℝ) ^ t := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [Nat.cast_zero, Real.zero_rpow hs.ne', Real.zero_rpow (hs.trans_le hst).ne']
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) hst
  nlinarith

end StatMech.Cubic
