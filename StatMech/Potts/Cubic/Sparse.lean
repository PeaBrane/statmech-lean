module

public import StatMech.Potts.Cubic.Sparse.Four

/-!
# Many colors in every dimension from three on

The Potts transition is discontinuous for every `d ≥ 3` and every `q ≥ 10 ^ 20`. In dimension
three the free connections decay at least like a stretched exponential with exponent `1 / 4`. In
every dimension from four on they decay exponentially, so the full statement of `discontinuous`
holds there.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

variable {d q : ℕ} [NeZero q]

/-- From dimension four on the conclusion of `discontinuous`, with its exponential bound, holds
for every `q ≥ 10 ^ 20`. -/
theorem discontinuous_of_four_le (hd : 4 ≤ d) (hq : 10 ^ 20 ≤ q) : Discontinuous d q := by
  rcases Nat.lt_or_ge d 100 with h | h
  · exact Sparse.Four.discontinuous hq hd (Nat.le_of_lt_succ h)
  · exact discontinuous h (le_trans (by norm_num) hq)

/-- **Discontinuity for many colors.** In every dimension `d ≥ 3` and for every `q ≥ 10 ^ 20` the
Potts transition is discontinuous: the order parameter is at least `1 / 1000` at the threshold,
free connections decay at least like a stretched exponential with exponent `1 / 4`, the free
pressures converge, and the limiting pressure has unequal one-sided derivatives at the
threshold. -/
theorem stretchedDiscontinuous (hd : 3 ≤ d) (hq : 10 ^ 20 ≤ q) :
    StretchedDiscontinuous d q (1 / 4) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | h
  · exact Sparse.stretched_three hq
  · exact (stretchedDiscontinuous_one.mpr (discontinuous_of_four_le h hq)).mono (by norm_num)
      (by norm_num)

end StatMech.Cubic
