module

public import Mathlib.Data.Nat.Basic
@[expose] public section
namespace Peapods.NegativeRiesz

/-- Cyclic distance `min(j - k, N - (j - k))` of the edge `k < j`. -/
def arcLen (N k j : ℕ) : ℕ := min (j - k) (N - (j - k))

theorem one_le_arcLen {N k j : ℕ} (hkj : k < j) (hj : j < N) : 1 ≤ arcLen N k j := by
  unfold arcLen; omega

end Peapods.NegativeRiesz
