module

public import StatMech.Potts.Cubic.Torus
public import Mathlib.Data.ZMod.Basic

/-!
# Algebra of the walk operator on the periodic cube

Linearity of one step, the telescoping sum that splits a test function, and the parity rule:
on a periodic cube of even side, a walk is back at its start only after an even number of steps.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Critical

variable {d N : ℕ}

theorem avg_add (f g : Torus d N → ℝ) : avg (f + g) = avg f + avg g := by
  funext x
  simp only [avg, Pi.add_apply, ← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

theorem avg_smul (t : ℝ) (f : Torus d N → ℝ) : avg (t • f) = t • avg f := by
  funext x
  simp only [avg, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sum]
  ring

theorem avg_iterate_smul (t : ℝ) (f : Torus d N → ℝ) (j : ℕ) :
    avg^[j] (t • f) = t • avg^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, avg_smul]

/-- Sum of the first `K` averages. -/
def sweep (K : ℕ) (f : Torus d N → ℝ) : Torus d N → ℝ := ∑ j ∈ range K, avg^[j] f

theorem sweep_sub (K : ℕ) (f : Torus d N → ℝ) :
    sweep K f - avg (sweep K f) = f - avg^[K] f := by
  induction K with
  | zero =>
    funext x
    simp [sweep, avg]
  | succ K ih =>
    have h : sweep (K + 1) f = sweep K f + avg^[K] f := sum_range_succ _ _
    rw [h, avg_add, Function.iterate_succ_apply', add_sub_add_comm, ih]
    abel

theorem sweep_apply (K : ℕ) (f : Torus d N → ℝ) (x : Torus d N) :
    sweep K f x = ∑ j ∈ range K, avg^[j] f x :=
  Finset.sum_apply x (range K) fun j ↦ avg^[j] f

/-- The checkerboard class of a site when the side is even. -/
def parity (h : 2 ∣ N) (x : Torus d N) : ZMod 2 := ∑ i, ZMod.castHom h (ZMod 2) (x i)

theorem parity_shift (h : 2 ∣ N) (x : Torus d N) (i : Fin d) :
    parity h (x + shift N i) = parity h x + 1 := by
  simp only [parity, Pi.add_apply, map_add, sum_add_distrib, shift]
  congr 1
  rw [sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero])
    (fun hi ↦ (hi (mem_univ i)).elim), Pi.single_eq_same, map_one]

theorem parity_shift_sub (h : 2 ∣ N) (x : Torus d N) (i : Fin d) :
    parity h (x - shift N i) = parity h x + 1 := by
  have h1 := parity_shift h (x - shift N i) i
  rw [sub_add_cancel] at h1
  rw [h1, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem avg_iterate_parity (h : 2 ∣ N) (x : Torus d N) (j : ℕ) :
    ∀ y, parity h y ≠ parity h x + j → avg^[j] (Pi.single x 1) y = 0 := by
  induction j with
  | zero =>
    intro y hy
    exact Pi.single_eq_of_ne (fun e ↦ hy (by rw [e]; simp)) _
  | succ j ih =>
    intro y hy
    have h1 : parity h y + 1 ≠ parity h x + j := fun e ↦ hy <| by
      rw [Nat.cast_succ, ← add_assoc, ← e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [Function.iterate_succ_apply', avg]
    have h2 (i : Fin d) := ih (y + shift N i) (by rw [parity_shift]; exact h1)
    have h3 (i : Fin d) := ih (y - shift N i) (by rw [parity_shift_sub]; exact h1)
    simp [h2, h3]

theorem avg_iterate_odd (h : 2 ∣ N) (x : Torus d N) {j : ℕ} (hj : Odd j) :
    avg^[j] (Pi.single x 1) x = 0 := by
  refine avg_iterate_parity h x j x ?_
  rw [ZMod.natCast_eq_one_iff_odd.mpr hj]
  simp

variable [NeZero N]

theorem dot_comm (f g : Torus d N → ℝ) : dot f g = dot g f :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem dot_add (f g h : Torus d N → ℝ) : dot f (g + h) = dot f g + dot f h := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_sub (f g h : Torus d N → ℝ) : dot f (g - h) = dot f g - dot f h := by
  simp [dot, mul_sub, sum_sub_distrib]

theorem dot_smul (t : ℝ) (f g : Torus d N → ℝ) : dot (t • f) g = t * dot f g := by
  simp [dot, mul_sum, mul_assoc]

theorem dot_nonneg {f g : Torus d N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ dot f g := sum_nonneg fun x _ ↦ mul_nonneg (hf x) (hg x)

theorem dot_sweep (K : ℕ) (f : Torus d N → ℝ) : dot (sweep (K + 1) f) f = green K f := by
  rw [dot_comm, green]
  simp only [dot, sweep_apply, mul_sum]
  exact sum_comm

theorem green_smul (K : ℕ) (t : ℝ) (f : Torus d N → ℝ) :
    green K (t • f) = t ^ 2 * green K f := by
  simp only [green, avg_iterate_smul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dot_smul, dot_comm, dot_smul, dot_comm]
  ring

/-- The Dirichlet energy of the swept function is at most its truncated Green energy. -/
theorem sweep_energy_le (K : ℕ) {f : Torus d N → ℝ} (h : ∀ j x, 0 ≤ avg^[j] f x) :
    dot (sweep (K + 1) f) (sweep (K + 1) f - avg (sweep (K + 1) f)) ≤ green K f := by
  rw [sweep_sub, dot_sub, dot_sweep]
  have h1 : 0 ≤ dot (sweep (K + 1) f) (avg^[K + 1] f) := by
    refine dot_nonneg (fun x ↦ ?_) (h _)
    rw [sweep_apply]
    exact sum_nonneg fun j _ ↦ h j x
  linarith

end StatMech.Cubic.Critical
