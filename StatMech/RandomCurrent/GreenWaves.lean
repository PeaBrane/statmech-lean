module

public import StatMech.RandomCurrent.Torus
public import StatMech.RandomCurrent.InfraredGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourier modes of the periodic nearest-neighbor Laplacian in ADCS §3.3. -/
@[expose] public section
noncomputable section
open Finset
open scoped Real RealInnerProductSpace
namespace StatMech.RandomCurrent.Torus
open Box NearestNeighbor

variable {n : ℕ} [NeZero n]

private def phase (k : Fin 3 → ℤ) (y x : Vertex (2 * n)) : ℝ :=
  2 * π * ⟪mode n k, embed (coord x - coord y)⟫

/-- The wrap at the end of a coordinate changes the phase by an integer number of turns. -/
private theorem phase_next (k : Fin 3 → ℤ) (y x : Vertex (2 * n)) (i : Fin 3) :
    ∃ a : ℤ, phase k y (nextV i x) =
      phase k y x + 2 * π * mode n k i - a * (2 * π) := by
  have hn : 0 < n := NeZero.pos _
  have hdiff : phase k y (nextV i x) - phase k y x =
      2 * π * ((((x i + 1).val : ℝ) - (x i).val) * mode n k i) := by
    unfold phase mode embed
    rw [← mul_sub, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
      dotProduct, dotProduct, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
    · simp [coord, nextV]
      ring
    · intro j _ hji
      simp [coord, nextV, hji]
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * n by omega)] at hdiff
  split at hdiff
  · next h =>
    refine ⟨k i, ?_⟩
    rw [Nat.cast_sub h] at hdiff
    push_cast at hdiff
    have hm : 2 * (n : ℝ) * mode n k i = k i := by
      change 2 * (n : ℝ) * (k i / (2 * (n : ℝ))) = _
      field_simp
    linarith only [hdiff, congrArg (fun a : ℝ ↦ a * (2 * π)) hm]
  · refine ⟨0, ?_⟩
    push_cast at hdiff ⊢
    linarith only [hdiff]

/-- Every cosine wave has eigenvalue equal to the lattice dispersion, including the
constant wave. Integer frequencies need not be restricted to the fundamental domain. -/
theorem lap_cos (k : Fin 3 → ℤ) (y x : Vertex (2 * n)) :
    lap (fun z ↦ Real.cos (2 * π * ⟪mode n k, embed (coord z - coord y)⟫)) x =
      energy (mode n k) * Real.cos (2 * π * ⟪mode n k, embed (coord x - coord y)⟫) := by
  change lap (fun z ↦ Real.cos (phase k y z)) x = energy (mode n k) * Real.cos (phase k y x)
  rw [lap, energy, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨a, ha⟩ := phase_next k y x i
  obtain ⟨b, hb⟩ := phase_next k y (prevV i x) i
  have hprev : nextV i (prevV i x) = x := by
    funext j
    by_cases hj : j = i
    · simp [nextV, prevV, hj]
    · simp [nextV, prevV, hj]
  rw [hprev] at hb
  have hback : phase k y (prevV i x) = phase k y x - 2 * π * mode n k i + b * (2 * π) := by
    linarith only [hb]
  rw [ha, hback, Real.cos_sub_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add,
    Real.cos_sub]
  ring

end StatMech.RandomCurrent.Torus
