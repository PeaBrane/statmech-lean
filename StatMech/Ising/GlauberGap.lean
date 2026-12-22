module

public import StatMech.Ising.GlauberGap.ZeroCoupling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A stronger ferromagnetic coupling can speed up heat-bath dynamics in a uniform field.

On the path with three vertices, in the field `log 10 / 2` and with one coupling equal to
`log 10 / 2`, raising the other coupling from `log 2 / 2` to `log 3 / 2` increases the spectral gap
of random-scan heat-bath dynamics. Up to a common factor the Gibbs weights are integers. The lower
bound on the second eigenvalue is the Rayleigh quotient of an explicit test function, and the upper
bound is an explicit sum of squares. -/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.Glauber

/-- The path `1 – 0 – 2`. The bond `0` joins `0` to `1` and the bond `1` joins `0` to `2`. -/
def path : Network (Fin 3) (Fin 2) := ⟨fun _ ↦ 0, ![1, 2]⟩

/-- The Gibbs weight of `path` up to a constant factor, with coupling `log w / 2` on the bond from
`0` to `2`. -/
def pathTable (w : ℝ) (σ : Fin 3 → Bool) : ℝ :=
  (if σ 0 = σ 1 then 10 else 1) * (if σ 0 = σ 2 then w else 1) *
    ((if σ 0 then 1 else 10) * (if σ 1 then 1 else 10) * (if σ 2 then 1 else 10)) / 10

private theorem pathTable_pos {w : ℝ} (hw : 0 < w) (σ : Fin 3 → Bool) : 0 < pathTable w σ := by
  unfold pathTable
  split_ifs <;> positivity

private theorem exp_half_log {a : ℝ} (ha : 0 < a) :
    exp (log a / 2) = exp (-(log a / 2)) * a := by
  calc exp (log a / 2) = exp (-(log a / 2) + log a) := by congr 1; ring
    _ = exp (-(log a / 2)) * a := by rw [exp_add, exp_log ha]

private theorem exp_bond {a : ℝ} (ha : 0 < a) (b c : Bool) :
    exp (log a / 2 * (Tilt.sign b * Tilt.sign c)) =
      exp (-(log a / 2)) * (if b = c then a else 1) := by
  cases b <;> cases c <;> simp [Tilt.sign, ← exp_half_log ha]

private theorem exp_field {a : ℝ} (ha : 0 < a) (b : Bool) :
    exp (log a / 2 * Tilt.sign b) = exp (-(log a / 2)) * (if b then 1 else a) := by
  cases b <;> simp [Tilt.sign, ← exp_half_log ha]

private theorem weight_path {w : ℝ} (hw : 0 < w) (σ : Fin 3 → Bool) :
    weight path ![log 10 / 2, log w / 2] (fun _ ↦ log 10 / 2) σ =
      10 * exp (-(log 10 / 2)) ^ 4 * exp (-(log w / 2)) * pathTable w σ := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h : weight path ![log 10 / 2, log w / 2] (fun _ ↦ log 10 / 2) σ =
      exp (log 10 / 2 * (Tilt.sign (σ 0) * Tilt.sign (σ 1))) *
        exp (log w / 2 * (Tilt.sign (σ 0) * Tilt.sign (σ 2))) *
        (exp (log 10 / 2 * Tilt.sign (σ 0)) * exp (log 10 / 2 * Tilt.sign (σ 1)) *
          exp (log 10 / 2 * Tilt.sign (σ 2))) := by
    simp only [weight, path, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, exp_add]
  rw [h, exp_bond h10, exp_bond hw, exp_field h10, exp_field h10, exp_field h10, pathTable]
  ring

private theorem secondEigenvalue_path {w : ℝ} (hw : 0 < w) :
    secondEigenvalue path ![log 10 / 2, log w / 2] (fun _ ↦ log 10 / 2) =
      sSup (meanZeroEigenvalues (pathTable w)) := by
  have hκ : 10 * exp (-(log 10 / 2)) ^ 4 * exp (-(log w / 2)) ≠ 0 := by positivity
  rw [secondEigenvalue_eq, funext (weight_path hw), meanZeroEigenvalues_const_mul hκ]

private theorem sum_spins (g : (Fin 3 → Bool) → ℝ) :
    ∑ σ, g σ = g ![false, false, false] + g ![true, false, false] + g ![false, true, false] +
      g ![true, true, false] + g ![false, false, true] + g ![true, false, true] +
      g ![false, true, true] + g ![true, true, true] := by
  have h : (univ : Finset (Fin 3 → Bool)) =
      {![false, false, false], ![true, false, false], ![false, true, false],
        ![true, true, false], ![false, false, true], ![true, false, true],
        ![false, true, true], ![true, true, true]} := by decide
  rw [h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

private theorem flip_zero (a b c : Bool) : flip (0 : Fin 3) ![a, b, c] = ![!a, b, c] := by
  funext i
  fin_cases i <;> rfl

private theorem flip_one (a b c : Bool) : flip (1 : Fin 3) ![a, b, c] = ![a, !b, c] := by
  funext i
  fin_cases i <;> rfl

private theorem flip_two (a b c : Bool) : flip (2 : Fin 3) ![a, b, c] = ![a, b, !c] := by
  funext i
  fin_cases i <;> rfl

private theorem certificate (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ)
    (h : 3000 * x0 + 10 * x1 + 30 * x2 + 10 * x3 + 100 * x4 + 3 * x5 + 1 * x6 + 3 * x7 = 0) :
    117 / 200 * (3000 * x0 ^ 2 + 10 * x1 ^ 2 + 30 * x2 ^ 2 + 10 * x3 ^ 2 + 100 * x4 ^ 2 + 3 * x5 ^ 2
      + 1 * x6 ^ 2 + 3 * x7 ^ 2) ≤
      3000 * 10 / (3000 + 10) * (x0 - x1) ^ 2 + 30 * 10 / (30 + 10) * (x2 - x3) ^ 2 + 100 * 3 / (100
        + 3) * (x4 - x5) ^ 2 + 1 * 3 / (1 + 3) * (x6 - x7) ^ 2 + 3000 * 30 / (3000 + 30) * (x0 - x2)
        ^ 2 + 10 * 10 / (10 + 10) * (x1 - x3) ^ 2 + 100 * 1 / (100 + 1) * (x4 - x6) ^ 2 + 3 * 3 / (3
        + 3) * (x5 - x7) ^ 2 + 3000 * 100 / (3000 + 100) * (x0 - x4) ^ 2 + 10 * 3 / (10 + 3) * (x1 -
        x5) ^ 2 + 30 * 1 / (30 + 1) * (x2 - x6) ^ 2 + 10 * 3 / (10 + 3) * (x3 - x7) ^ 2 := by
  have h7 : x7 = -(3000 * x0 + 10 * x1 + 30 * x2 + 10 * x3 + 100 * x4 + 3 * x5 + 1 * x6) / 3 := by
    linarith
  have key :
      (3000 * 10 / (3000 + 10) * (x0 - x1) ^ 2 + 30 * 10 / (30 + 10) * (x2 - x3) ^ 2 + 100 * 3 /
        (100 + 3) * (x4 - x5) ^ 2 + 1 * 3 / (1 + 3) * (x6 - x7) ^ 2 + 3000 * 30 / (3000 + 30) * (x0
        - x2) ^ 2 + 10 * 10 / (10 + 10) * (x1 - x3) ^ 2 + 100 * 1 / (100 + 1) * (x4 - x6) ^ 2 + 3 *
        3 / (3 + 3) * (x5 - x7) ^ 2 + 3000 * 100 / (3000 + 100) * (x0 - x4) ^ 2 + 10 * 3 / (10 + 3)
        * (x1 - x5) ^ 2 + 30 * 1 / (30 + 1) * (x2 - x6) ^ 2 + 10 * 3 / (10 + 3) * (x3 - x7) ^ 2) / 3
        -
        39 / 200 * (3000 * x0 ^ 2 + 10 * x1 ^ 2 + 30 * x2 ^ 2 + 10 * x3 ^ 2 + 100 * x4 ^ 2 + 3 * x5
          ^ 2 + 1 * x6 ^ 2 + 3 * x7 ^ 2) =
      1 / 599220 *
        (3329 * x3 + 999 * x5 + 383 * x6 + 23300 * x4 + 6540 * x2 + 699000 * x0 + 2030 * x1) ^ 2 +
      1 / 1529032077707113200 *
        (1715110986 * x5 + 79836021 * x6 + 7124757100 * x4 + 3065919630 * x2 + 239708913000 * x0 +
          559142710 * x1) ^ 2 +
      1 / 142132537292678695041018827739600 *
        (10179931708917631 * x6 + 43549076050824300 * x4 + 13282158876407790 * x2 +
          1425780718863729000 * x0 + 7604690984385430 * x1) ^ 2 +
      1 / 39659079629662820235160381645354823962 *
        (62835644969173602221 * x4 + 24459763431492855890 * x2 + 1499069327354067577000 * x0 +
          12581249334231719130 * x1) ^ 2 +
      1 / 103809146459068511218588509223704657078083774460 *
        (817858503546942728776563 * x2 + 20936736924829609088167000 * x0 - 76928566260946868636710 *
          x1) ^ 2 +
      5 / 1367481618479540603808837632473351789889524281047986923 *
        (38884352203045872323262285947 * x0 + 835356638103283428426319210 * x1) ^ 2 +
      78030165364803690957507042377 / 777687044060917446465245718940 *
        (x1) ^ 2 := by
    rw [h7]
    ring
  have hpos : (0 : ℝ) ≤
      1 / 599220 *
        (3329 * x3 + 999 * x5 + 383 * x6 + 23300 * x4 + 6540 * x2 + 699000 * x0 + 2030 * x1) ^ 2 +
      1 / 1529032077707113200 *
        (1715110986 * x5 + 79836021 * x6 + 7124757100 * x4 + 3065919630 * x2 + 239708913000 * x0 +
          559142710 * x1) ^ 2 +
      1 / 142132537292678695041018827739600 *
        (10179931708917631 * x6 + 43549076050824300 * x4 + 13282158876407790 * x2 +
          1425780718863729000 * x0 + 7604690984385430 * x1) ^ 2 +
      1 / 39659079629662820235160381645354823962 *
        (62835644969173602221 * x4 + 24459763431492855890 * x2 + 1499069327354067577000 * x0 +
          12581249334231719130 * x1) ^ 2 +
      1 / 103809146459068511218588509223704657078083774460 *
        (817858503546942728776563 * x2 + 20936736924829609088167000 * x0 - 76928566260946868636710 *
          x1) ^ 2 +
      5 / 1367481618479540603808837632473351789889524281047986923 *
        (38884352203045872323262285947 * x0 + 835356638103283428426319210 * x1) ^ 2 +
      78030165364803690957507042377 / 777687044060917446465245718940 *
        (x1) ^ 2 := by positivity
  linarith [key, hpos]

private theorem rayleigh_le (f : (Fin 3 → Bool) → ℝ) (h0 : ∑ σ, pathTable 3 σ * f σ = 0) :
    ∑ σ, pathTable 3 σ * f σ * scan (pathTable 3) f σ ≤
      161 / 200 * ∑ σ, pathTable 3 σ * f σ ^ 2 := by
  rw [sum_spins] at h0
  rw [sum_spins, sum_spins fun σ ↦ pathTable 3 σ * f σ ^ 2]
  simp only [scan_apply, Fin.sum_univ_three, cond_apply, flip_zero, flip_one, flip_two,
    Bool.not_false, Bool.not_true, Fintype.card_fin]
  norm_num [pathTable] at h0 ⊢
  have h := certificate (f ![false, false, false]) (f ![true, false, false])
    (f ![false, true, false]) (f ![true, true, false]) (f ![false, false, true])
    (f ![true, false, true]) (f ![false, true, true]) (f ![true, true, true]) (by linarith)
  linarith

/-- A mean-zero function close to the second eigenfunction at `w = 2`. -/
private def testFun (σ : Fin 3 → Bool) : ℝ :=
  if σ 2 then (if σ 1 then (if σ 0 then 2 else 1) else (if σ 0 then 1 else 0))
  else (if σ 1 then (if σ 0 then 2 else 1) else (if σ 0 then 1 else -57 / 2000))

private theorem exists_eigenvalue_gt :
    ∃ t ∈ meanZeroEigenvalues (pathTable 2), 403 / 500 < t := by
  refine exists_lt_mem_meanZeroEigenvalues (pathTable_pos two_pos) (g := testFun) ?_ ?_
  · rw [sum_spins]
    norm_num [pathTable, testFun]
  · rw [sum_spins, sum_spins fun σ ↦ pathTable 2 σ * testFun σ * scan (pathTable 2) testFun σ]
    simp only [scan_apply, Fin.sum_univ_three, cond_apply, flip_zero, flip_one, flip_two,
      Bool.not_false, Bool.not_true, Fintype.card_fin]
    norm_num [pathTable, testFun]

/-- Main result. On the path `1 – 0 – 2` in the uniform field `log 10 / 2`, with coupling
`log 10 / 2` between `0` and `1`, raising the coupling between `0` and `2` from `log 2 / 2` to
`log 3 / 2` increases the spectral gap of heat-bath dynamics. -/
theorem gap_path_lt :
    gap path ![log 10 / 2, log 2 / 2] (fun _ ↦ log 10 / 2) < 97 / 500 ∧
      97 / 500 < gap path ![log 10 / 2, log 3 / 2] (fun _ ↦ log 10 / 2) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  constructor
  · obtain ⟨t, ht, hlt⟩ := exists_eigenvalue_gt
    have := le_csSup (bddAbove_meanZeroEigenvalues _) ht
    rw [gap, secondEigenvalue_path two_pos]
    linarith
  · have : sSup (meanZeroEigenvalues (pathTable 3)) ≤ 161 / 200 :=
      Real.sSup_le (fun t ht ↦ le_of_mem_meanZeroEigenvalues (pathTable_pos h3) rayleigh_le ht)
        (by norm_num)
    rw [gap, secondEigenvalue_path h3]
    linarith

/-- So in a field the gap is not a decreasing function of nonnegative couplings, even on a path
with three vertices and with the same positive field everywhere. Nothing is claimed at zero
field. -/
theorem not_gap_antitone :
    ¬ ∀ J J' : Fin 2 → ℝ, 0 ≤ J → J ≤ J' →
      gap path J' (fun _ ↦ log 10 / 2) ≤ gap path J (fun _ ↦ log 10 / 2) := by
  intro h
  have h10 : (0 : ℝ) ≤ log 10 / 2 := div_nonneg (log_nonneg (by norm_num)) two_pos.le
  have h2 : (0 : ℝ) ≤ log 2 / 2 := div_nonneg (log_nonneg (by norm_num)) two_pos.le
  have h23 : log 2 / 2 ≤ log 3 / 2 :=
    div_le_div_of_nonneg_right (log_le_log two_pos (by norm_num)) two_pos.le
  have h1 := h ![log 10 / 2, log 2 / 2] ![log 10 / 2, log 3 / 2]
    (fun e ↦ by fin_cases e <;> assumption)
    (fun e ↦ by fin_cases e <;> first | exact le_rfl | exact h23)
  linarith [gap_path_lt.1, gap_path_lt.2]

end StatMech.Glauber
