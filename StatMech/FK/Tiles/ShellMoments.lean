module

public import StatMech.FK.Tiles.BondComparison
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Polynomial moments from buffered shells

Iterate a finite FK moment bound conditional on the switches already exposed. Within a
group these switches determine all earlier increments. Different groups may overlap.
Bounding the sum by the number of groups times their maximum costs a fixed increase in
the required rate. A logarithmic number of shells then gives a polynomial moment.

The comparison of local counts with shell increments and the uniform estimate on each
buffer are geometric and probabilistic inputs, respectively.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {lam t L C : ℝ} {cap : Flag M → Flag M}
  {σ : Tile M → Bool} {R : Finset (Tile M)} {X Y : (Tile M → Bool) → ℝ}

/-- Conditional FK expectation at most `L` on every trace of the switches on `R`.
Multiplying through by the mass handles empty fibers as well. -/
def TraceBound (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (R : Finset (Tile M)) (X : (Tile M → Bool) → ℝ) (L : ℝ) : Prop :=
  ∀ η, let S := univ.filter fun A ↦ switchTrace R (switched σ A) = η
       D.fkSum lam cap σ S X ≤ L * D.fkSum lam cap σ S 1

theorem traceBound_iff (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    D.TraceBound lam cap σ R X L ↔
      ∀ η, let S := univ.filter fun A ↦ switchTrace R (switched σ A) = η
           S.Nonempty → D.fkSum lam cap σ S X / D.fkSum lam cap σ S 1 ≤ L := by
  constructor
  · intro h η S hs
    exact (div_le_iff₀ (D.fkSum_one_pos cap σ h₀ h₁ S hs)).mpr (h η)
  intro h η S
  by_cases hs : S.Nonempty
  · exact (div_le_iff₀ (D.fkSum_one_pos cap σ h₀ h₁ S hs)).mp (h η hs)
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp [fkSum]

private theorem fkSum_mono (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (S : Finset (Finset (Tile M))) (h : ∀ τ, X τ ≤ Y τ) :
    D.fkSum lam cap σ S X ≤ D.fkSum lam cap σ S Y := by
  refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (h _) ?_
  simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)).le

private theorem fkSum_sum {ι : Type*} (s : Finset ι) (F : ι → (Tile M → Bool) → ℝ)
    (S : Finset (Finset (Tile M))) :
    D.fkSum lam cap σ S (fun τ ↦ ∑ i ∈ s, F i τ) = ∑ i ∈ s, D.fkSum lam cap σ S (F i) := by
  simp only [fkSum, mul_sum]
  rw [sum_comm]

private theorem fkSum_const_mul (c : ℝ) (S : Finset (Finset (Tile M))) :
    D.fkSum lam cap σ S (fun τ ↦ c * X τ) = c * D.fkSum lam cap σ S X := by
  rw [fkSum, fkSum, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- A tail with `log 2` of spare decay gives an exponential moment under the same conditioning. -/
theorem TraceBound.exp_of_tail (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C)
    (Z : (Tile M → Bool) → ℕ)
    (ht : ∀ k : ℕ, D.TraceBound lam cap σ R (fun τ ↦ if k ≤ Z τ then 1 else 0)
      (C * exp (-((t + log 2) * k)))) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * Z τ)) (2 * C) := by
  intro η S
  let N := univ.sup Z + 1
  let F := fun (k : ℕ) (τ : Tile M → Bool) ↦ exp (t * k) * if k ≤ Z τ then 1 else 0
  have h (τ) : exp (t * Z τ) ≤ ∑ k ∈ range N, F k τ := by
    have hm : Z τ ∈ range N := mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ τ)))
    have hn : ∀ k ∈ range N, 0 ≤ F k τ := fun k _ ↦ by unfold F; split_ifs <;> positivity
    simpa only [F, le_refl, ite_true, mul_one] using single_le_sum hn hm
  refine (fkSum_mono h₀ h₁ S h).trans ?_
  rw [fkSum_sum (range N) F]
  calc
    _ ≤ ∑ k ∈ range N, (2⁻¹ : ℝ) ^ k * (C * D.fkSum lam cap σ S 1) := by
      refine sum_le_sum fun k _ ↦ ?_
      unfold F
      rw [fkSum_const_mul]
      refine (mul_le_mul_of_nonneg_left (ht k η) (exp_pos _).le).trans_eq ?_
      rw [show (2⁻¹ : ℝ) = exp (-log 2) by rw [exp_neg, exp_log two_pos], ← exp_nat_mul,
        ← mul_assoc, mul_left_comm (exp _) C, ← exp_add]
      dsimp only [S]
      ring_nf
    _ ≤ 2 * C * D.fkSum lam cap σ S 1 := by
      have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := N)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      norm_num [Nat.Ico_zero_eq_range] at hgeom
      simp only [one_div] at hgeom
      rw [← sum_mul, mul_assoc]
      have hm : 0 ≤ D.fkSum lam cap σ S 1 := by
        by_cases hs : S.Nonempty
        · exact (D.fkSum_one_pos cap σ h₀ h₁ S hs).le
        simp [not_nonempty_iff_eq_empty.mp hs, fkSum]
      exact mul_le_mul_of_nonneg_right hgeom (mul_nonneg hC hm)

private theorem fkSum_by_trace (hY : SwitchLocal R Y) :
    D.fkSum lam cap σ univ (fun τ ↦ X τ * Y τ) =
      ∑ η, D.fkSum lam cap σ (univ.filter fun A ↦ switchTrace R (switched σ A) = η) X * Y η := by
  unfold fkSum
  rw [← sum_fiberwise univ (fun A ↦ switchTrace R (switched σ A))]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun A hA ↦ ?_
  dsimp only
  rw [mul_assoc, hY (switched σ A) η]
  intro u hu
  rw [← (mem_filter.mp hA).2, switchTrace, ite_eq_left hu]

/-- One conditioning step, allowing any nonnegative factor known from the exposed switches. -/
theorem TraceBound.mul_le (h : D.TraceBound lam cap σ R X L) (h₀ : 0 < lam)
    (h₁ : lam ≤ π / 3) (hY : SwitchLocal R Y) (hy : ∀ τ, 0 ≤ Y τ) :
    D.bondMean lam cap σ (fun τ ↦ X τ * Y τ) ≤ L * D.bondMean lam cap σ Y := by
  unfold bondMean
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty).le
  have e := fkSum_by_trace (D := D) (lam := lam) (cap := cap) (σ := σ) (X := 1) hY
  simp only [Pi.one_apply, one_mul] at e
  rw [fkSum_by_trace hY, e, mul_sum]
  refine sum_le_sum fun η _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h η) (hy η)

/-- A sequence of shell increments. At each step the trace used in the conditional estimate
must determine all earlier counts, for example by exposing the exterior of a disjoint buffer. -/
structure ShellGroup (M : ℕ) [NeZero M] where
  length : ℕ
  exposed : ℕ → Finset (Tile M)
  count : ℕ → (Tile M → Bool) → ℕ
  past : ∀ j < length, ∀ i < j, SwitchLocal (exposed j) (fun τ ↦ (count i τ : ℝ))

/-- Total number of passages in one group, with multiplicities. -/
def ShellGroup.total (G : ShellGroup M) (τ : Tile M → Bool) : ℕ :=
  ∑ j ∈ range G.length, G.count j τ

/-- Each shell has an exponential moment at rate `t` at most `L` given its exposed switches. -/
def ShellGroup.Moment (G : ShellGroup M) (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M)
    (σ : Tile M → Bool) (t L : ℝ) : Prop :=
  ∀ j < G.length, D.TraceBound lam cap σ (G.exposed j) (fun τ ↦ exp (t * G.count j τ)) L

/-- Iterated conditioning within a group. The rate stays fixed as the group grows. -/
theorem ShellGroup.moment_le {G : ShellGroup M} (h : G.Moment D lam cap σ t L)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hL : 0 ≤ L) :
    D.bondMean lam cap σ (fun τ ↦ exp (t * G.total τ)) ≤ L ^ G.length := by
  let F (j : ℕ) (τ : Tile M → Bool) := exp (t * ∑ i ∈ range j, (G.count i τ : ℝ))
  have step (j : ℕ) (hj : j ≤ G.length) : D.bondMean lam cap σ (F j) ≤ L ^ j := by
    induction j with
    | zero =>
      have hp := D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty
      have he : F 0 = 1 := by funext τ; simp [F]
      rw [he, bondMean, div_self hp.ne', pow_zero]
    | succ j ih =>
      have hF : SwitchLocal (G.exposed j) (F j) := by
        intro τ υ he
        exact congrArg (fun x ↦ exp (t * x))
          (sum_congr rfl fun i hi ↦ G.past j hj i (mem_range.mp hi) τ υ he)
      have he : F (j + 1) = fun τ ↦ exp (t * G.count j τ) * F j τ := by
        funext τ
        unfold F
        rw [sum_range_succ, mul_add, exp_add, mul_comm]
      rw [he, pow_succ']
      exact ((h j hj).mul_le h₀ h₁ hF (fun _ ↦ (exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) hL)
  simpa only [total, Nat.cast_sum, F] using step G.length le_rfl

private theorem bondMean_mono (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (h : ∀ τ, X τ ≤ Y τ) :
    D.bondMean lam cap σ X ≤ D.bondMean lam cap σ Y :=
  div_le_div_of_nonneg_right (fkSum_mono h₀ h₁ univ h)
    (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty).le

variable {m b d : ℕ} {H : ℝ}

/-- A count dominated by `b` plus `d` times the sum over `m` groups has a moment at rate `t`
if the increments in each group have conditional moments at rate `t * d * m`. The exponent
is affine in the upper bound `H` on the number of shells per group. -/
theorem bondMean_exp_le_of_shells (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : 0 ≤ t) (hL : 1 ≤ L) (hm : 0 < m) (G : Fin m → ShellGroup M)
    (hlen : ∀ j, ((G j).length : ℝ) ≤ H)
    (hmom : ∀ j, (G j).Moment D lam cap σ (t * d * m) L)
    (Z : (Tile M → Bool) → ℕ) (hZ : ∀ τ, Z τ ≤ b + d * ∑ j, (G j).total τ) :
    D.bondMean lam cap σ (fun τ ↦ exp (t * Z τ)) ≤ exp (t * b + (log m + H * log L)) := by
  let F (j : Fin m) (τ : Tile M → Bool) := exp (t * d * m * (G j).total τ)
  have h (τ) : exp (t * Z τ) ≤ exp (t * b) * ∑ j, F j τ := by
    obtain ⟨j, hj, hmax⟩ := exists_max_image univ (fun j ↦ (G j).total τ)
      ⟨⟨0, hm⟩, mem_univ _⟩
    have hz : Z τ ≤ b + d * (m * (G j).total τ) := by
      refine (hZ τ).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d ?_) b)
      simpa using (sum_le_sum hmax : ∑ i, (G i).total τ ≤ ∑ _ : Fin m, (G j).total τ)
    have hz' : (Z τ : ℝ) ≤ b + (d : ℝ) * (m * ((G j).total τ : ℝ)) := by exact_mod_cast hz
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz' ht)).trans ?_
    rw [mul_add, exp_add, ← mul_assoc t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i ↦ F i τ) (fun _ _ ↦ (exp_pos _).le) hj) (exp_pos _).le
  refine (bondMean_mono h₀ h₁ h).trans ?_
  rw [bondMean, fkSum_const_mul, fkSum_sum univ F, mul_div_assoc, sum_div,
    exp_add (t * b), exp_add (log m), exp_log (by exact_mod_cast hm : 0 < (m : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  calc
    _ ≤ ∑ _ : Fin m, exp (H * log L) := by
      refine sum_le_sum fun j _ ↦ ?_
      refine (ShellGroup.moment_le (hmom j) h₀ h₁ (zero_le_one.trans hL)).trans ?_
      have hlog := mul_le_mul_of_nonneg_right (hlen j) (log_nonneg hL)
      simpa only [exp_nat_mul, exp_log (zero_lt_one.trans_le hL)] using exp_le_exp.mpr hlog
    _ = m * exp (H * log L) := by simp

/-- The base for every marked bank and distant point is at most `2 / sin lam`, even for
an absence indicator. This bound never takes the logarithm of a vanishing weight. -/
theorem siteFactor_rpow_le_exp (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) {p : ℝ} (hp : 0 ≤ p)
    (D : Diagram M) (r : ℕ) (i : Flag M ⊕ Tile M) (τ : Tile M → Bool) :
    D.siteFactor lam r i τ ^ p ≤ exp (p * log (2 / sin lam) *
      Sum.elim (D.arcsOver r τ) (D.loopsAround r τ) i) := by
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  have hc' : 0 < cos lam := by linarith
  let k := Sum.elim (D.arcsOver r τ) (D.loopsAround r τ) i
  have hw : D.siteFactor lam r i τ ≤ (2 / sin lam) ^ k := by
    cases i with
    | inl f =>
      refine pow_le_pow_left₀ (by unfold arcWeight; positivity) ?_ _
      rw [arcWeight, div_le_div_iff_of_pos_right hs]
      exact (abs_cos_le_one _).trans (by norm_num)
    | inr v =>
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine le_trans ?_ (show (2 : ℝ) ≤ 2 / sin lam by
        rw [le_div_iff₀ hs]
        linarith [sin_le_one lam])
      rw [div_le_iff₀ hc']
      exact (abs_cos_le_one _).trans (by linarith)
  refine (rpow_le_rpow (D.siteFactor_nonneg h₀ h₁ r i τ) hw hp).trans_eq ?_
  rw [← rpow_natCast, ← rpow_mul (by positivity), rpow_def_of_pos (by positivity)]
  dsimp only [k]
  ring_nf

/-- **Polynomial upper moments for one bank or distant point.** If the number of shell
increments in each group is at most `A * log n + B`, the exponent of `n` is `A * log L`.
The geometric domination may include an additive mesh correction `b` and multiplicity `d`. -/
theorem bondMean_siteFactor_le_of_shells (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    {p A B : ℝ} {n r : ℕ} (hp : 0 ≤ p) (hL : 1 ≤ L) (hm : 0 < m)
    (G : Fin m → ShellGroup M) (hlen : ∀ j, ((G j).length : ℝ) ≤ A * log n + B)
    (hmom : ∀ j, (G j).Moment D lam cap σ (p * log (2 / sin lam) * d * m) L)
    (i : Flag M ⊕ Tile M)
    (hZ : ∀ τ, Sum.elim (D.arcsOver r τ) (D.loopsAround r τ) i ≤ b + d * ∑ j, (G j).total τ) :
    D.bondMean lam cap σ (fun τ ↦ D.siteFactor lam r i τ ^ p) ≤
      exp (A * log L * log n + (B * log L + p * log (2 / sin lam) * b + log m)) := by
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have ht : 0 ≤ p * log (2 / sin lam) := by
    refine mul_nonneg hp (log_nonneg ?_)
    rw [le_div_iff₀ hs]
    linarith [sin_le_one lam]
  refine (bondMean_mono h₀ h₁ (siteFactor_rpow_le_exp h₀ h₁ hp D r i)).trans ?_
  refine (bondMean_exp_le_of_shells h₀ h₁ ht hL hm G hlen hmom _ hZ).trans_eq ?_
  congr 1
  ring

end StatMech.Tiles.Diagram
