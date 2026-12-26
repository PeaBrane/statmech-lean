module

public import StatMech.FK.Tiles.PassageAmplification
import StatMech.FK.Tiles.OccupationTrace
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# From component exploration to a conditional passage moment

On reaching the `j`th successful discovery, record all queried bonds, including the
exterior and unsuccessful searches. A blocker of uniformly positive probability on
every such record gives geometric decay on the original exterior trace. Counts in
overlapping charts need no independence.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {lam ε t : ℝ} {cap : Flag M → Flag M}
    {σ : Tile M → Bool} {R : Finset (Tile M)} {Y : (Tile M → Bool) → ℕ}

/-- At stage `j` (including zero) all completions of the observed bonds must reach
that stage with the same record. On each such cylinder a blocker prevents the next
success and has at least an `ε` fraction of the FK mass. -/
structure ComponentExploration (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M)
    (σ : Tile M → Bool) (R : Finset (Tile M)) (Y : (Tile M → Bool) → ℕ) (ε : ℝ) where
  seen : ℕ → Finset (Tile M) → Finset (Tile M)
  blocked : ℕ → Finset (Tile M) → Prop
  exterior : ∀ j A, j ≤ Y (switched σ A) → R ⊆ seen j A
  stable : ∀ j A, j ≤ Y (switched σ A) → ∀ B, B ∩ seen j A = A ∩ seen j A →
    j ≤ Y (switched σ B) ∧ seen j B = seen j A
  stop : ∀ j A, j ≤ Y (switched σ A) → blocked j A → Y (switched σ A) = j
  failure : ∀ j A, j ≤ Y (switched σ A) →
    let S := univ.filter fun B ↦ B ∩ seen j A = A ∩ seen j A
    ε * D.fkSum lam cap σ S 1 ≤ D.fkSum lam cap σ (S.filter (blocked j)) 1

namespace ComponentExploration

variable (E : D.ComponentExploration lam cap σ R Y ε)

include E in
private theorem step (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (η : Tile M → Bool) (j : ℕ) :
    let S := univ.filter fun A ↦ switchTrace R (switched σ A) = η
    let T := S.filter fun A ↦ j ≤ Y (switched σ A)
    D.fkSum lam cap σ T (fun τ ↦ if j + 1 ≤ Y τ then 1 else 0) ≤
      (1 - ε) * D.fkSum lam cap σ T 1 := by
  intro S T
  let past (A) := (E.seen j A, A ∩ E.seen j A)
  have split (X) : D.fkSum lam cap σ T X =
      ∑ r ∈ T.image past, D.fkSum lam cap σ (T.filter fun A ↦ past A = r) X :=
    (sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem past h) _).symm
  rw [split, split 1, mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
  obtain ⟨ha, hj⟩ := mem_filter.mp hA
  let U := univ.filter fun B ↦ B ∩ E.seen j A = A ∩ E.seen j A
  have eq : T.filter (fun B ↦ past B = past A) = U := by
    ext B
    simp only [S, T, U, past, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨_, he, hb⟩
      rwa [he] at hb
    intro hb
    obtain ⟨hk, he⟩ := E.stable j A hj B hb
    refine ⟨⟨?_, hk⟩, he, by rwa [he]⟩
    refine Eq.trans ((switchTrace_switched_eq_iff σ R B A).2 ?_) (mem_filter.mp ha).2
    simpa only [Finset.inter_assoc, inter_eq_right.mpr (E.exterior j A hj)] using
      congrArg (fun X ↦ X ∩ R) hb
  rw [eq]
  have disj : D.fkSum lam cap σ U (fun τ ↦ if j + 1 ≤ Y τ then 1 else 0) +
      D.fkSum lam cap σ (U.filter (E.blocked j)) 1 ≤ D.fkSum lam cap σ U 1 := by
    simp only [fkSum, Pi.one_apply, mul_one, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun B hB ↦ ?_
    have h := (E.stable j A hj B (mem_filter.mp hB).2).1
    by_cases hb : E.blocked j B
    · simp [hb, E.stop j B h hb]
    simp only [ite_eq_right hb, add_zero]
    refine mul_le_of_le_one_right ?_ (by split <;> simp)
    simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {B} (singleton_nonempty B)).le
  have hfail : ε * D.fkSum lam cap σ U 1 ≤ D.fkSum lam cap σ (U.filter (E.blocked j)) 1 :=
    E.failure j A hj
  linarith

include E in
/-- The geometric tail holds on every exterior trace, starting with mass one at zero. -/
theorem tail (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hε : ε ≤ 1) (j : ℕ) :
    D.TraceBound lam cap σ R (fun τ ↦ if j ≤ Y τ then 1 else 0) ((1 - ε) ^ j) := by
  intro η S
  induction j with
  | zero => simp [fkSum]
  | succ j ih =>
    let T := S.filter fun A ↦ j ≤ Y (switched σ A)
    have succ_eq : D.fkSum lam cap σ S (fun τ ↦ if j + 1 ≤ Y τ then 1 else 0) =
        D.fkSum lam cap σ T (fun τ ↦ if j + 1 ≤ Y τ then 1 else 0) := by
      unfold fkSum T
      rw [sum_filter (fun A ↦ j ≤ Y (switched σ A))]
      refine sum_congr rfl fun A _ ↦ ?_
      by_cases h : j ≤ Y (switched σ A)
      · simp only [ite_eq_left h]
      simp [h, show ¬j + 1 ≤ Y (switched σ A) by omega]
    have now : D.fkSum lam cap σ T 1 =
        D.fkSum lam cap σ S (fun τ ↦ if j ≤ Y τ then 1 else 0) := by
      simp only [T, fkSum, sum_filter, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [succ_eq, pow_succ', mul_assoc]
    refine (E.step h₀ h₁ η j).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hε))
    exact now.trans_le ih

end ComponentExploration

/-- Integrate a geometric tail at every rate for which the geometric series converges.
This also handles slow decay, when the tail need not have a spare factor of `2⁻¹`. -/
theorem TraceBound.exp_of_geometric {ρ : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hρ : 0 ≤ ρ) (hr : ρ * exp t < 1)
    (htail : ∀ j : ℕ, D.TraceBound lam cap σ R (fun τ ↦ if j ≤ Y τ then 1 else 0) (ρ ^ j)) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * Y τ)) (1 / (1 - ρ * exp t)) := by
  intro η S
  let N := univ.sup Y + 1
  let F (j : ℕ) (τ : Tile M → Bool) := exp (t * j) * if j ≤ Y τ then 1 else 0
  have h (τ) : exp (t * Y τ) ≤ ∑ j ∈ range N, F j τ := by
    have hm : Y τ ∈ range N := mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ τ)))
    have hn : ∀ j ∈ range N, 0 ≤ F j τ := fun j _ ↦ by unfold F; split <;> positivity
    simpa only [F, le_refl, ite_true, mul_one] using single_le_sum hn hm
  calc
    _ ≤ D.fkSum lam cap σ S (fun τ ↦ ∑ j ∈ range N, F j τ) := by
      refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (h _) ?_
      simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)).le
    _ = ∑ j ∈ range N, D.fkSum lam cap σ S (F j) := by
      simp only [fkSum, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ j ∈ range N, (ρ * exp t) ^ j * D.fkSum lam cap σ S 1 := by
      refine sum_le_sum fun j _ ↦ ?_
      have hmul : D.fkSum lam cap σ S (F j) =
          exp (t * j) * D.fkSum lam cap σ S (fun τ ↦ if j ≤ Y τ then 1 else 0) := by
        rw [fkSum, fkSum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
      rw [hmul, mul_pow, ← exp_nat_mul, mul_comm (j : ℝ), mul_comm (ρ ^ j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (htail j η) (exp_pos _).le
    _ ≤ 1 / (1 - ρ * exp t) * D.fkSum lam cap σ S 1 := by
      rw [← sum_mul]
      have hm : 0 ≤ D.fkSum lam cap σ S 1 := by
        by_cases hs : S.Nonempty
        · exact (D.fkSum_one_pos cap σ h₀ h₁ S hs).le
        simp [not_nonempty_iff_eq_empty.mp hs, fkSum]
      refine mul_le_mul_of_nonneg_right ?_ hm
      simpa only [Nat.Ico_zero_eq_range, pow_zero] using
        geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (mul_nonneg hρ (exp_pos _).le) hr

variable {n b : ℕ}

/-- A fixed family of charts costs a factor of `n` in both slope and prefactor.
The deterministic comparison can count several visits by a single strand. -/
theorem TraceBound.exp_of_component_cover (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hε : ε ≤ 1) (hn : 0 < n) (ht : 0 ≤ t) (hr : (1 - ε) * exp (2 * n * t) < 1)
    (W : Fin n → (Tile M → Bool) → ℕ)
    (E : ∀ i, D.ComponentExploration lam cap σ R (W i) ε)
    (Z : (Tile M → Bool) → ℕ) (hZ : ∀ τ, Z τ ≤ b + 2 * ∑ i, W i τ) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * Z τ))
      (n * exp (t * b) / (1 - (1 - ε) * exp (2 * n * t))) := by
  intro η S
  let F (i : Fin n) (τ) := exp (2 * n * t * W i τ)
  have hi (i) : D.TraceBound lam cap σ R (F i) (1 / (1 - (1 - ε) * exp (2 * n * t))) :=
    exp_of_geometric h₀ h₁ (sub_nonneg.mpr hε) hr ((E i).tail h₀ h₁ hε)
  have point (τ) : exp (t * Z τ) ≤ exp (t * b) * ∑ i, F i τ := by
    obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun i ↦ W i τ) ⟨⟨0, hn⟩, mem_univ _⟩
    have hsum : Z τ ≤ b + 2 * (n * W i τ) := by
      refine (hZ τ).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
      simpa using (sum_le_sum hmax : ∑ j, W j τ ≤ ∑ _ : Fin n, W i τ)
    have hcast : (Z τ : ℝ) ≤ b + 2 * ((n : ℝ) * W i τ) := by exact_mod_cast hsum
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j ↦ F j τ) (fun _ _ ↦ (exp_pos _).le) hi) (exp_pos _).le)
    unfold F
    rw [← exp_add, exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hcast ht).trans_eq (by ring)
  calc
    _ ≤ D.fkSum lam cap σ S (fun τ ↦ exp (t * b) * ∑ i, F i τ) := by
      refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (point _) ?_
      simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)).le
    _ = exp (t * b) * ∑ i, D.fkSum lam cap σ S (F i) := by
      simp only [fkSum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ ≤ exp (t * b) * ∑ _ : Fin n,
        1 / (1 - (1 - ε) * exp (2 * n * t)) * D.fkSum lam cap σ S 1 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hi i η) (exp_pos _).le
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- One positive rate for `n` charts, chosen before fixing any diagram or exterior. -/
def componentRate (ε : ℝ) (n : ℕ) : ℝ := ε / (4 * n)

/-- The moment bound for the explicit component rate and passage overhead `b`. -/
def componentBound (ε : ℝ) (n b : ℕ) : ℝ :=
  n * exp (componentRate ε n * b) / (1 - (1 - ε) * exp (ε / 2))

theorem componentRate_pos (hε : 0 < ε) (hn : 0 < n) : 0 < componentRate ε n := by
  unfold componentRate
  positivity

private theorem component_ratio_lt_one (hε : 0 < ε) : (1 - ε) * exp (ε / 2) < 1 := by
  calc
    _ ≤ exp (-ε) * exp (ε / 2) :=
      mul_le_mul_of_nonneg_right (one_sub_le_exp_neg ε) (exp_pos _).le
    _ < 1 := by rw [← exp_add, exp_lt_one_iff]; linarith

theorem componentBound_ge_one (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n) (b : ℕ) :
    1 ≤ componentBound ε n b := by
  unfold componentBound
  rw [le_div_iff₀ (sub_pos.mpr (component_ratio_lt_one hε)), one_mul]
  refine (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hε') (exp_pos _).le)).trans ?_
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (one_le_exp (mul_nonneg (componentRate_pos hε hn).le (Nat.cast_nonneg _)))

/-- **A uniform positive rate on every exterior trace.** For each chart give the
stable records and local blockers, and compare the actual passage count with the
sum of the component counts. This supplies the local moment in
`TraceBound.exp_of_colored_squares` with `componentBound_ge_one`. -/
theorem TraceBound.exp_of_components (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hn : 0 < n) (W : Fin n → (Tile M → Bool) → ℕ)
    (E : ∀ i, D.ComponentExploration lam cap σ R (W i) ε)
    (Z : (Tile M → Bool) → ℕ) (hZ : ∀ τ, Z τ ≤ b + 2 * ∑ i, W i τ) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (componentRate ε n * Z τ)) (componentBound ε n b) := by
  have he : 2 * (n : ℝ) * componentRate ε n = ε / 2 := by
    unfold componentRate
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    norm_num
  have hr : (1 - ε) * exp (2 * n * componentRate ε n) < 1 := by
    rw [he]
    exact component_ratio_lt_one hε
  simpa only [he, componentBound] using
    exp_of_component_cover h₀ h₁ hε' hn (componentRate_pos hε hn).le hr W E Z hZ

end StatMech.Tiles.Diagram
