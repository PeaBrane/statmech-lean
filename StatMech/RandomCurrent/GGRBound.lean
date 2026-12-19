module

public import StatMech.RandomCurrent.GGR
public import StatMech.RandomCurrent.Exploration
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! The fixed-environment two-arm bound of §3, with the parameters of the paper.
Only clusters touching active edges contribute. In particular the number of
isolated boundary vertices in an environment need not enter the estimate. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace StatMech.RandomCurrent.GGR

variable {V E : Type*} (G : Network V E) (I : Finset E) (D : Finset V) (A : Finset E)

/-- Boundary clusters touching at least one active edge. -/
def active : Finset (G.Cluster A) :=
  (clusters G D A).filter fun c ↦ 0 < (incident G I A c).card

theorem card_active_le : (active G I D A).card ≤ D.card :=
  (card_filter_le _ _).trans card_image_le

private theorem sqrt_sum_le (N : ℕ) (hN : (active G I D A).card ≤ N) :
    (∑ c ∈ active G I D A, √((incident G I A c).card : ℝ)) ≤ √(2 * I.card * N) := by
  have hsum : (∑ c ∈ active G I D A, ((incident G I A c).card : ℝ)) ≤ 2 * I.card := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ (clusters G D A))
      (fun _ _ _ ↦ by positivity)).trans ?_
    exact_mod_cast sum_card_incident_le G I D A
  have hcs := Real.sum_sqrt_mul_sqrt_le (active G I D A)
    (f := fun c ↦ ((incident G I A c).card : ℝ)) (g := fun _ ↦ 1)
    (fun _ ↦ by positivity) (fun _ ↦ zero_le_one)
  simp only [sqrt_one, mul_one, sum_const, nsmul_eq_mul] at hcs
  rw [← Real.sqrt_mul (sum_nonneg (fun _ _ ↦ by positivity))] at hcs
  exact hcs.trans (sqrt_le_sqrt (mul_le_mul hsum (by exact_mod_cast hN)
    (by positivity) (by positivity)))

variable [Fintype E]

private theorem totalDelta_active (p : ℝ) (b : E → Bool) :
    totalDelta G I D p b =
      ∑ c ∈ active G I D (bonds univ b), delta p (incident G I (bonds univ b) c) b := by
  symm
  apply sum_subset (filter_subset _ (clusters G D (bonds univ b)))
  intro c hc hn
  have hempty : incident G I (bonds univ b) c = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_not_pos fun h ↦ hn (mem_filter.mpr ⟨hc, h⟩))
  rw [hempty]
  simp [delta, bonds]

private theorem totalDelta_le (p : Set.Icc (0 : ℝ) 1) (b : E → Bool) :
    totalDelta G I D p.val b ≤ 2 * I.card := by
  calc
    _ ≤ ∑ c ∈ clusters G D (bonds univ b), ((incident G I (bonds univ b) c).card : ℝ) := by
      refine sum_le_sum fun c _ ↦ ?_
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (mul_le_of_le_one_left
        (Nat.cast_nonneg _) p.property.2)
    _ ≤ _ := by exact_mod_cast sum_card_incident_le G I D (bonds univ b)

variable (p : Set.Icc (0 : ℝ) 1) (S : Finset V)
  (hS : ∀ e ∈ I, G.src e ∈ S ∧ G.dst e ∈ S) (N : ℕ) {t : ℝ}

include hS in
private theorem totalDelta_good (b : E → Bool)
    (hN : (active G I D (bonds univ b)).card ≤ N) (ht : 0 < t)
    (hg : ¬∃ x ∈ S, 0 < (query G I x b).card ∧
      t * √((query G I x b).card : ℝ) ≤ |delta p.val (query G I x b) b|) :
    totalDelta G I D p.val b ≤ t * √(2 * I.card * N) := by
  let A := bonds univ b
  rw [totalDelta_active]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_sum_le G I D A N hN) ht.le)
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  have hk : 0 < (incident G I A c).card := (mem_filter.mp hc).2
  obtain ⟨e, he⟩ := card_pos.mp hk
  obtain ⟨hei, hce⟩ := mem_filter.mp he
  have hex : ∃ x ∈ S, G.block A x = c :=
    hce.elim (fun h ↦ ⟨_, (hS e hei).1, h⟩) (fun h ↦ ⟨_, (hS e hei).2, h⟩)
  obtain ⟨x, hx, rfl⟩ := hex
  apply (le_abs_self _).trans
  exact (lt_of_not_ge fun h ↦ hg ⟨x, hx, hk, h⟩).le

variable [DecidableEq E]

/-- GGR estimate for the number of active edges touching two distinct boundary
clusters. A bound on cluster count is required only on the support of the law. -/
theorem expect_twoArm_le (μ : E → Weight Bool) (hμ : ∀ e ∈ I, μ e = Weight.bernoulli p)
    (S : Finset V) (hS : ∀ e ∈ I, G.src e ∈ S ∧ G.dst e ∈ S) (N : ℕ)
    (hN : ∀ b, 0 < (Weight.product μ).prob b → (active G I D (bonds univ b)).card ≤ N)
    (ht : 0 < t) (hp : 0 < p.val) :
    (Weight.product μ).expect (fun b ↦ ((twoArm G I D (bonds univ b)).card : ℝ)) ≤
      1 / p.val * (t * √(2 * I.card * N) + 4 * S.card * (I.card : ℝ)^2 * exp (-2 * t ^ 2)) := by
  let ν := Weight.product μ
  let bad (b : E → Bool) : ℝ := if ∃ x ∈ S, 0 < (query G I x b).card ∧
    t * √((query G I x b).card : ℝ) ≤ |delta p.val (query G I x b) b| then 1 else 0
  have hbad : ν.expect bad ≤ 2 * S.card * I.card * exp (-2 * t ^ 2) :=
    exploration_bound I p μ hμ (query G I) (query_subset G I) (incident_stable G I) S ht
  let K := t * √(2 * I.card * N)
  rw [one_div, le_inv_mul_iff₀ hp, ← expect_totalDelta G I D p μ hμ]
  calc
    _ ≤ ∑ b, ν.prob b * (K + 2 * I.card * bad b) := by
      rw [Weight.expect_prob]
      apply sum_le_sum
      intro b _
      rcases (show (0 : ℝ) ≤ ν.prob b from ν.prob_nonneg b).eq_or_lt with hz | hz
      · change ν.prob b * _ ≤ _
        rw [← hz, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ hz.le
      unfold bad
      split
      · rw [mul_one]
        exact (totalDelta_le G I D p b).trans (le_add_of_nonneg_left
          (mul_nonneg ht.le (sqrt_nonneg _)))
      · rw [mul_zero, add_zero]
        exact totalDelta_good G I D p S hS N b (hN b hz) ht (by assumption)
    _ = K + 2 * I.card * ν.expect bad := by
      rw [Weight.expect_prob, mul_sum]
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, Weight.sum_prob, one_mul]
      exact congrArg (K + ·) (sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
    _ ≤ K + 2 * I.card * (2 * S.card * I.card * exp (-2 * t ^ 2)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hbad (by positivity)) _
    _ = _ := by unfold K; ring

end StatMech.RandomCurrent.GGR
