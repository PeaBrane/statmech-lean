module

public import StatMech.Finite.Forest.Signs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Random-sign Ising models dominate weighted forests

Take any finite multigraph with real couplings `K` and independent fair signs `ε`. The average of
`log Ẑ` over the signs is at least half the log of the forest polynomial at the activities
`sinh² K` (`forest_domination`).

The proof is by induction on the edges. `forestGap_insert` writes the difference of the two sides
as a mixture of the differences after deleting and after contracting an edge, with the mixing
weight of the forest measure, plus a Jensen defect which is nonnegative by concavity of `log`.
-/

@[expose] public section
noncomputable section
open Classical Finset Real
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (K : E → ℝ)

/-- Averaged log partition function minus half the log forest polynomial at `sinh² K`. -/
def forestGap (D : Finset E) : ℝ :=
  (Weight.uniform (E → Bool)).expect (fun ε ↦ log (G.signPartition K ε D)) -
    1 / 2 * log (G.forestSum (fun e ↦ sinh (K e) ^ 2) D)

@[simp] theorem forestGap_empty : G.forestGap K ∅ = 0 := by
  simp [forestGap]

/-- Loops do not change the gap. -/
theorem forestGap_insert_of_loop {D : Finset E} {e : E} (he : e ∉ D) (h : G.src e = G.dst e) :
    G.forestGap K (insert e D) = G.forestGap K D := by
  simp [forestGap, G.average_log_signPartition_insert K D he,
    G.forestSum_insert_of_loop _ D h, h]

private theorem odds_mem {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a / (1 + a) ∧ a / (1 + a) ≤ 1 :=
  ⟨div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- The exact edge step. For a non-loop edge `e` outside `D`, the gap of `D + e` is a mixture of
the gaps after deleting and contracting `e`, plus half of a nonnegative Jensen defect `J`.
Here `p` is the forest probability that the ends of `e` are not linked before `e` is added, and
`t` is the forest probability that `e` is used once added. -/
theorem forestGap_insert (D : Finset E) (e : E) (he : e ∉ D) (hloop : G.src e ≠ G.dst e) :
    let y := fun b ↦ sinh (K b) ^ 2
    let p := (G.contract e).forestSum y D / G.forestSum y D
    let t := y e * p / (1 + y e * p)
    let ρ := fun ε ↦ (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2) / p
    let J := (Weight.uniform (E → Bool)).expect fun ε ↦ log (1 - t + t * ρ ε) - t * log (ρ ε)
    G.forestGap K (insert e D) =
        (1 - t) * G.forestGap K D + t * (G.contract e).forestGap K D + 1 / 2 * J ∧ 0 ≤ J := by
  intro y p t ρ J
  have hy (b : E) : 0 ≤ y b := sq_nonneg _
  have h0 : 0 < G.forestSum y D := zero_lt_one.trans_le (G.one_le_forestSum hy D)
  have h1 : 0 < (G.contract e).forestSum y D :=
    zero_lt_one.trans_le ((G.contract e).one_le_forestSum hy D)
  have hp : 0 < p := div_pos h1 h0
  have hyp : 0 ≤ y e * p := mul_nonneg (hy e) hp.le
  have hd : 0 < 1 + y e * p := by linarith
  obtain ⟨ht0, ht1⟩ : 0 ≤ t ∧ t ≤ 1 := odds_mem hyp
  have ha (ε : E → Bool) : 0 < 1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2 :=
    sub_pos.mpr (G.signCorrelation_sq_lt_one K ε D hloop)
  have hρ (ε : E → Bool) : 0 < ρ ε := div_pos (ha ε) hp
  have hfac (ε : E → Bool) :
      1 + y e * (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2) =
        (1 + y e * p) * (1 - t + t * ρ ε) := by
    simp only [t, ρ]
    field_simp
    ring
  have hmix (ε : E → Bool) : 0 < 1 - t + t * ρ ε := by
    refine pos_of_mul_pos_right ?_ hd.le
    rw [← hfac]
    linarith [mul_nonneg (hy e) (ha ε).le]
  constructor
  swap
  · refine le_of_eq_of_le (Weight.expect_const (Weight.uniform (E → Bool)) (0 : ℝ)).symm
      (Weight.expect_mono _ fun ε ↦ sub_nonneg.mpr ?_)
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
      (Set.mem_Ioi.mpr (hρ ε)) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] using h
  have hins : (Weight.uniform (E → Bool)).expect
        (fun ε ↦ log (1 + y e * (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2))) =
      log (1 + y e * p) +
        (Weight.uniform (E → Bool)).expect (fun ε ↦ log (1 - t + t * ρ ε)) := by
    simp_rw [hfac, log_mul hd.ne' (hmix _).ne']
    rw [Weight.expect_add, Weight.expect_const]
  have hcon : (Weight.uniform (E → Bool)).expect
        (fun ε ↦ log (1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2)) =
      log p + (Weight.uniform (E → Bool)).expect (fun ε ↦ log (ρ ε)) := by
    have h (ε : E → Bool) : 1 - G.signCorrelation K ε D (G.src e) (G.dst e) ^ 2 = p * ρ ε :=
      (mul_div_cancel₀ _ hp.ne').symm
    simp_rw [h, log_mul hp.ne' (hρ _).ne']
    rw [Weight.expect_add, Weight.expect_const]
  have hJ : J = (Weight.uniform (E → Bool)).expect (fun ε ↦ log (1 - t + t * ρ ε)) -
      t * (Weight.uniform (E → Bool)).expect (fun ε ↦ log (ρ ε)) := by
    have h : (fun ε ↦ log (1 - t + t * ρ ε) - t * log (ρ ε)) =
        fun ε ↦ log (1 - t + t * ρ ε) + (-t) • log (ρ ε) := by
      funext ε
      rw [smul_eq_mul, neg_mul, sub_eq_add_neg]
    simp only [J]
    rw [h, Weight.expect_add, Weight.expect_smul, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
  have hZ : G.forestSum y (insert e D) = G.forestSum y D * (1 + y e * p) := by
    rw [G.forestSum_insert y D he hloop]
    simp only [p]
    field_simp
  have hZ' : (G.contract e).forestSum y D = G.forestSum y D * p :=
    (mul_div_cancel₀ _ h0.ne').symm
  simp only [forestGap]
  rw [G.average_log_signPartition_insert K D he, G.average_log_signPartition_contract K D hloop,
    hins, hcon, hJ, hZ, hZ', log_mul h0.ne' hd.ne', log_mul h0.ne' hp.ne']
  ring

theorem forestGap_nonneg (D : Finset E) : 0 ≤ G.forestGap K D := by
  induction D using Finset.induction_on generalizing G with
  | empty => rw [forestGap_empty]
  | @insert e D he ih =>
    by_cases h : G.src e = G.dst e
    · rw [G.forestGap_insert_of_loop K he h]
      exact ih G
    obtain ⟨heq, hJ⟩ := G.forestGap_insert K D e he h
    rw [heq]
    have hy (b : E) : 0 ≤ sinh (K b) ^ 2 := sq_nonneg _
    have hp : 0 ≤ (G.contract e).forestSum (fun b ↦ sinh (K b) ^ 2) D /
        G.forestSum (fun b ↦ sinh (K b) ^ 2) D :=
      div_nonneg (zero_le_one.trans ((G.contract e).one_le_forestSum hy D))
        (zero_le_one.trans (G.one_le_forestSum hy D))
    obtain ⟨ht0, ht1⟩ := odds_mem (mul_nonneg (hy e) hp)
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (ih G))
      (mul_nonneg ht0 (ih (G.contract e)))) (mul_nonneg (by norm_num) hJ)

/-- For any finite multigraph, loops and parallel edges allowed, and any real couplings `K`, the
average over independent fair signs of the log of the spin-averaged partition function is at least
half the log of the forest polynomial at `sinh² K`. -/
theorem forest_domination :
    1 / 2 * log (G.forestSum (fun e ↦ sinh (K e) ^ 2) univ) ≤
      (Weight.uniform (E → Bool)).expect fun ε ↦ log (G.signPartition K ε univ) :=
  sub_nonneg.mp (G.forestGap_nonneg K univ)

end StatMech.Network
