module

public import StatMech.Ising.Chain.Volume
public import StatMech.Percolation.HeavierKernels.LayerDeletion
public import StatMech.RandomCurrent.Correlation

/-!
# Order gives dense blocks

Removing couplings `D` from the free interval changes the logarithm of the partition sum by at most
the sum of `D (l - i)` times the mean of `σ_i σ_l`, by Jensen's inequality. These means are the
connection probabilities in the free random-cluster measure. If the change is of order `N²` times
the largest value of `D`, then some cluster has positive density with positive probability.
-/

@[expose] public section
noncomputable section
open Classical NNReal Filter Topology Finset
open StatMech.RandomCurrent (Bit spin spinWeight corr pair corr_nonneg corr_pair_eq_spin)
open StatMech.RandomCurrent.Mixing (isingFK event fk_linked)
open StatMech.Excess (level)
open StatMech.Excess.LayerDeletion (layer layer_le_level tsum_layer_mem_Icc)
open StatMech.IsingChain.Volume (pairEnergy_sub)
open StatMech.IsingChain.VolumeEnergy (pairEnergy_eq_ite)
open StatMech.IsingChain.VolumeGriffiths (part avg avg_le_log avg_sum avg_const_mul)
namespace StatMech.IsingChain

variable {J K D : ℕ → ℝ≥0} {N : ℕ}

namespace Order

theorem pairEnergy_eq (K : ℕ → ℝ≥0) (N : ℕ) (σ : Fin N → Bit) :
    pairEnergy K N σ = ∑ e, coupling K N e * (spin (σ e.1) * spin (σ e.2)) := by
  simp only [pairEnergy_eq_ite, Fintype.sum_prod_type, coupling, ite_mul, zero_mul]

theorem partition_eq_part (K : ℕ → ℝ≥0) (N : ℕ) : partition K N 0 = part (pairEnergy K N) := by
  simp [partition, weight, part]

/-- The mean energy of the couplings `D` is a sum of correlations. -/
theorem avg_pairEnergy (K D : ℕ → ℝ≥0) (N : ℕ) : avg (pairEnergy K N) (pairEnergy D N) =
    ∑ e, coupling D N e * corr (line N) (coupling K N) (pair e.1 e.2) := by
  have hw (σ : Fin N → Bit) :
      Real.exp (pairEnergy K N σ) = spinWeight (line N) (coupling K N) σ := by
    rw [pairEnergy_eq]
    rfl
  rw [funext (pairEnergy_eq D N), avg_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [avg_const_mul, corr_pair_eq_spin]
  simp only [avg, part, hw, mul_comm (spinWeight _ _ _)]

/-- Removing couplings lowers the partition sum. -/
theorem log_partition_sub_le (hD : D ≤ K) (N : ℕ) :
    Real.log (partition (K - D) N 0) ≤ Real.log (partition K N 0) := by
  have h := avg_le_log (pairEnergy (K - D) N) (pairEnergy D N)
  have h₁ : (fun σ ↦ pairEnergy (K - D) N σ + pairEnergy D N σ) = pairEnergy K N := by
    funext σ
    rw [pairEnergy_sub hD, add_comm]
  rw [avg_pairEnergy, h₁] at h
  rw [partition_eq_part, partition_eq_part]
  refine sub_nonneg.mp (le_trans ?_ h)
  exact sum_nonneg fun e _ ↦ mul_nonneg (coupling_nonneg D N e)
    (corr_nonneg _ (coupling_nonneg _ N) _)

/-- The loss is at most the sum of the removed couplings times the correlations. -/
theorem log_partition_le (hD : D ≤ K) (N : ℕ) :
    Real.log (partition K N 0) - Real.log (partition (K - D) N 0) ≤
      ∑ e, coupling D N e * corr (line N) (coupling K N) (pair e.1 e.2) := by
  have h := avg_le_log (pairEnergy K N) fun σ ↦ -1 * pairEnergy D N σ
  have h₁ : (fun σ ↦ pairEnergy K N σ + -1 * pairEnergy D N σ) = pairEnergy (K - D) N := by
    funext σ
    rw [pairEnergy_sub hD]
    ring
  rw [avg_const_mul, avg_pairEnergy, h₁] at h
  rw [partition_eq_part, partition_eq_part]
  linarith

/-- The number of connected pairs is at most `t N²` if all clusters have fewer than `t N`
points. -/
theorem sum_linked_le {t : ℝ} (ht : 0 ≤ t) (A : Finset (Fin N × Fin N)) :
    ∑ e : Fin N × Fin N, (if (line N).Linked A e.1 e.2 then (1 : ℝ) else 0) ≤ t * N ^ 2 +
      N ^ 2 * if ∃ x, t * N ≤ {y | (line N).Linked A x y}.ncard then 1 else 0 := by
  have h₁ : ∑ e : Fin N × Fin N, (if (line N).Linked A e.1 e.2 then (1 : ℝ) else 0) =
      ∑ x : Fin N, ({y | (line N).Linked A x y}.ncard : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_boole, Set.ncard_eq_toFinset_card']
    congr 2
    ext y
    simp
  rw [h₁]
  split_ifs with h
  · have h₂ : ∑ x : Fin N, ({y | (line N).Linked A x y}.ncard : ℝ) ≤ ∑ _x : Fin N, (N : ℝ) :=
      sum_le_sum fun x _ ↦ Nat.cast_le.mpr ((Set.ncard_le_card _).trans_eq (by simp))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    have : 0 ≤ t * (N : ℝ) ^ 2 := by positivity
    linarith
  · have h₂ : ∑ x : Fin N, ({y | (line N).Linked A x y}.ncard : ℝ) ≤ ∑ _x : Fin N, t * N :=
      sum_le_sum fun x _ ↦ (not_le.mp fun hx ↦ h ⟨x, hx⟩).le
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    linarith

/-- The sum of the correlations is at most `t N²`, plus `N²` times the probability that some cluster
has at least `t N` points. -/
theorem sum_corr_le (K : ℕ → ℝ≥0) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ e : Fin N × Fin N, corr (line N) (coupling K N) (pair e.1 e.2) ≤ t * N ^ 2 + N ^ 2 *
      event (isingFK (line N) (coupling K N) (coupling_nonneg K N))
        fun A ↦ ∃ x, t * N ≤ {y | (line N).Linked A x y}.ncard := by
  set μ := isingFK (line N) (coupling K N) (coupling_nonneg K N)
  have h₁ (e : Fin N × Fin N) : corr (line N) (coupling K N) (pair e.1 e.2) =
      μ.expect fun A ↦ if (line N).Linked A e.1 e.2 then (1 : ℝ) else 0 :=
    (fk_linked (line N) (coupling_nonneg K N) e.1 e.2).symm
  have hμ : 0 < μ.total⁻¹ := inv_pos.mpr μ.total_pos
  have h₂ : t * N ^ 2 + N ^ 2 * event μ (fun A ↦ ∃ x, t * N ≤
      {y | (line N).Linked A x y}.ncard) = μ.expect fun A ↦ t * N ^ 2 + N ^ 2 *
        if ∃ x, t * N ≤ {y | (line N).Linked A x y}.ncard then (1 : ℝ) else 0 := by
    rw [μ.expect_add, μ.expect_const]
    have := μ.expect_smul ((N : ℝ) ^ 2) fun A ↦
      if ∃ x, t * N ≤ {y | (line N).Linked A x y}.ncard then (1 : ℝ) else 0
    simp only [smul_eq_mul] at this
    rw [this]
    unfold event
    congr!
  rw [h₂]
  simp only [h₁, Weight.expect, smul_eq_mul]
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun A _ ↦ ?_) hμ.le
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_linked_le ht A) (μ.nonneg A)

/-- **One scale.** Let the deficit grow little between `N / 2` and `N`, compared with `N²` times the
`⌈ε N⌉`-th largest coupling, and let the removal of the layer lower the pressure at the rate `m²`,
up to a quarter. Then with probability at least `m² ε / 8` some cluster has at least `m² ε / 8 · N`
points. -/
theorem le_event_large_cluster {β : ℝ≥0} (hβ : 0 < β) {ε m : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {M : ℕ} (hN : 0 < N) (hMN : (N : ℝ) = 2 * M) (hb : 0 < level J ε N)
    (hmono : deficit (β • J - layer J β ε N) M ≤ deficit (β • J - layer J β ε N) N)
    (hdef : deficit (β • J) N - deficit (β • J) M ≤ m ^ 2 / 8 * β * ε * (N ^ 2 * level J ε N))
    (hresp : 3 / 4 * m ^ 2 * total (layer J β ε N) ≤
      pressure (β • J) 0 - pressure (β • J - layer J β ε N) 0) :
    m ^ 2 * ε / 8 ≤ event (isingFK (line N) (coupling (β • J) N) (coupling_nonneg (β • J) N))
      fun A ↦ ∃ x, m ^ 2 * ε / 8 * N ≤ {y | (line N).Linked A x y}.ncard := by
  have hD : layer J β ε N ≤ β • J := StatMech.Excess.LayerDeletion.layer_le β
  set K := β • J
  set η := m ^ 2 * ε / 8 with hη
  set b := level J ε N
  set P := event (isingFK (line N) (coupling K N) (coupling_nonneg K N))
    fun A ↦ ∃ x, η * N ≤ {y | (line N).Linked A x y}.ncard
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.mpr hb
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.mpr hβ
  have h₁ := log_partition_le hD N
  have h₂ := log_partition_sub_le hD M
  have h₃ : ∑ e, coupling (layer J β ε N) N e * corr (line N) (coupling K N) (pair e.1 e.2) ≤
      β * b * (η * N ^ 2 + N ^ 2 * P) := by
    refine (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (?_ : _ ≤ (β * b : ℝ))
      (corr_nonneg _ (coupling_nonneg K N) _)).trans ?_
    · unfold coupling
      split_ifs
      · exact_mod_cast layer_le_level β _
      · positivity
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_corr_le K N (by positivity)) (by positivity)
  have h₄ : 3 / 4 * m ^ 2 * (ε * N * (β * b)) ≤ pressure K 0 - pressure (K - layer J β ε N) 0 :=
    (mul_le_mul_of_nonneg_left (tsum_layer_mem_Icc (J := J) β hε hε' hN).1
      (by positivity)).trans hresp
  have h₅ : (M : ℝ) = N / 2 := by linarith
  unfold deficit at hmono hdef
  rw [h₅] at hmono hdef
  have h₆ := mul_le_mul_of_nonneg_left h₄ (by positivity : (0 : ℝ) ≤ N / 2)
  have h₇ : (β * b * N ^ 2 : ℝ) * (2 * η) ≤ (β * b * N ^ 2) * (η + P) := by
    have h₈ : (β * b * N ^ 2 : ℝ) * (2 * η) = N / 2 * (3 / 4 * m ^ 2 * (ε * N * (β * b))) -
        m ^ 2 / 8 * β * ε * (N ^ 2 * b) := by
      rw [hη]
      ring
    have h₉ : (β * b * N ^ 2 : ℝ) * (η + P) = β * b * (η * N ^ 2 + N ^ 2 * P) := by ring
    rw [h₈, h₉]
    linarith
  have := le_of_mul_le_mul_left h₇ (by positivity)
  linarith

end Order

end StatMech.IsingChain
