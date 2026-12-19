module

public import StatMech.RandomCurrent.Energy
public import StatMech.RandomCurrent.RatesTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the segment second moment and the current switching bound to the energy estimate
of §8(c). The geometry, infrared estimate, far-pair bound, and edge two-arm input
are quantified explicitly at the scales at which they are used. -/
@[expose] public section
noncomputable section
open Finset Filter Real Topology
namespace StatMech.RandomCurrent.Rates

variable {D t K A B C d : ℝ} {r L : ℕ}

/-- A pointwise lower bound on the profile gives a lower bound on
the second moment of its segment averages. -/
theorem le_segment_mean_square {ι : Type*} {T : Finset ι} (hT : T.Nonempty)
    (hr : 0 < r) (g : ι → ℕ → ℝ) (ht : 0 ≤ t)
    (hg : ∀ z ∈ T, ∀ i < r, t ≤ g z i) :
    t ^ 2 ≤ (∑ z ∈ T, ((∑ i ∈ range r, g z i) / r) ^ 2) / T.card := by
  rw [le_div_iff₀ (by exact_mod_cast card_pos.mpr hT : 0 < (T.card : ℝ)), mul_comm,
    ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz ↦ pow_le_pow_left₀ ht ?_ _
  rw [le_div_iff₀ (by positivity : 0 < (r : ℝ)), mul_comm]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range r) (fun i hi ↦ hg z hz i (mem_range.mp hi)))

/-- The same constants work over the family of finite volumes. K controls
the infrared estimate on a segment, A the far-pair comparison, B the overlap
of windows, and C the mean of the edge two-arm probabilities. -/
structure BulkWindow (d : ℝ) (L r : ℕ) (D t K A B C : ℝ) where
  V : Type*
  E : Type*
  ι : Type*
  [fin : Fintype E]
  [dec : DecidableEq E]
  G : Network V E
  δ : V
  J : E → ℝ
  I : Finset E
  T : Finset ι
  F : Finset E
  W : ι → Finset E
  M : ℕ
  edge : ι → ℕ → E
  nonneg : ∀ e, 0 ≤ J e
  ghost : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ
  interior : ∀ z ∈ T, ∀ i < r, edge z i ∈ I
  coupling : ∀ z ∈ T, ∀ i < r, t ≤ Real.tanh (J (edge z i) / 2)
  comparison : ∀ z ∈ T, ∀ i < r,
    let p := pair (G.src (edge z i)) (G.dst (edge z i))
    D ≤ corr G J p - corr G (mask I J) p
  nonempty : T.Nonempty
  subset : ∀ z ∈ T, W z ⊆ F
  overlap : ∀ e ∈ F, (T.filter fun z ↦ e ∈ W z).card ≤ M
  count : (M : ℝ) ≤ B * (r : ℝ) ^ d
  infrared : ∀ z ∈ T, ∀ i j, i < j → j < r →
    corr G (mask I J) (pair (G.src (edge z i)) (G.src (edge z j))) ≤ K / ↑(j - i)
  far : ∀ z ∈ T, ∀ i j, i < j → j < r →
    splitProb G J I δ (G.src (edge z i)) (G.src (edge z j)) ≤
      A * (r : ℝ) ^ (9 * d - 4) * ∑ e ∈ W z, splitProb G J I δ (G.src e) (G.dst e)
  twoArm : (∑ e ∈ F, splitProb G J I δ (G.src e) (G.dst e)) / T.card ≤
    C * √(Real.log L / L)

attribute [local instance] BulkWindow.fin BulkWindow.dec

theorem BulkWindow.second_moment (w : BulkWindow d L r D t K A B C)
    (hr : 0 < r) (hD : 0 ≤ D) (ht : 0 ≤ t) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    (t * D) ^ 2 ≤ (1 + 2 * K * (1 + Real.log r)) / r +
      (A * (r : ℝ) ^ (9 * d - 4)) *
        (w.M * ∑ e ∈ w.F, splitProb w.G w.J w.I w.δ (w.G.src e) (w.G.dst e)) / w.T.card := by
  let u := fun z i ↦ w.G.src (w.edge z i)
  refine le_trans ?_ (bulk_average_le w.G w.nonneg w.I w.δ w.T w.nonempty u hr
    w.F w.W w.subset w.overlap hK (by positivity) w.infrared w.far)
  refine le_segment_mean_square w.nonempty hr
    (fun z i ↦ ghostProb w.G w.J w.I w.δ (u z i)) (mul_nonneg ht hD) ?_
  intro z hz i hi
  refine le_trans ?_ (edge_energy_le w.G w.δ w.nonneg (w.interior z hz i hi) w.ghost)
  exact mul_le_mul (w.coupling z hz i hi) (w.comparison z hz i hi)
    hD (ht.trans (w.coupling z hz i hi))

private theorem log_bound (hr : 2 ≤ r) (hK : 0 ≤ K) :
    (1 + 2 * K * (1 + Real.log r)) / r ≤
      ((1 + 2 * K) / Real.log 2 + 2 * K) * (Real.log r / r) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log r :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hx := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ (1 + 2 * K) / Real.log 2)
  rw [div_mul_cancel₀ _ h2.ne'] at hx
  linarith

/-- The two contributions to the bound are uniform in L and r. -/
def bulkCoeff (K A B C : ℝ) : ℝ := (1 + 2 * K) / Real.log 2 + 2 * K + A * B * C

theorem BulkWindow.energy_le (w : BulkWindow d L r D t K A B C)
    (hr : 2 ≤ r) (ht : 0 < t) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    D ≤ (√(bulkCoeff K A B C) / t) *
      √(Real.log r / r + (r : ℝ) ^ (10 * d - 4) * √(Real.log L / L)) := by
  by_cases hD : D ≤ 0
  · exact hD.trans (by positivity)
  have hr' : 0 < (r : ℝ) := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have hbig :
      (A * (r : ℝ) ^ (9 * d - 4)) *
        (w.M * ∑ e ∈ w.F, splitProb w.G w.J w.I w.δ (w.G.src e) (w.G.dst e)) / w.T.card ≤
      A * B * C * ((r : ℝ) ^ (10 * d - 4) * √(Real.log L / L)) := by
    rw [mul_div_assoc, mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left w.twoArm (by positivity)) (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right w.count (by positivity)) (by positivity)) ?_
    rw [show 10 * d - 4 = 9 * d - 4 + d by ring, Real.rpow_add hr']
    exact le_of_eq (by ring)
  have hsq := (w.second_moment (by omega) (le_of_not_ge hD) ht.le hK hA).trans
    (add_le_add (log_bound hr hK) hbig)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm D]
  rw [← Real.sqrt_mul (by unfold bulkCoeff; positivity)]
  apply Real.le_sqrt_of_sq_le
  refine hsq.trans ?_
  unfold bulkCoeff
  rw [add_mul _ (A * B * C)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)

/-- Energy decay with the infrared, far-pair and two-arm hypotheses stated on
the finite double-current laws. -/
theorem energy_of_windows {E : ℕ → ℝ} {c : ℝ}
    (hd : 3 ≤ d) (hc : c < 1 / (8 * (10 * d - 3)))
    (ht : 0 < t) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : ∀ L r : ℕ, 2 ≤ r → 16 * r ≤ L →
      Nonempty (BulkWindow d L r (E L) t K A B C)) :
    Decays E c := by
  apply energy hd hc (A := √(bulkCoeff K A B C) / t) (by positivity)
  intro L r hr hrL
  obtain ⟨w⟩ := hw L r hr hrL
  exact w.energy_le hr ht hK hA hB hC

end StatMech.RandomCurrent.Rates
