module

public import StatMech.Ising.Chain.VolumeEnergy
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FunProp

/-!
# Volume dependence of the magnetization

With plus spins outside, the mean of a spin does not increase when the interval grows. So the
magnetization is a limit, and it is a lower bound for the mean of every spin in every interval. It
is nondecreasing in the field and in the couplings and right-continuous in the field.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.RandomCurrent (Bit spin)
open StatMech.IsingChain.VolumeGriffiths StatMech.IsingChain.VolumeEnergy
namespace StatMech.IsingChain

variable {J K D : ℕ → ℝ≥0}

namespace Volume

theorem summable_smul (hJ : Summable J) (b : ℝ≥0) : Summable (b • J) := hJ.const_smul b

theorem log_weight_eq {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) (σ : Fin N → Bit) :
    β * energy J N σ = full (β.toNNReal • J) N (plusField (β.toNNReal • J) N 0) σ := by
  have h₁ (f : ℕ → ℝ) : ∑' k, β * f k = β * ∑' k, f k := tsum_mul_left
  simp only [energy, full, pairEnergy, plusField, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul,
    Real.coe_toNNReal β hβ, h₁, mul_add, mul_sum, zero_add, mul_assoc, add_mul]

/-- The mean of the spin at the point `x` of `{0, …, N - 1}` with plus spins outside. -/
def site (K : ℕ → ℝ≥0) (h : ℝ) (N x : ℕ) : ℝ :=
  if hx : x < N then mean K N (plusField K N h) fun σ ↦ spin (σ ⟨x, hx⟩) else 0

theorem site_eq (K : ℕ → ℝ≥0) (h : ℝ) {N : ℕ} (i : Fin N) :
    mean K N (plusField K N h) (fun σ ↦ spin (σ i)) = site K h N i := by
  rw [site, dite_eq_left i.2]

theorem middle_eq (K : ℕ → ℝ≥0) (h : ℝ) (n : ℕ) :
    mean K (2 * n + 1) (plusField K (2 * n + 1) h) (fun σ ↦ spin (σ ⟨n, by omega⟩)) =
      site K h (2 * n + 1) n := site_eq K h ⟨n, by omega⟩

theorem magnetization_eq (K : ℕ → ℝ≥0) (h : ℝ) :
    magnetization K h = ⨅ n : ℕ, site K h (2 * n + 1) n := by
  simp only [magnetization, middle_eq]

theorem site_add_le (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) {N x : ℕ} (hx : x < N) (a b : ℕ) :
    site K h (N + a + b) (x + a) ≤ site K h N x := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ a ih =>
      refine le_trans ?_ ih
      have h₁ := mean_succ_le hK hh (⟨x + a, by omega⟩ : Fin (N + a))
      rwa [site_eq, site_eq] at h₁
  | succ b ih =>
    refine le_trans ?_ ih
    have h₁ := mean_castSucc_le hK hh (⟨x + a, by omega⟩ : Fin (N + a + b))
    rwa [site_eq, site_eq] at h₁

/-- The mean of a spin does not increase when the interval grows on both sides. -/
theorem site_anti (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) {N x N' x' : ℕ} (hx : x < N)
    (h₁ : x ≤ x') (h₂ : N - x ≤ N' - x') : site K h N' x' ≤ site K h N x := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show N + a ≤ N' by omega)
  exact site_add_le hK hh hx a b

theorem site_nonneg (K : ℕ → ℝ≥0) {h : ℝ} (hh : 0 ≤ h) (N x : ℕ) : 0 ≤ site K h N x := by
  unfold site
  split_ifs
  · exact avg_nonneg (full_mem K (plusField_nonneg K hh)) (mem_spin _)
  · exact le_rfl

theorem site_le_one (K : ℕ → ℝ≥0) (h : ℝ) (N x : ℕ) : site K h N x ≤ 1 := by
  unfold site
  split_ifs
  · exact avg_spin_le_one _ _
  · exact zero_le_one

theorem bddBelow_site (K : ℕ → ℝ≥0) {h : ℝ} (hh : 0 ≤ h) :
    BddBelow (Set.range fun n : ℕ ↦ site K h (2 * n + 1) n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact site_nonneg K hh _ _⟩

theorem magnetization_le_site (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) {N x : ℕ} (hx : x < N) :
    magnetization K h ≤ site K h N x := by
  rw [magnetization_eq]
  exact (ciInf_le (bddBelow_site K hh) N).trans (site_anti hK hh hx hx.le (by omega))

theorem site_mono_field (K : ℕ → ℝ≥0) {h h' : ℝ} (hh : 0 ≤ h) (h₁ : h ≤ h') (N x : ℕ) :
    site K h N x ≤ site K h' N x := by
  unfold site
  split_ifs with hx
  · refine (avg_mono (full_mem K (plusField_nonneg K hh))
      (field_mem (g := fun _ ↦ h' - h) fun _ ↦ sub_nonneg.mpr h₁) (mem_spin _)).trans_eq ?_
    rw [mean_eq]
    congr 1
    funext σ
    simp only [full, add_assoc, ← sum_add_distrib, ← add_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    unfold plusField
    ring
  · exact le_rfl

theorem plusField_mono (hK : Summable K) (hD : D ≤ K) (N : ℕ) (h : ℝ) (i : Fin N) :
    plusField D N h i ≤ plusField K N h i := by
  have hs : Summable D := NNReal.summable_of_le hD hK
  exact add_le_add le_rfl (add_le_add
    ((summable_shift hs _).tsum_le_tsum (fun k ↦ NNReal.coe_le_coe.mpr (hD _))
      (summable_shift hK _))
    ((summable_shift hs _).tsum_le_tsum (fun k ↦ NNReal.coe_le_coe.mpr (hD _))
      (summable_shift hK _)))

theorem pairEnergy_sub (hD : D ≤ K) (N : ℕ) (σ : Fin N → Bit) :
    pairEnergy K N σ = pairEnergy D N σ + pairEnergy (K - D) N σ := by
  simp only [pairEnergy, ← sum_add_distrib, ← add_mul, Pi.sub_apply, NNReal.coe_sub (hD _),
    add_sub_cancel]

/-- The energy with the couplings `K` is the one with the smaller couplings `D` plus a positive
function of the spins. -/
theorem full_eq_add (hD : D ≤ K) (N : ℕ) (h : ℝ) :
    full K N (plusField K N h) = fun σ ↦ full D N (plusField D N h) σ +
      (pairEnergy (K - D) N σ + ∑ i, (plusField K N h i - plusField D N h i) * spin (σ i)) := by
  funext σ
  simp only [full, pairEnergy_sub hD, sub_mul, sum_sub_distrib]
  ring

theorem site_mono (hK : Summable K) (hD : D ≤ K) {h : ℝ} (hh : 0 ≤ h) (N x : ℕ) :
    site D h N x ≤ site K h N x := by
  unfold site
  split_ifs with hx
  · rw [mean_eq K, full_eq_add hD]
    exact avg_mono (full_mem D (plusField_nonneg D hh)) (mem_add (pairEnergy_mem _ N)
      (field_mem fun i ↦ sub_nonneg.mpr (plusField_mono hK hD N h i))) (mem_spin _)
  · exact le_rfl

theorem continuous_site (K : ℕ → ℝ≥0) (N x : ℕ) : Continuous fun h ↦ site K h N x := by
  unfold site
  split_ifs with hx
  · simp only [mean, partition, weight, plusField]
    refine Continuous.div (by fun_prop) (by fun_prop) fun h ↦ ?_
    exact (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'
  · exact continuous_const

theorem continuous_plusMean (J : ℕ → ℝ≥0) (n : ℕ) : Continuous fun β ↦ plusMean J β n := by
  unfold plusMean
  refine Continuous.div (by fun_prop) (by fun_prop) fun h ↦ ?_
  exact (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'

end Volume

open Volume

/-- The mean of the middle spin at inverse temperature `β` is the one for the couplings `β J`. -/
theorem plusMean_eq {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    plusMean J β n = mean (β.toNNReal • J) (2 * n + 1) (plusField (β.toNNReal • J) (2 * n + 1) 0)
      fun σ ↦ spin (σ ⟨n, by omega⟩) := by
  simp only [plusMean, log_weight_eq hβ]
  rfl

/-- The spontaneous magnetization is the magnetization without a field for the couplings `β J`. -/
theorem spontaneous_eq {β : ℝ} (hβ : 0 ≤ β) :
    spontaneous J β = magnetization (β.toNNReal • J) 0 :=
  iInf_congr fun n ↦ plusMean_eq hβ n

/-- The mean of a spin at distance at least `n` from both ends is at most the one in the middle of
an interval with `2 n + 1` points. -/
theorem mean_le_middle (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) {N n : ℕ} (i : Fin N) (hi : n ≤ i)
    (hi' : i + n < N) : mean K N (plusField K N h) (fun σ ↦ spin (σ i)) ≤
      mean K (2 * n + 1) (plusField K (2 * n + 1) h) fun σ ↦ spin (σ ⟨n, by omega⟩) := by
  rw [site_eq, middle_eq]
  exact site_anti hK hh (by omega) hi (by omega)

/-- The magnetization is at most the mean of any spin in any interval with plus spins outside. -/
theorem magnetization_le_mean (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) {N : ℕ} (i : Fin N) :
    magnetization K h ≤ mean K N (plusField K N h) fun σ ↦ spin (σ i) := by
  rw [site_eq]
  exact magnetization_le_site hK hh i.2

/-- The mean of the middle spin converges to the magnetization. -/
theorem tendsto_magnetization (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ ↦ mean K (2 * n + 1) (plusField K (2 * n + 1) h)
      fun σ ↦ spin (σ ⟨n, by omega⟩)) atTop (𝓝 (magnetization K h)) := by
  simp only [middle_eq, magnetization_eq]
  refine tendsto_atTop_ciInf (fun m n hmn ↦ ?_) (bddBelow_site K hh)
  exact site_anti hK hh (by omega) hmn (by omega)

/-- The magnetization in a field `h ≥ 0` lies between `0` and `1`. -/
theorem magnetization_mem (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    magnetization K h ∈ Set.Icc 0 1 := by
  refine ⟨?_, (magnetization_le_site hK hh one_pos).trans (site_le_one K h _ _)⟩
  rw [magnetization_eq]
  exact le_ciInf fun n ↦ site_nonneg K hh _ _

/-- The magnetization is nondecreasing in the field `h ≥ 0`. -/
theorem magnetization_monotoneOn (hK : Summable K) :
    MonotoneOn (magnetization K) (Set.Ici 0) := by
  intro h hh h' _ h₁
  rw [magnetization_eq K h']
  exact le_ciInf fun n ↦ (magnetization_le_site hK hh (by omega)).trans
    (site_mono_field K hh h₁ _ _)

/-- The magnetization does not decrease when the couplings increase. -/
theorem magnetization_mono (hK : Summable K) (hD : D ≤ K) {h : ℝ} (hh : 0 ≤ h) :
    magnetization D h ≤ magnetization K h := by
  rw [magnetization_eq K]
  exact le_ciInf fun n ↦ (magnetization_le_site (NNReal.summable_of_le hD hK) hh (by omega)).trans
    (site_mono hK hD hh _ _)

/-- The magnetization is right-continuous in the field, as a nondecreasing infimum of continuous
functions. -/
theorem continuousWithinAt_magnetization (hK : Summable K) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousWithinAt (magnetization K) (Set.Ici h) h := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb.trans_le (magnetization_monotoneOn hK hh (hh.trans ht) ht)
  · rw [magnetization_eq] at hb
    obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [self_mem_nhdsWithin,
      (continuous_site K (2 * n + 1) n).continuousWithinAt.eventually (gt_mem_nhds hn)]
      with t ht h₁
    exact (magnetization_le_site hK (hh.trans ht) (by omega)).trans_lt h₁

/-- The mean of the middle spin converges to the spontaneous magnetization. -/
theorem tendsto_plusMean (hJ : Summable J) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (plusMean J β) atTop (𝓝 (spontaneous J β)) := by
  rw [spontaneous_eq hβ]
  exact (tendsto_magnetization (summable_smul hJ _) le_rfl).congr fun n ↦ (plusMean_eq hβ n).symm

/-- If the spontaneous magnetization vanishes at a positive critical point, then it is continuous
there. -/
theorem continuousAt_spontaneous_critical (hJ : Summable J) (hc : 0 < critical J)
    (h : spontaneous J (critical J) = 0) : ContinuousAt (spontaneous J) (critical J) := by
  have h₀ {β : ℝ} (hβ : 0 < β) : 0 ≤ spontaneous J β := by
    rw [spontaneous_eq hβ.le]
    exact (magnetization_mem (summable_smul hJ _) le_rfl).1
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [h] at hb
    filter_upwards [lt_mem_nhds hc] with β hβ
    exact hb.trans_le (h₀ hβ)
  · obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [lt_mem_nhds hc,
      (continuous_plusMean J n).continuousAt.eventually (gt_mem_nhds hn)] with β hβ h₁
    refine lt_of_le_of_lt ?_ h₁
    rw [spontaneous_eq hβ.le, plusMean_eq hβ.le]
    exact magnetization_le_mean (summable_smul hJ _) le_rfl _

end StatMech.IsingChain
