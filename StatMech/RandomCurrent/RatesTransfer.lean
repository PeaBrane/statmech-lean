module

public import StatMech.RandomCurrent.Mixing
public import StatMech.RandomCurrent.Rates
import Mathlib.Tactic.Linarith

/-! Direct transfer of the free one-arm estimate through single-edge energy gaps.
The proof tests the one-arm event itself on a smaller window, so the resulting power
is stronger than the one obtained by transferring a pair of arm events. -/
@[expose] public section
noncomputable section
open Filter Topology Real
namespace StatMech.RandomCurrent.Rates
open Mixing

/-- Data for observing a smaller window in a larger finite box. The laws can also be
restrictions of infinite-volume laws. The graph records the original endpoints of the
edges, irrespective of boundary identifications used in the probability weights. -/
structure ArmWindow (outer inner gap size : ℝ) where
  V : Type*
  E : Type*
  [fin : Fintype E]
  [dec : DecidableEq E]
  G : Network V E
  μ : Weight (Finset E)
  ν : Weight (Finset E)
  W : Finset E
  x : V
  U : Set V
  S : Set V
  T : Set V
  inside : x ∈ U
  outside : Disjoint U T
  window : Window G W U S
  dom : Dominated μ ν
  bound : ∀ e ∈ W, marginal ν e - marginal μ e ≤ gap
  count : (W.card : ℝ) ≤ size
  wired : outer ≤ event ν (hits G x T)
  free : event μ (fun A ↦ hits G x S (W ∩ A)) ≤ inner

attribute [local instance] ArmWindow.fin ArmWindow.dec

theorem ArmWindow.transfer {outer inner gap size cap : ℝ}
    (w : ArmWindow outer inner gap size) (hgap : gap ≤ cap) (hcap : 0 ≤ cap) :
    outer ≤ inner + size * cap := by
  have h := one_arm_transfer w.dom w.bound w.window w.inside w.outside
  exact w.wired.trans (h.trans (add_le_add w.free
    ((mul_le_mul_of_nonneg_left hgap (by positivity)).trans
      (mul_le_mul_of_nonneg_right w.count hcap))))

variable {arm μ δ E : ℕ → ℝ} {a d e c K : ℝ}

/-- Uniform local edge estimates transfer to any polynomially sized family of
windows. Here μ n is the plus magnetization at radius n, so the outer arm in a
box of radius n has probability μ (n−1). -/
theorem wired_via_windows (hd : 0 < d) (ha : 0 < a) (he : e ≤ d)
    (hc : 0 < c) (hc' : c < a * e / (d + a)) (hK : 0 ≤ K)
    (harm : ∀ k : ℝ, 0 < k → k < a → Decays arm k)
    (hδ : ∀ u : ℝ, 0 < u → u < e → Decays δ u)
    (hw : ∀ n r : ℕ, 4 ≤ n → 1 ≤ r → 2 * r ≤ n →
      Nonempty (ArmWindow (μ (n - 1)) (arm r) (δ n) (K * (r : ℝ) ^ d))) :
    Decays μ c := by
  have hp : Decays (fun n ↦ μ (n - 1)) c := by
    apply local_transfer_all ha hd he hc hc' harm
    intro u hu hu'
    obtain ⟨D, hD, huD⟩ := hδ u hu hu'
    refine ⟨K * D, by positivity, fun n r hn hr hrn ↦ ?_⟩
    obtain ⟨w⟩ := hw n r hn hr hrn
    have h := w.transfer (huD n (by omega)) (by positivity)
    rw [show K * D * (r : ℝ) ^ d * (n : ℝ) ^ (-u) =
      K * (r : ℝ) ^ d * (D * (n : ℝ) ^ (-u)) by ring]
    exact h
  apply hp.compare hc (show 0 < 1 by decide)
  filter_upwards with n
  exact ⟨n + 1, by omega, by omega, le_rfl⟩

/-- The gap on a central edge of a box of radius n is compared to the origin
gap at radius 2L, where L = ⌊(⌊n/2⌋−1)/2⌋. -/
theorem central_edge (hd : 3 ≤ d) (hc : 0 < c) (hc' : c < 1 / (8 * (10 * d - 3)))
    (hK : 0 ≤ K) (hbulk : ∀ L r : ℕ, 2 ≤ r → 16 * r ≤ L →
      E L ≤ K * √(Real.log r / r + (r : ℝ) ^ (10 * d - 4) * √(Real.log L / L)))
    (hδ : ∀ n : ℕ, 8 ≤ n → δ n ≤ E ((n / 2 - 1) / 2)) :
    Decays δ c := by
  apply (energy hd hc' hK hbulk).compare hc (show 0 < 10 by decide)
  filter_upwards [eventually_ge_atTop 8] with n hn
  exact ⟨(n / 2 - 1) / 2, by omega, by omega, hδ n hn⟩

/-- Three-dimensional critical bound via the free split, bulk estimate and
domain comparison. The explicit window data are needed only at finite scales.
The exponent threshold is (1/68)(1/216)/(3+1/68). -/
theorem three_dimensional {A B C : ℝ} (hc : 0 < c) (hc' : c < 1 / 44280)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hfree : ∀ n s : ℕ, 1 ≤ s → 5 * s ≤ n →
      arm n ^ 2 ≤ A * (s : ℝ) ^ (-(1 : ℝ)) + B * (s : ℝ) ^ (16 : ℝ) * √(Real.log n / n))
    (hbulk : ∀ L r : ℕ, 2 ≤ r → 16 * r ≤ L →
      E L ≤ C * √(Real.log r / r + (r : ℝ) ^ (26 : ℝ) * √(Real.log L / L)))
    (hδ : ∀ n : ℕ, 8 ≤ n → δ n ≤ E ((n / 2 - 1) / 2))
    (hw : ∀ n r : ℕ, 4 ≤ n → 1 ≤ r → 2 * r ≤ n →
      Nonempty (ArmWindow (μ (n - 1)) (arm r) (δ n) (K * (r : ℝ) ^ (3 : ℝ)))) :
    Decays μ c := by
  apply wired_via_windows (a := 1 / 68) (e := 1 / 216) (d := 3)
    (by norm_num) (by norm_num) (by norm_num) hc (by norm_num; exact hc') hK _ _ hw
  · intro k _ hk
    exact free_of_split (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 16)
      (by norm_num) (by norm_num; exact hk) hA hB hfree
  · intro u hu hu'
    apply central_edge (d := 3) le_rfl hu (by norm_num; exact hu') hC _ hδ
    rw [show 10 * (3 : ℝ) - 4 = 26 by norm_num]
    exact hbulk

end StatMech.RandomCurrent.Rates
