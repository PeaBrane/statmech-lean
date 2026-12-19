module

public import StatMech.RandomCurrent.RatesEnergy
public import StatMech.RandomCurrent.FKBridge
import Mathlib.Tactic.Linarith

/-! A finite-volume sufficient criterion for polynomial one-arm decay in dimension three.
The two FK comparisons below retain the finite graphs and laws, so that the inputs to
the final theorem involve single-arm events, infrared and two-arm estimates, and
energy comparisons. No polynomial one-arm or local mixing bound is an input. -/
@[expose] public section
noncomputable section
open Finset Filter Real Topology Classical
namespace StatMech.RandomCurrent.Rates
open Mixing

/-- Finite approximation of the two translated arm events in §6.
The lower bound a is allowed to be the infinite-volume probability minus an error. -/
structure FreePair (a ir far : ℝ) where
  V : Type*
  E : Type*
  [vert : Fintype V]
  [fin : Fintype E]
  [dec : DecidableEq E]
  G : Network V E
  J : E → ℝ
  nonneg : ∀ e, 0 ≤ J e
  W : Finset E
  x : V
  y : V
  U : Set V
  S : Set V
  T : Set V
  T' : Set V
  window : Window G W U S
  hx : x ∈ U
  hy : y ∈ U
  hout : Disjoint U T
  hout' : Disjoint U T'
  left : a ≤ event (isingFK G J nonneg) (hits G x T)
  right : a ≤ event (isingFK G J nonneg) (hits G y T')
  infrared : corr G J (pair x y) ≤ ir
  separate_bound : event (isingFK G J nonneg) (separate G W x y S) ≤ far

attribute [local instance] FreePair.vert FreePair.fin FreePair.dec

/-- Use FK positive association before splitting into a connected pair and two
separate boundary clusters. The connected term can be bounded in the full graph. -/
theorem FreePair.split {a ir far : ℝ} (w : FreePair a ir far) (ha : 0 ≤ a) :
    a ^ 2 ≤ ir + far := by
  let ρ := isingFK w.G w.J w.nonneg
  have hdom : Dominated ρ ρ := fun _ _ ↦ le_rfl
  have h := fk_pair_transfer w.G (activity_nonneg w.nonneg) (show (1 : ℝ) ≤ 2 by norm_num)
    (δ := 0) hdom (fun e _ ↦ by change marginal ρ e - marginal ρ e ≤ 0; simp)
    w.window w.hx w.hy w.hout w.hout'
  have hconn : event ρ (fun A ↦ w.G.Linked (w.W ∩ A) w.x w.y) ≤ ir := by
    refine le_trans ?_ ((fk_linked w.G w.nonneg w.x w.y).trans_le w.infrared)
    unfold event
    apply Weight.expect_mono
    intro A
    by_cases hl : w.G.Linked (w.W ∩ A) w.x w.y
    · have h' := w.G.linked_mono _ (Finset.inter_subset_right (s₂ := A)) hl
      simp [hl, h']
    simp [hl]
    split <;> norm_num
  rw [sq]
  refine (mul_le_mul w.left w.right ha (ha.trans w.left)).trans (h.trans ?_)
  rw [mul_zero, add_zero]
  exact add_le_add hconn w.separate_bound

theorem free_split_of_approx {a ir far : ℝ} (ha : 0 ≤ a)
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (FreePair (max 0 (a - ε)) ir far)) :
    a ^ 2 ≤ ir + far := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ ↦ (max 0 (a - x)) ^ 2) (𝓝[>] 0) (𝓝 (a ^ 2)) := by
    simpa only [sub_zero, max_eq_right ha, id_eq] using
      ((tendsto_const_nhds (x := 0)).max ((tendsto_const_nhds (x := a)).sub ht)).pow 2
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨w⟩ := h ε hε
  exact w.split (le_max_left ..)

/-- Free and plus laws realized by deleting the ghost couplings in the former.
The energy gap is only required on observed edges. -/
structure SpinWindow (outer inner gap size : ℝ) where
  V : Type*
  E : Type*
  [vert : Fintype V]
  [fin : Fintype E]
  [dec : DecidableEq E]
  G : Network V E
  K : E → ℝ
  J : E → ℝ
  hK : ∀ e, 0 ≤ K e
  hJ : ∀ e, 0 ≤ J e
  order : K ≤ J
  W : Finset E
  x : V
  g : V
  U : Set V
  S : Set V
  window : Window G W U S
  inside : x ∈ U
  outside : g ∉ U
  count : (W.card : ℝ) ≤ size
  same : ∀ e ∈ W, K e = J e
  nonneg : 0 ≤ gap
  energy : ∀ e ∈ W, corr G J (pair (G.src e) (G.dst e)) -
    corr G K (pair (G.src e) (G.dst e)) ≤ gap
  plus : outer ≤ corr G J (pair x g)
  free : event (isingFK G K hK) (fun A ↦ hits G x S (W ∩ A)) ≤ inner

attribute [local instance] SpinWindow.vert SpinWindow.fin SpinWindow.dec

/-- The FK domination and edge bounds needed for one-arm transfer follow
from the ferromagnetic coupling order and Edwards–Sokal. -/
def SpinWindow.arm {outer inner gap size : ℝ} (w : SpinWindow outer inner gap size) :
    ArmWindow outer inner gap size where
  V := w.V
  E := w.E
  G := w.G
  μ := isingFK w.G w.K w.hK
  ν := isingFK w.G w.J w.hJ
  W := w.W
  x := w.x
  U := w.U
  S := w.S
  T := {w.g}
  inside := w.inside
  outside := by simpa using w.outside
  window := w.window
  dom := isingFK_dominated w.G w.hK w.hJ w.order
  bound := fun e he ↦ (ising_edge_bound w.G w.hK w.hJ w.order e (w.same e he)
    w.nonneg (w.energy e he)).2.trans (half_le_self w.nonneg)
  count := w.count
  wired := by
    have hh : hits w.G w.x {w.g} = (fun A ↦ w.G.Linked A w.x w.g) := by
      funext A
      simp [hits]
    rw [hh, fk_linked w.G w.hJ]
    exact w.plus
  free := w.free

/-- Conditional three-dimensional endpoint from explicit finite-volume estimates.
Here arm is the free one-arm profile, μ is the plus magnetization, and E L is the
comparison energy at radius 2L. E 0 can be any uniform bound for the few small boxes.
The free and double-current far-pair bounds are separate hypotheses. -/
theorem critical_of_windows {arm μ E : ℕ → ℝ} {P Q K A B C t H : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : 0 < t) (hH : 0 ≤ H) (ha : ∀ n, 0 ≤ arm n) (hm : ∀ n, 0 ≤ μ n)
    (hp : ∀ n s : ℕ, 1 ≤ s → 5 * s ≤ n → ∀ ε : ℝ, 0 < ε →
      Nonempty (FreePair (max 0 (arm n - ε)) (P * (s : ℝ) ^ (-(1 : ℝ)))
        (Q * (s : ℝ) ^ (16 : ℝ) * √(Real.log n / n))))
    (hb : ∀ L r : ℕ, 2 ≤ r → 16 * r ≤ L →
      Nonempty (BulkWindow 3 L r (E L) t K A B C))
    (hs : ∀ n r : ℕ, 4 ≤ n → 1 ≤ r → 2 * r ≤ n →
      Nonempty (SpinWindow (μ (n - 1)) (arm r) (E ((n / 2 - 1) / 2))
        (H * (r : ℝ) ^ (3 : ℝ)))) :
    (∀ c : ℝ, 0 < c → c < 1 / 68 → Decays arm c) ∧
    (∀ c : ℝ, 0 < c → c < 1 / 216 → Decays E c) ∧
    (∀ c : ℝ, 0 < c → c < 1 / 44280 → Decays μ c ∧ Decays (fun n ↦ μ (n - 1)) c) ∧
    Tendsto μ atTop (𝓝 0) := by
  have hfree := fun n s h₁ h₂ ↦ free_split_of_approx (ha n) (hp n s h₁ h₂)
  have hwired : ∀ c : ℝ, 0 < c → c < 1 / 44280 → Decays μ c := by
    intro c hc hc'
    apply three_dimensional (δ := fun n ↦ E ((n / 2 - 1) / 2)) (E := E)
      (C := √(bulkCoeff K A B C) / t) hc hc' hP hQ (by positivity) hH hfree _
      (fun _ _ ↦ le_rfl)
    · intro n r hn hr hrn
      obtain ⟨w⟩ := hs n r hn hr hrn
      exact ⟨w.arm⟩
    · intro L r hr hrL
      obtain ⟨w⟩ := hb L r hr hrL
      have h := w.energy_le hr ht hK hA hB hC
      rw [show 10 * (3 : ℝ) - 4 = 26 by norm_num] at h
      exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c _ hc
    exact free_of_split (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 16)
      (by norm_num) (by norm_num; exact hc) hP hQ hfree
  · intro c _ hc
    exact energy_of_windows (d := 3) le_rfl (by norm_num; exact hc) ht hK hA hB hC hb
  · intro c hc hc'
    exact ⟨hwired c hc hc', (hwired c hc hc').pred hc⟩
  · exact (hwired (1 / 50000) (by norm_num) (by norm_num)).tendsto (by norm_num) hm

end StatMech.RandomCurrent.Rates
