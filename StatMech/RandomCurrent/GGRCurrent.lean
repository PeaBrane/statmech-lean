module

public import StatMech.RandomCurrent.ExplorationBox
public import StatMech.RandomCurrent.Environment
public import StatMech.RandomCurrent.Separation

/-! Transfer the fixed-environment estimate to double currents on a subgraph.
An interior edge is either surely open or has the common even-even law. Exterior
edges are suppressed only in the connectivity test, leaving their law unchanged. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace StatMech.RandomCurrent.GGR

variable {V E : Type*} [DecidableEq E] (G : Network V E) (M : Finset E)

/-- Keep the original edge type and turn all edges outside the window into loops. -/
def window : Network V E where
  src := G.src
  dst e := if e ∈ M then G.dst e else G.src e

variable [Fintype E]

theorem window_linked (b : E → Bool) (x y : V) :
    (window G M).Linked (bonds univ b) x y ↔ G.Linked (bonds M b) x y := by
  constructor
  · apply (window G M).eq_of_compatible (bonds univ b) (σ := G.block (bonds M b))
    intro e he
    by_cases hm : e ∈ M
    · simp only [window, ite_eq_left hm]
      exact G.edge_linked _ (mem_filter.mpr ⟨hm, (mem_filter.mp he).2⟩)
    simp [window, hm]
  · apply G.eq_of_compatible (bonds M b) (σ := (window G M).block (bonds univ b))
    intro e he
    have hs := (window G M).edge_linked (bonds univ b) (e := e)
      (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)
    simpa only [Network.Linked, window, ite_eq_left (mem_filter.mp he).1] using hs

variable (D : Finset V) (ρ : E → Set.Icc (0 : ℝ) 1) (p : Set.Icc (0 : ℝ) 1)

private theorem closed_prob_ne_one {b : E → Bool} {e : E}
    (hb : 0 < (Weight.product fun f ↦ Weight.bernoulli (ρ f)).prob b)
    (hclosed : b e ≠ true) : (ρ e).val ≠ 1 := by
  intro h
  rw [Weight.product_prob] at hb
  apply hb.ne'
  exact prod_eq_zero (mem_univ e) (by simp [Weight.prob, Weight.bernoulli, hclosed, h])

/-- Surely open bonds cannot themselves be two-arm edges. The remaining
bonds have the common density required by the fixed-environment lemma. -/
theorem expect_twoArm_window_le (hρ : ∀ e ∈ M, ρ e = p ∨ (ρ e).val = 1) :
    (Weight.product fun f ↦ Weight.bernoulli (ρ f)).expect
      (fun b ↦ ((twoArm G M D (bonds M b)).card : ℝ)) ≤
    (Weight.product fun f ↦ Weight.bernoulli (ρ f)).expect
      (fun b ↦ ((twoArm (window G M) (M.filter fun e ↦ ρ e = p) D (bonds univ b)).card : ℝ)) := by
  let μ := Weight.product fun f ↦ Weight.bernoulli (ρ f)
  rw [Weight.expect_prob, Weight.expect_prob]
  apply sum_le_sum
  intro b _
  rcases (show (0 : ℝ) ≤ μ.prob b from μ.prob_nonneg b).eq_or_lt with hz | hz
  · change μ.prob b * _ ≤ μ.prob b * _
    rw [← hz, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hz.le
  intro e he
  obtain ⟨hm, hc, hx, hy, hn⟩ := (mem_twoArm G M D _).mp he
  have hb : b e ≠ true := fun ht ↦ hc (mem_filter.mpr ⟨hm, ht⟩)
  have hp := (hρ e hm).resolve_right (closed_prob_ne_one ρ hz hb)
  have hs : (window G M).src e = G.src e := rfl
  have ht : (window G M).dst e = G.dst e := by simp [window, hm]
  rw [mem_twoArm, hs, ht]
  simp only [window_linked]
  exact ⟨mem_filter.mpr ⟨hm, hp⟩, fun he ↦ hb (mem_filter.mp he).2, hx, hy, hn⟩

variable {M D} {J : E → ℝ} {I : Finset E} {S : Finset V} {β L : ℝ} {d : ℕ}
  (hM : M ⊆ I) (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S)
  (hβ : 0 < β) (hu : ∀ e ∈ M, J e = β) (hd : 0 < d) (hL : 1 ≤ L)
  (hm : (M.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
  (hn : (D.card : ℝ) ≤ 2 * d * L ^ (d - 1))

include hS hd hL hm hv hn in
/-- Box bound allowing any exterior law of independent bits and arbitrary
forced-open edges in the box. -/
theorem twoArm_window_le_box (hρ : ∀ e ∈ M, ρ e = p ∨ (ρ e).val = 1) (hp : 0 < p.val) :
    (Weight.product fun f ↦ Weight.bernoulli (ρ f)).expect
      (fun b ↦ ((twoArm G M D (bonds M b)).card : ℝ)) ≤ 1 / p.val * edgeBound d L := by
  refine (expect_twoArm_window_le G M D ρ p hρ).trans ?_
  refine expect_twoArm_boundary_le _ _ _ p _ ?_ S ?_ hp hd hL ?_ hv hn
  · intro e he
    exact congrArg Weight.bernoulli (mem_filter.mp he).2
  · intro e he
    have heM := (mem_filter.mp he).1
    simpa only [window, ite_eq_left heM] using hS e heM
  · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hm

include hM hS hβ hu hd hL hm hv hn in
theorem environment_twoArm_le_box (q r : E → Bit) :
    (environment J I q r).expect (fun b ↦ ((twoArm G M D (bonds M b)).card : ℝ)) ≤
      1 / tanh β ^ 2 * edgeBound d L := by
  let ρ (e : E) := openProb (J e) (decide (e ∈ I)) (q e) (r e)
  rw [← openProb_even]
  refine twoArm_window_le_box G ρ (openProb β true 0 0) hS hd hL hm hv hn ?_
    (openProb_pos hβ _ _)
  intro e he
  simp only [ρ, decide_eq_true (hM he), hu e he]
  by_cases h : q e = 0 ∧ r e = 0
  · exact Or.inl (by rw [h.1, h.2])
  exact Or.inr (openProb_odd _ _ (not_and_or.mp h))

include hM hS hβ hu hd hL hm hv hn in
/-- Uniform two-arm bound for arbitrary source sectors, including sectors
of zero weight. The couplings need be constant only on the window. -/
theorem sector_twoArm_le_box (a c : (V → Bit) → Bit) (hJ : ∀ e, 0 ≤ J e) :
    (∑ b, sector G J I a c b * ((twoArm G M D (bonds M b)).card : ℝ)) ≤
      (Z G (mask I J) a * Z G J c) * (1 / tanh β ^ 2 * edgeBound d L) := by
  rw [← sum_sector G J I a c, sum_mul]
  refine sector_le_of_environment_le G I a c hJ
    (g := fun _ ↦ 1 / tanh β ^ 2 * edgeBound d L) ?_
  intro q r _ _
  rw [Weight.expect_prob _ (fun _ ↦ 1 / tanh β ^ 2 * edgeBound d L),
    ← sum_mul, Weight.sum_prob, one_mul]
  exact environment_twoArm_le_box G hM hS hβ hu hd hL hm hv hn q r

/-- Double-current two-arm lemma of §7, for any pair of source sectors of
positive weight. The smaller box uses its own deterministic boundary. No
conditioning on the random set of occupied ghost edges is necessary. -/
theorem sum_sector_split_le_box (a c : (V → Bit) → Bit) {δ : V}
    (hJ : ∀ e, 0 ≤ J e) (hM : M ⊆ I)
    (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S) (hδ : δ ∉ S)
    (hD : ∀ e, e ∉ M → J e ≠ 0 → (G.src e ∈ S → G.src e ∈ D) ∧ (G.dst e ∈ S → G.dst e ∈ D))
    (hβ : 0 < β) (hu : ∀ e ∈ M, J e = β) (hd : 0 < d) (hL : 1 ≤ L)
    (hm : (M.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
    (hn : (D.card : ℝ) ≤ 2 * d * L ^ (d - 1)) (hZ : 0 < Z G (mask I J) a * Z G J c) :
    (∑ e ∈ M, ∑ b, if G.Linked (bonds univ b) (G.src e) δ ∧
      G.Linked (bonds univ b) (G.dst e) δ ∧ ¬G.Linked (bonds I b) (G.src e) (G.dst e)
      then sector G J I a c b / (Z G (mask I J) a * Z G J c) else 0) ≤
      1 / tanh β ^ 2 * edgeBound d L := by
  rw [sum_comm]
  calc
    _ ≤ ∑ b, sector G J I a c b / (Z G (mask I J) a * Z G J c) *
        ((twoArm G M D (bonds M b)).card : ℝ) := by
      refine sum_le_sum fun b _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      by_cases h : sector G J I a c b = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
        (div_nonneg (sector_nonneg G hJ I a c b) hZ.le)
      intro e he
      obtain ⟨he, hx, hy, hn⟩ := mem_filter.mp he
      exact mem_twoArm_of_split G hM hS hδ hD (sector_supported G h) he hx hy hn
    _ ≤ _ := by
      conv_lhs => simp only [div_mul_eq_mul_div, ← sum_div]
      rw [div_le_iff₀ hZ, mul_comm _ (Z G (mask I J) a * Z G J c)]
      exact sector_twoArm_le_box G hM hS hβ hu hd hL hm hv hn a c hJ

/-- The sourceless estimate in the form needed by the bulk average. -/
theorem sum_splitProb_le_box {δ : V} (hJ : ∀ e, 0 ≤ J e) (hM : M ⊆ I)
    (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S) (hδ : δ ∉ S)
    (hD : ∀ e, e ∉ M → J e ≠ 0 → (G.src e ∈ S → G.src e ∈ D) ∧ (G.dst e ∈ S → G.dst e ∈ D))
    (hβ : 0 < β) (hu : ∀ e ∈ M, J e = β) (hd : 0 < d) (hL : 1 ≤ L)
    (hm : (M.card : ℝ) ≤ d * L ^ d) (hv : (S.card : ℝ) ≤ L ^ d)
    (hn : (D.card : ℝ) ≤ 2 * d * L ^ (d - 1)) :
    (∑ e ∈ M, splitProb G J I δ (G.src e) (G.dst e)) ≤ 1 / tanh β ^ 2 * edgeBound d L :=
  sum_sector_split_le_box G 0 0 hJ hM hS hδ hD hβ hu hd hL hm hv hn (norm_pos G hJ I)

end StatMech.RandomCurrent.GGR
