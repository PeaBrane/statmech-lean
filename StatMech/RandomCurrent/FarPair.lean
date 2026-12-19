module

public import StatMech.RandomCurrent.Bulk
public import StatMech.RandomCurrent.Environment
import Mathlib.Tactic.Ring

/-! A qualitative far-pair bound for double currents.

Moving the first endpoint one edge towards the second costs at most a single insertion.
The resulting constant grows exponentially in the length of the walk. This version is
useful when sending the volume to infinity at a fixed separation. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)
variable {J : E → ℝ} {I : Finset E}

/-- Insertion tolerance for normalized sourceless currents, for any event. -/
theorem law_forceOpen_le (hJ : ∀ e, 0 ≤ J e) {s : Finset E} (hs : s ⊆ I)
    (A : (E → Bool) → Prop) :
    (∏ e ∈ s, Real.tanh (J e) ^ 2) *
      (∑ b, if A (forceOpen s b) then law G J I b else 0) ≤
      ∑ b, if A b then law G J I b else 0 := by
  have h := sector_forceOpen_le G 0 0 hJ hs (fun b ↦ if A b then 1 else 0)
    (fun _ ↦ ite_nonneg zero_le_one le_rfl)
  simp only [mul_ite, mul_one, mul_zero] at h
  have hq (P : Prop) (b : E → Bool) :
      (if P then law G J I b else 0) =
      (if P then sector G J I 0 0 b else 0) / (Z G (mask I J) 0 * Z G J 0) := by
    split <;> simp [law]
  simp only [hq, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_pos G hJ I).le

/-- The inner clusters of `x` and `y` are distinct and both reach the ghost. -/
def Split (I : Finset E) (δ x y : V) (b : E → Bool) : Prop :=
  G.Linked (bonds univ b) x δ ∧ G.Linked (bonds univ b) y δ ∧ ¬ G.Linked (bonds I b) x y

theorem splitProb_eq_sum (J : E → ℝ) (I : Finset E) (δ x y : V) :
    splitProb G J I δ x y = ∑ b, if Split G I δ x y b then law G J I b else 0 := by
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases h : Split G I δ x y b
  · rw [ite_eq_left h, ite_eq_left (show _ ∧ _ ∧ _ from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (_ ∧ _ ∧ _) from h)]

variable {e : E} {x y z δ : V} {b : E → Bool}

/-- If the next vertex is already in the target cluster, the edge witnesses the split.
Otherwise opening that edge leaves the target cluster unchanged. -/
theorem split_step
    (hxy : G.src e = x ∧ G.dst e = y ∨ G.src e = y ∧ G.dst e = x)
    (h : Split G I δ x z b) :
    Split G I δ x y b ∨ Split G I δ y z (forceOpen {e} b) := by
  obtain ⟨hx, hz, hxz⟩ := h
  by_cases hyz : G.Linked (bonds I b) y z
  · have hsub : bonds I b ⊆ bonds univ b :=
      fun f hf ↦ mem_filter.mpr ⟨mem_univ f, (mem_filter.mp hf).2⟩
    exact Or.inl ⟨hx, Eq.trans (G.linked_mono _ hsub hyz) hz,
      fun h ↦ hxz (Eq.trans h hyz)⟩
  right
  have hsub : bonds univ b ⊆ bonds univ (forceOpen {e} b) := by
    intro f hf
    have hb : b f = true := (mem_filter.mp hf).2
    simp [bonds, forceOpen, hb]
  have he' : G.Linked (bonds univ (forceOpen {e} b)) y x := by
    have h := G.edge_linked (bonds univ (forceOpen {e} b)) (e := e) (by simp [bonds, forceOpen])
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Eq.symm h
    · exact h
  refine ⟨Eq.trans he' (G.linked_mono _ hsub hx), G.linked_mono _ hsub hz, ?_⟩
  let σ := fun v ↦ G.Linked (bonds I b) v z
  have hσ : G.Compatible (bonds I (forceOpen {e} b)) σ := by
    intro f hf
    by_cases hf' : f = e
    · subst f
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [σ, hxz, hyz]
    · have hold : f ∈ bonds I b := by simpa [bonds, forceOpen, hf'] using hf
      exact congrArg (· = G.block (bonds I b) z) (G.edge_linked _ hold)
  intro hnew
  exact hyz ((G.eq_of_compatible _ hσ hnew).mpr rfl)

/-- A one-edge recurrence for the probability of a split. -/
theorem splitProb_step_le (hJ : ∀ e, 0 ≤ J e) (δ : V) (he : e ∈ I)
    (hxy : G.src e = x ∧ G.dst e = y ∨ G.src e = y ∧ G.dst e = x) (z : V)
    {c : ℝ} (hc : 0 ≤ c) (hcost : 1 ≤ c * Real.tanh (J e) ^ 2) :
    splitProb G J I δ x z ≤ splitProb G J I δ x y + c * splitProb G J I δ y z := by
  let q (b : E → Bool) := if Split G I δ y z (forceOpen {e} b) then law G J I b else 0
  have hq (b) : 0 ≤ q b := ite_nonneg (law_nonneg G hJ I b) le_rfl
  have h := law_forceOpen_le G hJ (singleton_subset_iff.mpr he) (Split G I δ y z)
  rw [prod_singleton] at h
  simp only [splitProb_eq_sum]
  calc
    _ ≤ (∑ b, if Split G I δ x y b then law G J I b else 0) + ∑ b, q b := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun b _ ↦ ?_
      have hnn : 0 ≤ if Split G I δ x y b then law G J I b else 0 :=
        ite_nonneg (law_nonneg G hJ I b) le_rfl
      split
      · next hxz =>
        rcases split_step G hxy hxz with h₁ | h₂
        · rw [ite_eq_left h₁]
          exact le_add_of_nonneg_right (hq _)
        · unfold q
          rw [ite_eq_left h₂]
          exact le_add_of_nonneg_left hnn
      · exact add_nonneg hnn (hq b)
    _ ≤ _ := by
      refine add_le_add_right ?_ _
      calc
        _ ≤ c * Real.tanh (J e) ^ 2 * ∑ b, q b :=
          le_mul_of_one_le_left (sum_nonneg fun b _ ↦ hq b) hcost
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hc

/-- Compare any pair on a walk with the sum over the surrounding inner edges.
The walk is allowed to repeat vertices and edges. -/
theorem splitProb_walk_le (hJ : ∀ e, 0 ≤ J e) (δ : V) {W : Finset E} (hW : W ⊆ I)
    (u : ℕ → V) {r : ℕ} (hstep : ∀ k, k + 1 < r → ∃ e ∈ W,
      G.src e = u k ∧ G.dst e = u (k + 1) ∨ G.src e = u (k + 1) ∧ G.dst e = u k)
    {c : ℝ} (hc : 0 ≤ c) (hcost : ∀ e ∈ W, 1 ≤ c * Real.tanh (J e) ^ 2)
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) :
    splitProb G J I δ (u i) (u j) ≤
      (1 + c) ^ r * ∑ e ∈ W, splitProb G J I δ (G.src e) (G.dst e) := by
  let p (e : E) := splitProb G J I δ (G.src e) (G.dst e)
  let S := ∑ e ∈ W, p e
  have hp (e : E) (_ : e ∈ W) : 0 ≤ p e := splitProb_nonneg G hJ I δ _ _
  have hS : 0 ≤ S := sum_nonneg hp
  have hc' : 1 ≤ 1 + c := le_add_of_nonneg_right hc
  suffices splitProb G J I δ (u j) (u i) ≤ (1 + c) ^ j * S by
    rw [splitProb_symm]
    exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc' hj.le) hS)
  induction j, hij using Nat.le_induction with
  | base =>
    rw [splitProb_self]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hc') _) hS
  | succ k _ ih =>
    obtain ⟨e, he, hxy⟩ := hstep k hj
    have hedge : splitProb G J I δ (u (k + 1)) (u k) ≤ (1 + c) ^ k * S := by
      have hm : splitProb G J I δ (u (k + 1)) (u k) = p e := by
        rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [splitProb_symm]
          simp only [p, h₁, h₂]
        · simp only [p, h₁, h₂]
      rw [hm]
      exact (single_le_sum hp he).trans (le_mul_of_one_le_left hS (one_le_pow₀ hc'))
    have h := splitProb_step_le G hJ δ (hW he) (Or.symm hxy) (u i) hc (hcost e he)
    refine h.trans ((add_le_add hedge (mul_le_mul_of_nonneg_left (ih (by omega)) hc)).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- For fixed length the bulk estimate only needs a bounded cost of one-edge insertion.
In particular the far-pair input of `bulk_average_le` follows from a walk in each window. -/
theorem bulk_average_of_walk (hJ : ∀ e, 0 ≤ J e) (I : Finset E) (δ : V) {ι : Type*}
    (T : Finset ι) (hT : T.Nonempty) (u : ι → ℕ → V) {r : ℕ} (hr : 0 < r)
    (F : Finset E) (W : ι → Finset E) (hW : ∀ z ∈ T, W z ⊆ F)
    {M : ℕ} (hM : ∀ e ∈ F, (T.filter fun z ↦ e ∈ W z).card ≤ M)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hir : ∀ z ∈ T, ∀ i j, i < j → j < r →
      corr G (mask I J) (pair (u z i) (u z j)) ≤ K / ↑(j - i))
    (hF : F ⊆ I) (hcost : ∀ e ∈ F, 1 ≤ c * Real.tanh (J e) ^ 2)
    (hstep : ∀ z ∈ T, ∀ k, k + 1 < r → ∃ e ∈ W z,
      G.src e = u z k ∧ G.dst e = u z (k + 1) ∨ G.src e = u z (k + 1) ∧ G.dst e = u z k) :
    (∑ z ∈ T, ((∑ i ∈ range r, ghostProb G J I δ (u z i)) / r) ^ 2) / T.card ≤
      (1 + 2 * K * (1 + Real.log r)) / r +
      (1 + c) ^ r * (M * ∑ e ∈ F, splitProb G J I δ (G.src e) (G.dst e)) / T.card := by
  refine bulk_average_le G hJ I δ T hT u hr F W hW hM hK (pow_nonneg (add_nonneg zero_le_one hc) _)
    hir fun z hz i j hij hj ↦ ?_
  exact splitProb_walk_le G hJ δ ((hW z hz).trans hF) (u z) (hstep z hz) hc
    (fun e he ↦ hcost e (hW z hz he)) hij.le hj

end StatMech.RandomCurrent
