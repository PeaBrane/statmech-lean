module

public import StatMech.Percolation.Irregular.Split

/-!
# Charging a failure to a chain

Let `P` be a block of length `len m Γ 0` with halves `B` and `B'`. A block is bad if no cluster has
almost all its points of `F`. If no cluster has more than half of `F` in both `B` and `B'`, then a
union of clusters divides `P`, and so it divides all blocks of a chain. For each chain there is a
first length at which the conditional probability of a bad half, given the edges that are not
hidden, is at least one half. Up to there the division has an exponentially small probability, and
the event that it stops has at most twice the probability of a bad half (`prob_revealed_le`).
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob splice mem_openBonds prob_mono prob_nonneg rates_nonneg)

/-! ### Conditional probabilities -/

section Given
variable {E : Type*} [Fintype E] {u : E → ℝ≥0} {T : (E → Bool) → Finset E}
  {P Q A : (E → Bool) → Prop}

theorem given_congr {T : Finset E} {ω : E → Bool}
    (h : ∀ ω', P (splice T ω' ω) ↔ Q (splice T ω' ω)) : given u T P ω = given u T Q ω := by
  unfold given Hidden.hide
  simp only [h]

theorem prob_and_eq (hT : ∀ ω ω', T (splice (T ω) ω' ω) = T ω)
    (hA : ∀ ω ω', A (splice (T ω) ω' ω) ↔ A ω) : prob u (fun ω ↦ A ω ∧ P ω) =
      bitMean (fun e ↦ u e) fun ω ↦ (if A ω then 1 else 0) * given u (T ω) P ω := by
  rw [prob, ← Hidden.mean_hide hT]
  congr 1
  funext ω
  refine (congrArg (fun f ↦ Hidden.hide u (T ω) f ω) (funext fun ω ↦ ?_)).trans
    (Hidden.hide_mul (f := fun ω ↦ if P ω then 1 else 0) (g := fun ω ↦ if A ω then 1 else 0)
      fun ω' ↦ by simp only [hA])
  by_cases h₁ : A ω <;> by_cases h₂ : P ω <;> simp [h₁, h₂]

/-- An event has a small probability if its conditional probability is small. -/
theorem prob_and_le (hT : ∀ ω ω', T (splice (T ω) ω' ω) = T ω)
    (hA : ∀ ω ω', A (splice (T ω) ω' ω) ↔ A ω) {C : ℝ}
    (h : ∀ ω, A ω → given u (T ω) P ω ≤ C) : prob u (fun ω ↦ A ω ∧ P ω) ≤ C * prob u A := by
  rw [prob_and_eq hT hA, prob, ← bitMean_const_mul]
  refine bitMean_le (rates_nonneg u) fun ω ↦ ?_
  split_ifs with hω
  · linarith [h ω hω]
  · simp

/-- An event on which the conditional probability of `P` is at least one half. -/
theorem prob_le_two_mul (hT : ∀ ω ω', T (splice (T ω) ω' ω) = T ω)
    (hA : ∀ ω ω', A (splice (T ω) ω' ω) ↔ A ω) (h : ∀ ω, A ω → 1 / 2 ≤ given u (T ω) P ω) :
    prob u A ≤ 2 * prob u fun ω ↦ A ω ∧ P ω := by
  rw [prob_and_eq hT hA, prob, ← bitMean_const_mul]
  refine bitMean_le (rates_nonneg u) fun ω ↦ ?_
  split_ifs with hω
  · linarith [h ω hω]
  · simp

end Given

/-! ### Bad blocks -/

variable {N Γ : ℕ}

/-- No cluster has almost all points of `F` in the block. -/
def Bad {E : Type*} (τ : ℝ) (G : Network (Fin N) E) (A : Finset E) (F : Finset (Fin N))
    (o h : ℕ) : Prop := ¬∃ x, (1 - Joining.defect τ) * cnt F o h ≤ held G A F x o h

theorem held_merge (ω : Option (Fin Γ) × IntervalEdge N → Bool) (F : Finset (Fin N)) (x : Fin N)
    (o n : ℕ) : held (layered N Γ) (openBonds ω) F x o n =
      held (interval N) (openBonds (merge ω)) F x o n := by
  simp only [held, linked_merge]

/-- The first half has the first point `o`, and the second half the first point `o + h`. -/
def side (o h : ℕ) (c : Bool) : ℕ := o + if c then h else 0

/-- Half the length of the blocks with index `b`. -/
def hlen (m Γ : ℕ) (b : Fin Γ) : ℕ := m * 2 ^ (Γ - b)

/-- The rates of the layers of a chain. -/
def chainRate (K : ℕ → ℝ≥0) (β : ℝ≥0) (L m Γ : ℕ) : Option (Fin Γ) × IntervalEdge N → ℝ≥0 :=
  layerRate K β L fun b : Fin Γ ↦ hlen m Γ b + hlen m Γ b

theorem hlen_add (m : ℕ) (b : Fin Γ) : hlen m Γ b + hlen m Γ b = len m Γ b := (len_eq_two b.2).symm

theorem hlen_pos {m : ℕ} (hm : 0 < m) (b : Fin Γ) : 0 < hlen m Γ b := by
  unfold hlen
  positivity

/-! ### Chains with a random set -/

section Random
variable (m c L : ℕ) (Fs : (IntervalEdge N → Bool) → Finset (Fin N)) (w : ℕ → Fin 3)

/-- The first indices of a chain. -/
def upto (Γ a : ℕ) : Finset (Fin Γ) := {b | (b : ℕ) < a}

theorem card_upto {a : ℕ} (ha : a ≤ Γ) : #(upto Γ a) = a := by
  rw [upto, Fin.card_filter_val_lt, min_eq_right ha]

/-- The hidden edges of the chain of length `a`. -/
def veil (a : ℕ) (ω : Option (Fin Γ) × IntervalEdge N → Bool) :
    Finset (Option (Fin Γ) × IntervalEdge N) :=
  hidden (Fs (merge ω)) L (fun b ↦ start m Γ c w b) (fun b ↦ hlen m Γ b + hlen m Γ b) (upto Γ a)

variable {m c L Fs w} {K : ℕ → ℝ≥0} {β : ℝ≥0} {τ t ϑ : ℝ}
  {ω ω' : Option (Fin Γ) × IntervalEdge N → Bool}

theorem veil_mono {a a' : ℕ} (h : a ≤ a') : veil m c L Fs w a ω ⊆ veil m c L Fs w a' ω :=
  fun p hp ↦ by
    obtain ⟨b, hb, hp⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, b, mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hb).2.trans_le h⟩, hp⟩

theorem veil_congr {a : ℕ} {w' : ℕ → Fin 3} (h : ∀ i, i + 1 < a → w i = w' i) :
    veil m c L Fs w a ω = veil m c L Fs w' a ω := by
  ext p
  simp only [veil, hidden, mem_filter, mem_univ, true_and]
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  have hb := (mem_filter.mp hb).2
  rw [start_congr fun i hi ↦ h i (by omega)]

variable (hF : ∀ ω ω' : IntervalEdge N → Bool, (∀ e, separation e < L → ω e = ω' e) → Fs ω = Fs ω')
include hF

/-- The random set depends on short edges only, which are not hidden. -/
theorem set_splice (a : ℕ) :
    Fs (merge (splice (veil m c L Fs w a ω) ω' ω)) = Fs (merge ω) := by
  refine hF _ _ fun e he ↦ ?_
  have h (i : Option (Fin Γ)) : splice (veil m c L Fs w a ω) ω' ω (i, e) = ω (i, e) :=
    ite_eq_right fun hp ↦ by
      obtain ⟨b, -, -, hL, -⟩ := (mem_filter.mp hp).2
      exact absurd he (not_lt.mpr hL)
  simp only [merge, h]

theorem veil_splice (a a' : ℕ) :
    veil m c L Fs w a (splice (veil m c L Fs w a' ω) ω' ω) = veil m c L Fs w a ω := by
  unfold veil
  rw [show Fs (merge (splice (hidden (Fs (merge ω)) L _ _ (upto Γ a')) ω' ω)) = Fs (merge ω) from
    set_splice hF a']

omit hF in
variable (m c L Fs w K β τ) in
/-- The conditional probability of a bad half is at least one half, for some half of a block. -/
def Revealed (a : ℕ) (ω : Option (Fin Γ) × IntervalEdge N → Bool) : Prop :=
  ∃ b ∈ upto Γ a, ∃ i, 1 / 2 ≤ given (chainRate K β L m Γ) (veil m c L Fs w a ω)
    (fun ω ↦ Bad τ (layered N Γ) (openBonds ω) (Fs (merge ω))
      (side (start m Γ c w b) (hlen m Γ b) i) (hlen m Γ b)) ω

omit hF in
theorem revealed_congr {a : ℕ} {w' : ℕ → Fin 3} (h : ∀ i, i + 1 < a → w i = w' i) :
    Revealed m c L Fs w K β τ a ω ↔ Revealed m c L Fs w' K β τ a ω := by
  unfold Revealed
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  have hb := (mem_filter.mp hb).2
  rw [start_congr fun i hi ↦ h i (by omega), veil_congr h]

theorem given_splice {a a' : ℕ} (ha : a' ≤ a)
    (P : (Option (Fin Γ) × IntervalEdge N → Bool) → Prop) :
    given (chainRate K β L m Γ) (veil m c L Fs w a (splice (veil m c L Fs w a' ω) ω' ω)) P
      (splice (veil m c L Fs w a' ω) ω' ω) =
      given (chainRate K β L m Γ) (veil m c L Fs w a ω) P ω := by
  rw [veil_splice hF]
  exact Hidden.hide_splice (veil_mono ha) _ _ _

theorem revealed_splice {a a' : ℕ} (ha : a' ≤ a) :
    Revealed m c L Fs w K β τ a (splice (veil m c L Fs w a' ω) ω' ω) ↔
      Revealed m c L Fs w K β τ a ω := by
  simp only [Revealed, given_splice hF ha]

variable {B : ℝ}

/-- A bad half is rarely revealed. -/
theorem prob_revealed_le {a : ℕ} (ha : a ≤ Γ)
    (hB : ∀ b ∈ upto Γ a, ∀ i, prob (chainRate K β L m Γ)
      (fun ω ↦ Regular (Fs (merge ω)) ϑ m Γ c ∧ Bad τ (layered N Γ) (openBonds ω) (Fs (merge ω))
        (side (start m Γ c w b) (hlen m Γ b) i) (hlen m Γ b)) ≤ B) :
    prob (chainRate K β L m Γ)
      (fun ω ↦ Regular (Fs (merge ω)) ϑ m Γ c ∧ Revealed m c L Fs w K β τ a ω) ≤ 4 * a * B := by
  let Q (p : Fin Γ × Bool) (ω : Option (Fin Γ) × IntervalEdge N → Bool) : Prop :=
    Bad τ (layered N Γ) (openBonds ω) (Fs (merge ω))
      (side (start m Γ c w p.1) (hlen m Γ p.1) p.2) (hlen m Γ p.1)
  let A (p : Fin Γ × Bool) (ω : Option (Fin Γ) × IntervalEdge N → Bool) : Prop :=
    Regular (Fs (merge ω)) ϑ m Γ c ∧
      1 / 2 ≤ given (chainRate K β L m Γ) (veil m c L Fs w a ω) (Q p) ω
  calc _ ≤ prob (chainRate K β L m Γ) (fun ω ↦ ∃ p ∈ upto Γ a ×ˢ (univ : Finset Bool), A p ω) :=
        prob_mono fun ω ⟨hreg, b, hb, i, h⟩ ↦
          ⟨(b, i), mem_product.mpr ⟨hb, mem_univ _⟩, hreg, h⟩
    _ ≤ ∑ p ∈ upto Γ a ×ˢ (univ : Finset Bool), prob (chainRate K β L m Γ) (A p) :=
        Hidden.prob_exists_le _ _ _
    _ ≤ ∑ p ∈ upto Γ a ×ˢ (univ : Finset Bool), 2 * B := by
        refine sum_le_sum fun p hp ↦ ?_
        refine (prob_le_two_mul (T := veil m c L Fs w a) (P := Q p) (fun ω ω' ↦ veil_splice hF a a)
          (fun ω ω' ↦ ?_) fun ω hω ↦ hω.2).trans ?_
        · simp only [A, set_splice hF, given_splice hF le_rfl]
        · refine mul_le_mul_of_nonneg_left (le_trans (prob_mono fun ω hω ↦ ?_)
            (hB p.1 (mem_product.mp hp).1 p.2)) two_pos.le
          exact ⟨hω.1.1, hω.2⟩
    _ = _ := by
        rw [sum_const, card_product, card_upto ha, card_univ, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

end Random
end Chain
end StatMech.Excess
