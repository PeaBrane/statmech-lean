module

public import StatMech.FK.Tiles.Candidates
public import StatMech.FK.Tiles.Extraction
public import Mathlib.Data.Finset.Option

/-!
# Ordered candidate copies after the end and abscissa folds

A candidate is a deep center paired with the index of a successful abscissa.
Using indices in the full list keeps different reflection histories distinct even when
their coordinates agree. Every ordering gives the same rate for every test parameter.
The identification of these pairs with favorable copies of a diagram remains geometric.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

open Classical Diagram Finset

variable {α : Type*}

/-- Choose the marker of the largest class, with the tie convention of `largest`.
If the unmarked class wins, there are no candidates. -/
def selectedMarker (f g : α → Bool) (w : List α) : Option Bool :=
  let r := fun a ↦ !(f a || g a)
  if max (marked g w) (marked r w) ≤ marked f w then some true
  else if marked r w ≤ marked g w then some false else none

/-- Indices of complete pure windows in a word. -/
def deepCenters (f : α → Bool) (k : ℕ) (w : List α) : Finset ℕ :=
  (range w.length).filter (Deep f k w)

/-- Indices of entries strictly inside the target intervals, counting every history. -/
def goodColumns (A H width : ℝ) (xs : List ℝ) : Finset (Fin xs.length) :=
  univ.filter fun j ↦ ¬∀ i : ℤ, width ≤ |xs.get j - (A + i * (2 * H))|

/-- Each marked copy retains its indices in the folded word and the full abscissa list. -/
def candidateGrid (f g : α → Bool) (A H width x₀ : ℝ) (cuts : List ℝ) (k d : ℕ) (w : List α) :
    Finset ((ℕ × Fin (abscissas x₀ cuts).length) × Bool) :=
  (deepCenters (largest f g w) k (outerFolds d w) ×ˢ
    goodColumns A H width (abscissas x₀ cuts)) ×ˢ (selectedMarker f g w).toFinset

/-- The labels of all marked candidates in any order, for example projection order.
The ordering and the selection are independent of the test parameter. -/
def CandidateLabels (f g : α → Bool) (A H width x₀ : ℝ) (cuts : List ℝ) (k d : ℕ) (w : List α)
    (s : List Bool) : Prop :=
  ∃ order, List.Perm order (candidateGrid f g A H width x₀ cuts k d w).toList ∧
    s = order.map Prod.snd

variable {f g : α → Bool} {A H width x₀ η : ℝ} {cuts : List ℝ} {k d : ℕ} {w : List α}
  {s : List Bool}

theorem largest_of_selected {b : Bool} (h : selectedMarker f g w = some b) :
    largest f g w = if b then f else g := by
  unfold selectedMarker at h
  unfold largest
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- Membership exposes both the actual marker test and the strict residue condition. -/
theorem mem_candidateGrid {i : ℕ} {j : Fin (abscissas x₀ cuts).length} {b : Bool} :
    ((i, j), b) ∈ candidateGrid f g A H width x₀ cuts k d w ↔
      selectedMarker f g w = some b ∧ Deep (if b then f else g) k (outerFolds d w) i ∧
        ∃ l : ℤ, |(abscissas x₀ cuts).get j - (A + l * (2 * H))| < width := by
  simp only [candidateGrid, mem_product, Option.mem_toFinset, Option.mem_def, deepCenters,
    goodColumns, mem_filter, mem_range, mem_univ, true_and, not_forall, not_le]
  constructor
  · rintro ⟨⟨⟨_, hi⟩, hj⟩, hb⟩
    exact ⟨hb, largest_of_selected hb ▸ hi, hj⟩
  rintro ⟨hb, hi, hj⟩
  have hl := Nat.lt_of_le_of_lt (Nat.le_add_right i k) hi.2.1
  exact ⟨⟨⟨hl, (largest_of_selected hb).symm ▸ hi⟩, hj⟩, hb⟩

theorem card_deepCenters (f : α → Bool) (k d : ℕ) (w : List α) :
    (#(deepCenters f k (outerFolds d w)) : ℝ) / 2 ^ d = w.length - outerMiss f k d w := by
  have hc (u : List α) : #(deepCenters f k u) + #(missed f k u) = u.length := by
    rw [deepCenters, missed, card_filter_add_card_filter_not, card_range]
  rw [outerMiss, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, hc, length_outerFolds,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem card_goodColumns (A H width x₀ : ℝ) (cuts : List ℝ) :
    (#(goodColumns A H width (abscissas x₀ cuts)) : ℝ) / 2 ^ cuts.length =
      1 - failedFraction A H width x₀ cuts := by
  have hc (xs : List ℝ) : #(goodColumns A H width xs) + abscissaMisses A H width xs =
      xs.length := by
    let bad := fun j : Fin xs.length ↦ ∀ i : ℤ, width ≤ |xs.get j - (A + i * (2 * H))|
    have hb : #(univ.filter bad) = abscissaMisses A H width xs := by
      rw [← List.toFinset_finRange, List.Nodup.card_eq_countP (List.nodup_finRange _)]
      simpa only [bad, abscissaMisses, ← List.countP_eq_length_filter, List.countP_map,
        Function.comp_def] using
        congrArg (abscissaMisses A H width) (List.map_get_finRange xs)
    rw [← hb, add_comm, goodColumns, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  rw [failedFraction, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, hc, length_abscissas,
    Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

private theorem sum_selectedMarker (f g : α → Bool) (w : List α) (t : ℝ) :
    ∑ b ∈ (selectedMarker f g w).toFinset, insertion t b = chosenRate f g t w := by
  unfold selectedMarker chosenRate
  dsimp only
  split_ifs <;> simp [insertion]

namespace CandidateLabels

theorem of_order {order} (h : List.Perm order (candidateGrid f g A H width x₀ cuts k d w).toList) :
    CandidateLabels f g A H width x₀ cuts k d w (order.map Prod.snd) :=
  ⟨order, h, rfl⟩

theorem empty (h : selectedMarker f g w = none) :
    CandidateLabels f g A H width x₀ cuts k d w [] := by
  exact ⟨[], by simp [candidateGrid, h], rfl⟩

/-- The entire inventory is bounded before choosing a projection order. -/
theorem length_le (h : CandidateLabels f g A H width x₀ cuts k d w s) :
    s.length ≤ 2 ^ (d + cuts.length) * w.length := by
  obtain ⟨order, hp, rfl⟩ := h
  rw [List.length_map, hp.length_eq, length_toList, candidateGrid, card_product, card_product]
  have hs : #(selectedMarker f g w).toFinset ≤ 1 := by cases selectedMarker f g w <;> simp
  refine (Nat.mul_le_mul (Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)) hs).trans ?_
  rw [card_range, card_univ, Fintype.card_fin, length_abscissas, length_outerFolds, pow_add]
  exact le_of_eq (by ring)

/-- Exact rate of the retained branch, including the half-weights for all discarded
branches. This holds simultaneously for every real test parameter. -/
theorem cost (h : CandidateLabels f g A H width x₀ cuts k d w s) (t : ℝ) :
    Inventory.cost (insertion t) s / 2 ^ (d + cuts.length) =
      candidateRate f g t (failedFraction A H width x₀ cuts) k d w := by
  obtain ⟨order, hp, rfl⟩ := h
  rw [Inventory.cost, List.map_map, (hp.map _).sum_eq, sum_map_toList, candidateGrid,
    sum_product]
  simp only [Function.comp_apply, sum_selectedMarker, sum_const, nsmul_eq_mul, card_product,
    Nat.cast_mul]
  rw [candidateRate, ← card_deepCenters, ← card_goodColumns, pow_add]
  ring

/-- Each retained fold doubles the target rate until it equals the actual inventory cost. -/
theorem cost_eq (h : CandidateLabels f g A H width x₀ cuts k d w s) (t : ℝ) :
    2 ^ (d + cuts.length) * candidateRate f g t (failedFraction A H width x₀ cuts) k d w =
      Inventory.cost (insertion t) s := by
  rw [← h.cost, mul_div_cancel₀ _ (by positivity)]

/-- Every admissible weighting of this one inventory obeys the terminal error budget. -/
theorem cost_ge (h : CandidateLabels f g A H width x₀ cuts k d w s)
    (hfg : ∀ a, f a = true → g a = false) (hd : 2 * k / (2 : ℝ) ^ d ≤ η / 4)
    (hmiss : failedFraction A H width x₀ cuts ≤ η / 4) :
    ∀ t : ℝ, |t| ≤ 1 → rate f g t w - runCost k * twoLoss f g w - η * w.length ≤
      Inventory.cost (insertion t) s / 2 ^ (d + cuts.length) := by
  intro t ht
  rw [h.cost]
  exact candidateRate_ge w hfg ht hd (by unfold failedFraction; positivity) hmiss

/-- At zero test parameter every candidate has weight one. -/
theorem length_ge (h : CandidateLabels f g A H width x₀ cuts k d w s)
    (hfg : ∀ a, f a = true → g a = false) (hd : 2 * k / (2 : ℝ) ^ d ≤ η / 4)
    (hmiss : failedFraction A H width x₀ cuts ≤ η / 4) :
    marked f w + marked g w - runCost k * twoLoss f g w - η * w.length ≤
      (s.length : ℝ) / 2 ^ (d + cuts.length) := by
  have hz : insertion 0 = fun _ ↦ 1 := by funext b; simp [insertion]
  simpa [rate, Inventory.cost, hz, List.map_const'] using h.cost_ge hfg hd hmiss 0 (by simp)

/-- The two endpoints bound the losses of the two markers separately on the same list. -/
theorem count_ge (h : CandidateLabels f g A H width x₀ cuts k d w s)
    (hfg : ∀ a, f a = true → g a = false) (hd : 2 * k / (2 : ℝ) ^ d ≤ η / 4)
    (hmiss : failedFraction A H width x₀ cuts ≤ η / 4) (b : Bool) :
    marked (if b then f else g) w - (runCost k * twoLoss f g w + η * w.length) / 2 ≤
      (s.count b : ℝ) / 2 ^ (d + cuts.length) := by
  let t : ℝ := if b then 1 else -1
  have hc (u : List Bool) : Inventory.cost (insertion t) u = 2 * (u.count b : ℝ) := by
    unfold Inventory.cost
    induction u with
    | nil => simp
    | cons a u ih =>
      rw [List.map_cons, List.sum_cons, ih]
      cases b <;> cases a <;> simp [insertion, t] <;> ring
  have hr : rate f g t w = 2 * marked (if b then f else g) w := by
    cases b <;> norm_num [rate, t]
  have he := h.cost_ge hfg hd hmiss t (by cases b <;> simp [t])
  rw [hc, hr, mul_div_assoc] at he
  linarith only [he]

end CandidateLabels
end StatMech.Tiles.Fold
