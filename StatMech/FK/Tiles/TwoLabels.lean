module

public import StatMech.FK.Tiles.WordTree

/-!
# Two-marker purification by horizontal folds

Apply the single-label construction first to one marker and then, where that marker is
in the minority, to the other. Each cut preserves the expected count of any label, so the
second round can charge all remaining copies of the first marker to the first error bound.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

variable {α : Type*}

/-- The prefix followed by its mirror, retaining the original cell labels. -/
def foldLeft (w : List α) (j : ℕ) := w.take j ++ (w.take j).reverse

/-- The mirror of the suffix followed by the suffix itself. -/
def foldRight (w : List α) (j : ℕ) := (w.drop j).reverse ++ w.drop j

/-- A finite tree of interior cuts with expected terminal loss under ordinary half-weights. -/
inductive Plan (loss : List α → ℝ) : List α → ℝ → Prop
  | stop (w : List α) : Plan loss w (loss w)
  | split {w : List α} {j : ℕ} {x y : ℝ} (hj : 0 < j) (hj' : j < w.length)
      (hl : Plan loss (foldLeft w j) x) (hr : Plan loss (foldRight w j) y) :
      Plan loss w ((x + y) / 2)

/-- The number of cells carrying the indicated marker. -/
def marked (f : α → Bool) (w : List α) : ℝ := (w.map f).count true

/-- The number of cells outside a largest class among the two markers and all other cells. -/
def twoLoss (f g : α → Bool) (w : List α) : ℝ :=
  w.length - max (marked f w) (max (marked g w) (marked (fun a ↦ !(f a || g a)) w))

theorem marked_split (f : α → Bool) (w : List α) (j : ℕ) :
    marked f (foldLeft w j) + marked f (foldRight w j) = 2 * marked f w := by
  have h := congrArg (marked f) (List.take_append_drop j w)
  simp only [foldLeft, foldRight, marked, List.map_append, List.map_reverse, List.count_append,
    List.count_reverse, Nat.cast_add] at h ⊢
  linarith

theorem length_split (w : List α) (j : ℕ) :
    ((foldLeft w j).length : ℝ) + (foldRight w j).length = 2 * w.length := by
  have h := congrArg (fun u : List α ↦ (u.length : ℝ)) (List.take_append_drop j w)
  simp only [foldLeft, foldRight, List.length_append, List.length_reverse, Nat.cast_add] at h ⊢
  linarith

theorem marked_partition (f g : α → Bool) (hfg : ∀ a, f a = true → g a = false) (w : List α) :
    marked f w + marked g w + marked (fun a ↦ !(f a || g a)) w = w.length := by
  unfold marked
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := hfg a
    cases hf : f a <;> cases hg : g a <;> simp [hf, hg] at h ih ⊢ <;> linarith

-- Follow a tree of indicator words on the original alphabet. A conserved cost may be
-- added at the leaves, where the plan can either stop or continue with further folds.
private theorem continueTree {loss : List α → ℝ} (f : α → Bool) (cost : List α → ℝ)
    (hcost : ∀ w j, cost (foldLeft w j) + cost (foldRight w j) = 2 * cost w)
    (hstop : ∀ w, ∃ y, Plan loss w y ∧ y ≤ minority (w.map f) + cost w)
    {w : List α} {x : ℝ} (ht : Tree (w.map f) x) :
    ∃ y, Plan loss w y ∧ y ≤ x + cost w := by
  generalize hw : w.map f = b at ht
  induction ht generalizing w with
  | stop b => subst b; exact hstop w
  | @split b j x y hj hj' _ _ ihl ihr =>
    subst b
    obtain ⟨u, hu, hu'⟩ := ihl (w := foldLeft w j) (by simp [foldLeft, left])
    obtain ⟨v, hv, hv'⟩ := ihr (w := foldRight w j) (by simp [foldRight, right])
    rw [List.length_map] at hj'
    refine ⟨_, .split hj hj' hu hv, ?_⟩
    linarith only [hu', hv', hcost w j]

private theorem secondLoss (f g : α → Bool) (hfg : ∀ a, f a = true → g a = false) (w : List α) :
    twoLoss f g w ≤ minority (w.map g) + marked f w := by
  rw [minority, List.length_map, ← min_add_add_right]
  change twoLoss f g w ≤ min (marked g w + marked f w) _
  unfold twoLoss
  refine le_min ?_ ?_
  · apply (sub_le_sub_left ((le_max_right _ _).trans (le_max_right _ _)) _).trans
    linarith only [marked_partition f g hfg w]
  · apply (sub_le_sub_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- A single finite plan makes the expected number of cells outside a largest class at
most `ε` times the initial length. The two marker classes must be disjoint. -/
theorem purifyTwo (f g : α → Bool) (hfg : ∀ a, f a = true → g a = false)
    (w : List α) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, Plan (twoLoss f g) w x ∧ x ≤ ε * w.length := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let cost (u : List α) := δ * u.length
  have hc (u : List α) (j : ℕ) : cost (foldLeft u j) + cost (foldRight u j) = 2 * cost u := by
    unfold cost
    rw [← mul_add, length_split, mul_left_comm]
  have finish (u : List α) :
      ∃ y, Plan (twoLoss f g) u y ∧ y ≤ minority (u.map f) + cost u := by
    rw [minority, List.length_map]
    change ∃ y, Plan (twoLoss f g) u y ∧ y ≤ min (marked f u) (u.length - marked f u) + cost u
    rcases le_total ((u.length : ℝ) - marked f u) (marked f u) with h | h
    · rw [min_eq_right h]
      refine ⟨_, .stop u, ?_⟩
      exact (sub_le_sub_left (le_max_left _ _) _).trans
        (le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg _)))
    rw [min_eq_left h]
    obtain ⟨x, hx, hx'⟩ := purify (u.map g) hδ
    obtain ⟨y, hy, hy'⟩ := continueTree g (marked f) (marked_split f)
      (fun v ↦ ⟨_, .stop v, secondLoss f g hfg v⟩) hx
    rw [List.length_map] at hx'
    exact ⟨y, hy, hy'.trans (by rw [add_comm]; exact add_le_add le_rfl hx')⟩
  obtain ⟨x, hx, hx'⟩ := purify (w.map f) hδ
  obtain ⟨y, hy, hy'⟩ := continueTree f cost hc finish hx
  rw [List.length_map] at hx'
  refine ⟨y, hy, hy'.trans ?_⟩
  unfold cost δ
  unfold δ at hx'
  linarith

end StatMech.Tiles.Fold
