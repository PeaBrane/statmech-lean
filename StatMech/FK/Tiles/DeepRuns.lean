module

public import StatMech.FK.Tiles.TwoLabels
public import Mathlib.Data.List.Chain

/-!
# Pure runs in reflected words

A cell outside the selected class spoils at most `2 * k + 1` windows of radius `k`.
Repeated end folds preserve the expected count of each class and suppress the contribution
of the two ends. Inside a run of copies of a single original cell, orientations alternate.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

open Finset
variable {α : Type*}

/-- The whole radius-`k` window around `i` is present and carries the selected label. -/
def Deep (f : α → Bool) (k : ℕ) (w : List α) (i : ℕ) : Prop :=
  k ≤ i ∧ i + k < w.length ∧
    ∀ j : ℕ, i ≤ j + k → j ≤ i + k → (w.map f)[j]? = some true

/-- Centers without a complete pure window. -/
def missed (f : α → Bool) (k : ℕ) (w : List α) : Finset ℕ := by
  classical
  exact (range w.length).filter fun i ↦ ¬Deep f k w i

private theorem count_positions (f : α → Bool) (w : List α) :
    #{i ∈ range w.length | (w.map f)[i]? = some true} = (w.map f).count true := by
  have aux (u : List Bool) :
      (∑ i ∈ range u.length, if u[i]? = some true then 1 else 0) = u.count true := by
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [List.length_cons, sum_range_succ']
      cases b <;> simp only [List.getElem?_cons_succ, ih] <;> simp
  simpa using aux (w.map f)

/-- Count all failed centers, including minority cells and truncated end windows. -/
theorem missed_card_le (f : α → Bool) (k : ℕ) (w : List α) :
    (missed f k w).card ≤ (2 * k + 1) * (w.length - (w.map f).count true) + 2 * k := by
  classical
  let bad := (range w.length).filter fun j ↦ (w.map f)[j]? ≠ some true
  let around (j : ℕ) := Icc (j - k) (j + k)
  let ends := range k ∪ Ico (w.length - k) w.length
  have hbad : bad.card = w.length - (w.map f).count true := by
    have h := card_filter_add_card_filter_not (s := range w.length)
      (fun i ↦ (w.map f)[i]? = some true)
    rw [count_positions, card_range] at h
    change (w.map f).count true + bad.card = w.length at h
    omega
  have cover : missed f k w ⊆ bad.biUnion around ∪ ends := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    rw [mem_union]
    by_cases he : i ∈ ends
    · exact Or.inr he
    simp only [ends, mem_union, mem_range, mem_Ico] at he
    left
    by_contra h
    apply hn
    refine ⟨by omega, by omega, fun j hl hr ↦ ?_⟩
    by_contra hj
    exact h (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), hj⟩,
      mem_Icc.mpr ⟨by omega, hl⟩⟩)
  have hend : ends.card ≤ 2 * k := by
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]
    omega
  have hc := card_biUnion_le_card_mul bad around (2 * k + 1) fun j _ ↦ by
    rw [show around j = Icc (j - k) (j + k) from rfl, Nat.card_Icc]
    omega
  rw [hbad, mul_comm (w.length - _)] at hc
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hc hend))

/-- Specialization to a single distinguished label, with no majority hypothesis. -/
theorem missed_label_card_le [DecidableEq α] (a : α) (k : ℕ) (w : List α) :
    (missed (· == a) k w).card ≤ (2 * k + 1) * (w.length - w.count a) + 2 * k := by
  have h : (w.map (· == a)).count true = w.count a := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      by_cases e : b = a <;> simp [e, ih]
  simpa only [h] using missed_card_le (· == a) k w

/-- The unique retained word after `d` folds at the right end. -/
def outerFolds : ℕ → List α → List α
  | 0, w => w
  | d + 1, w => outerFolds d (w ++ w.reverse)

/-- Expected number of failed centers, with the retained branch weighted by `2⁻ᵈ`. -/
def outerMiss (f : α → Bool) (k d : ℕ) (w : List α) : ℝ :=
  (missed f k (outerFolds d w)).card / (2 : ℝ) ^ d

@[simp] theorem outerFolds_nil (d : ℕ) : outerFolds d ([] : List α) = [] := by
  induction d <;> simp_all [outerFolds]

theorem length_outerFolds (d : ℕ) (w : List α) :
    (outerFolds d w).length = 2 ^ d * w.length := by
  induction d generalizing w with
  | zero => simp [outerFolds]
  | succ d ih => simp only [outerFolds, ih, List.length_append, List.length_reverse, pow_succ]; ring

/-- The retained word carries exactly the reciprocal of its weight in copies of each marker. -/
theorem marked_outerFolds (f : α → Bool) (d : ℕ) (w : List α) :
    marked f (outerFolds d w) = 2 ^ d * marked f w := by
  induction d generalizing w with
  | zero => simp [outerFolds]
  | succ d ih =>
    rw [outerFolds, ih]
    simp only [marked, List.map_append, List.map_reverse, List.count_append,
      List.count_reverse, Nat.cast_add, pow_succ]
    ring

@[simp] theorem outerMiss_nil (f : α → Bool) (k d : ℕ) : outerMiss f k d [] = 0 := by
  simp [outerMiss, missed]

/-- Each end fold has two ordinary half-weights. Its right child has no cells. -/
theorem outerMiss_succ (f : α → Bool) (k d : ℕ) (w : List α) :
    outerMiss f k (d + 1) w =
      (outerMiss f k d (foldLeft w w.length) + outerMiss f k d (foldRight w w.length)) / 2 := by
  simp only [foldLeft, foldRight, List.take_length, List.drop_length, List.reverse_nil,
    List.append_nil, outerMiss_nil, add_zero]
  simp only [outerMiss, outerFolds, pow_succ, div_mul_eq_div_div]

/-- The loss from the two ends is at most `2 * k / 2 ^ d`, uniformly in the word. -/
theorem outerMiss_le (f : α → Bool) (k d : ℕ) (w : List α) :
    outerMiss f k d w ≤ (2 * (k : ℝ) + 1) * (w.length - marked f w) + 2 * k / 2 ^ d := by
  have bound (u : List α) : ((missed f k u).card : ℝ) ≤
      (2 * (k : ℝ) + 1) * (u.length - marked f u) + 2 * k := by
    have hle : (u.map f).count true ≤ u.length := by
      simpa using (List.count_le_length (a := true) (l := u.map f))
    rw [marked, ← Nat.cast_sub hle]
    exact_mod_cast missed_card_le f k u
  refine (div_le_div_of_nonneg_right (bound (outerFolds d w)) (by positivity)).trans ?_
  rw [length_outerFolds, marked_outerFolds, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  exact le_of_eq (by ring)

private theorem end_bound (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 2 * (k : ℝ) / 2 ^ d < ε := by
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (2 * k / ε) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨D, fun d hd ↦ ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm ε, ← div_lt_iff₀ hε]
  exact hD.trans_le (pow_le_pow_right₀ (by norm_num) hd)

/-- The same end-fold depth removes the boundary loss to any tolerance for all words. -/
theorem outerMiss_eventually (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (f : α → Bool) (w : List α),
      outerMiss f k d w < (2 * (k : ℝ) + 1) * (w.length - marked f w) + ε := by
  obtain ⟨D, hD⟩ := end_bound k hε
  exact ⟨D, fun d hd f w ↦ (outerMiss_le f k d w).trans_lt (add_lt_add_right (hD d hd) _)⟩

/-- A largest class of cells. If the unmarked class wins, all marker cells are counted
among the failures. -/
def largest (f g : α → Bool) (w : List α) : α → Bool :=
  let r := fun a ↦ !(f a || g a)
  if max (marked g w) (marked r w) ≤ marked f w then f
  else if marked r w ≤ marked g w then g else r

theorem largest_loss (f g : α → Bool) (w : List α) :
    w.length - marked (largest f g w) w = twoLoss f g w := by
  unfold largest twoLoss
  dsimp only
  split
  · next h => rw [max_eq_left h]
  · next h =>
    rw [max_eq_right (le_of_not_ge h)]
    split
    · next h' => rw [max_eq_left h']
    · next h' => rw [max_eq_right (le_of_not_ge h')]

/-- Apply the end folds at every leaf of a given interior plan. The same depth works
at all leaves, even for an empty word. -/
theorem Plan.deep {f g : α → Bool} {w : List α} {x : ℝ} (p : Plan (twoLoss f g) w x)
    (k d : ℕ) :
    ∃ y, Plan (fun u ↦ outerMiss (largest f g u) k d u) w y ∧
      y ≤ (2 * (k : ℝ) + 1) * x + 2 * k / 2 ^ d := by
  induction p with
  | stop u =>
    refine ⟨_, .stop u, ?_⟩
    simpa only [largest_loss] using outerMiss_le (largest f g u) k d u
  | split h h' _ _ ihl ihr =>
    obtain ⟨u, hu, hu'⟩ := ihl
    obtain ⟨v, hv, hv'⟩ := ihr
    exact ⟨_, .split h h' hu hv, by linarith only [hu', hv']⟩

/-- For two disjoint markers and any prescribed radius, a finite plan makes the expected
number of failed positions arbitrarily small. The end-fold depth can be arbitrarily large. -/
theorem purifyDeep (f g : α → Bool) (hfg : ∀ a, f a = true → g a = false)
    (k : ℕ) (w : List α) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ y, Plan (fun u ↦ outerMiss (largest f g u) k d u) w y ∧ y < ε := by
  let c := 2 * (k : ℝ) + 1
  have hc : 0 < c := by unfold c; positivity
  let δ := ε / 2 / c / (w.length + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨x, hp, hx⟩ := purifyTwo f g hfg w hδ
  have hx' : c * x ≤ ε / 2 := by
    rw [mul_comm, ← le_div_iff₀ hc]
    apply hx.trans
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans ?_
    unfold δ
    rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨D, hD⟩ := end_bound k (half_pos hε)
  refine ⟨D, fun d hd ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := hp.deep k d
  exact ⟨y, hy, hy'.trans_lt ((add_lt_add_of_le_of_lt hx' (hD d hd)).trans_eq (add_halves ε))⟩

/-- Adjacent copies of a single label have opposite orientations. -/
def Alternates (w : List (α × Bool)) : Prop :=
  w.IsChain fun a b ↦ a.1 = b.1 → a.2 ≠ b.2

/-- Reflection reverses both the order of the cells and each cell's orientation. -/
def reflectWord (w : List (α × Bool)) := w.reverse.map fun a ↦ (a.1, !a.2)

/-- An oriented fold records the chosen side (`true` for right) and the prefix length.
The cuts at either end are allowed. -/
def orientedFold (w : List (α × Bool)) (cut : Bool × ℕ) :=
  if cut.1 then reflectWord (w.drop cut.2) ++ w.drop cut.2
  else w.take cut.2 ++ reflectWord (w.take cut.2)

/-- Forgetting orientations gives exactly the words used by the reflection plan. -/
theorem orientedFold_labels (w : List (α × Bool)) (cut : Bool × ℕ) :
    (orientedFold w cut).map Prod.fst =
      if cut.1 then foldRight (w.map Prod.fst) cut.2 else foldLeft (w.map Prod.fst) cut.2 := by
  unfold orientedFold
  split <;> simp [foldLeft, foldRight, reflectWord, Function.comp_def]

theorem Alternates.reflectWord {w : List (α × Bool)} (h : Alternates w) :
    Alternates (reflectWord w) := by
  rw [Alternates, Fold.reflectWord, List.isChain_map, List.isChain_reverse]
  exact List.IsChain.imp (fun a b hab e ↦ by simpa using (hab (Eq.symm e)).symm) h

/-- At the new seam, the two copies of the end cell are mirror images. -/
theorem Alternates.fold {w : List (α × Bool)} (h : Alternates w) (cut : Bool × ℕ) :
    Alternates (orientedFold w cut) := by
  have left : Alternates (w.take cut.2) := List.IsChain.take h _
  have right : Alternates (w.drop cut.2) := List.IsChain.drop h _
  unfold orientedFold
  split
  · refine List.IsChain.append right.reflectWord right ?_
    intro a ha b hb
    rw [Option.mem_def, Fold.reflectWord, List.getLast?_map, List.getLast?_reverse,
      Option.mem_def.mp hb] at ha
    obtain rfl : (b.1, !b.2) = a := Option.some.inj ha
    simp
  · refine List.IsChain.append left left.reflectWord ?_
    intro a ha b hb
    rw [Option.mem_def, Fold.reflectWord, List.head?_map, List.head?_reverse,
      Option.mem_def.mp ha] at hb
    obtain rfl : (a.1, !a.2) = b := Option.some.inj hb
    simp

/-- Any finite sequence of folds of a distinctly labeled word alternates orientations
within each run, for arbitrary initial orientations. -/
theorem alternates_folds {w : List (α × Bool)} (h : (w.map Prod.fst).Nodup)
    (cuts : List (Bool × ℕ)) : Alternates (cuts.foldl orientedFold w) := by
  have hw : Alternates w := by
    have h' := List.nodup_iff_pairwise_ne.mp h |>.isChain
    rw [List.isChain_map] at h'
    exact h'.imp fun _ _ hne he ↦ (hne he).elim
  clear h
  induction cuts generalizing w with
  | nil => exact hw
  | cons cut cuts ih => exact ih (hw.fold cut)

end StatMech.Tiles.Fold
