module

public import StatMech.FK.Tiles.Median

/-!
# Favorable copies in projection order

In §9.1 of *Square-lattice FK interfaces and nested loops*, the copies on either side
of the median are joined to their mirrors. A label records the type of a copy, unchanged
by reflection. The order is the order of the projections, so labels may repeat.
`Inventory.median` reduces the numerical hypotheses of `Diagram.Median` to a local
extraction at the upper median with these two ordered lists of surviving copies.
-/

@[expose] public section
noncomputable section
open Real

namespace StatMech.Tiles.Diagram.Inventory

variable {α : Type*}

/-- Split at the upper median, retaining the original order on both sides. -/
theorem exists_median (s : List α) (hs : 0 < s.length) :
    ∃ xs c ys, s = xs ++ c :: ys ∧ xs.length = s.length / 2 ∧ ys.length ≤ s.length / 2 := by
  have h : s.length / 2 < s.length := by omega
  refine ⟨s.take (s.length / 2), s[s.length / 2], s.drop (s.length / 2 + 1), ?_, ?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  · rw [List.length_take, min_eq_left h.le]
  · rw [List.length_drop]
    omega

/-- Either median gives two child counts bounded by the parent count and of mean one less. -/
theorem counts {s xs ys : List α} {c : α} (hs : s = xs ++ c :: ys)
    (hx : xs.length ≤ s.length / 2) (hy : ys.length ≤ s.length / 2) :
    (xs ++ xs.reverse).length ≤ s.length ∧ (ys.reverse ++ ys).length ≤ s.length ∧
      (xs ++ xs.reverse).length + (ys.reverse ++ ys).length + 2 = 2 * s.length := by
  have h := congrArg List.length hs
  simp only [List.length_append, List.length_reverse, List.length_cons] at h ⊢
  omega

/-- The total extraction exponent of the listed copies, including multiplicities. -/
def cost (w : α → ℝ) (s : List α) : ℝ := (s.map w).sum

theorem cost_le {w : α → ℝ} (hw : ∀ a, w a ≤ 2) (s : List α) :
    cost w s ≤ 2 * (s.length : ℝ) := by
  induction s with
  | nil => simp [cost]
  | cons a s ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ih ⊢
    linarith [hw a]

/-- The decrease in the mean exponent is exactly the exponent of the extracted copy. -/
theorem cost_split (w : α → ℝ) (xs : List α) (c : α) (ys : List α) :
    cost w (xs ++ c :: ys) -
      (cost w (xs ++ xs.reverse) + cost w (ys.reverse ++ ys)) / 2 = w c := by
  simp only [cost, List.map_append, List.map_cons, List.map_reverse, List.sum_append,
    List.sum_cons, List.sum_reverse]
  ring

variable {M : ℕ}

/-- Forget the ordered list in a live state, keeping its count and total exponent together. -/
def totals (w : α → ℝ) (live : ℕ → Comb M → List α → Prop) (d : ℕ) (N : Comb M)
    (k : ℕ) (u : ℝ) : Prop :=
  ∃ s, live d N s ∧ k = s.length ∧ u = cost w s

/-- A local extraction at the upper median supplies the numerical transition in
`Diagram.Median`. The geometric rule must preserve the two reflected inventories and
pay the indicated logarithmic cost for this same extraction. -/
theorem median {n : ℕ} {C : ℝ} {Ext : Comb M → ℝ → Comb M → Comb M → Prop}
    {w : α → ℝ} {live : ℕ → Comb M → List α → Prop} {ok : Comb M → Prop}
    (hw : ∀ a, w a ≤ 2)
    (stop : ∀ {d N s}, live d N s → d = 0 ∨ s = [] → ok N)
    (step : ∀ {d N xs c ys}, live (d + 1) N (xs ++ c :: ys) →
      xs.length = (xs ++ c :: ys).length / 2 →
      ∃ e L R, Ext N e L R ∧ live d L (xs ++ xs.reverse) ∧ live d R (ys.reverse ++ ys) ∧
        e ≤ C - w c * log n) :
    Median n C Ext (totals w live) ok where
  stop := by
    rintro d N k u ⟨s, hs, rfl, rfl⟩ h
    exact ⟨stop hs (by simpa using h), cost_le hw s⟩
  step := by
    rintro d N k u ⟨s, hs, rfl, rfl⟩ hk
    obtain ⟨xs, c, ys, rfl, hx, hy⟩ := exists_median s hk
    obtain ⟨hi, hj, hij⟩ := counts (c := c) rfl hx.le hy
    obtain ⟨e, L, R, he, hl, hr, hc⟩ := step hs hx
    refine ⟨e, L, R, _, _, _, _, he, ⟨_, hl, rfl, rfl⟩, ⟨_, hr, rfl, rfl⟩, hi, hj, hij, ?_⟩
    rwa [cost_split]

end StatMech.Tiles.Diagram.Inventory
