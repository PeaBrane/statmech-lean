module

public import StatMech.FK.Tiles.Tally

/-!
# Counting both labels through the final folds

In a whole-word or abscissa fold the surviving child doubles the requested counts.
The other child has an empty inventory, but its leaves still enter the reflection tree.
Half-averaging preserves the counts for every test parameter on the same tree.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.Diagram

variable {M r b d : ℕ} {N : Comb M} {live : ℕ → Comb M → List Bool → Prop}
  {step : Bool → Comb M → ℝ → Comb M → Comb M → Prop} {ok : Comb M → Prop}
  {atStage : ℕ → Comb M → (ℝ → ℝ) → Prop}

/-- Even an empty inventory contributes at least one leaf to a tally. -/
theorem Tally.length_pos {e : ℝ} {L : List (ℝ × Comb M)} {u : ℝ → ℝ}
    (q : Tally r step N e L u) : 0 < L.length := by
  induction q with
  | leaf => simp
  | cut _ _ _ ih _ | extract _ _ _ ih _ =>
    rw [List.length_map, List.length_append]
    omega

/-- A sequence of axis cuts retaining the copies on one side at each step. The final
inventory realizes the requested count function simultaneously for both labels. -/
structure LastFolds (r b d : ℕ) (live : ℕ → Comb M → List Bool → Prop)
    (atStage : ℕ → Comb M → (ℝ → ℝ) → Prop) : Prop where
  done : ∀ {N u}, atStage 0 N u → ∃ s : List Bool, s.length ≤ b ∧ live d N s ∧
    ∀ t, u t = Inventory.cost (insertion t) s
  next : ∀ {s N u}, atStage (s + 1) N u → ∃ L R, Axis r N L R ∧
    ((atStage s L (fun t ↦ 2 * u t) ∧ live d R []) ∨
      (live d L [] ∧ atStage s R (fun t ↦ 2 * u t)))

/-- The expected truncation loss for each test parameter is bounded independently of
the number of final folds. A positive number of folds ensures at least two leaves. -/
theorem LastFolds.tally {s : ℕ} {u : ℝ → ℝ} (h : LastFolds r b d live atStage)
    (finish : ∀ {N xs}, live d N xs → xs.length ≤ b →
      ∃ e L v, Tally r step N e L v ∧ L.length ≤ 2 ^ d ∧ v 0 ≤ xs.length ∧
        (∀ t : ℝ, |t| ≤ 1 → Inventory.cost (insertion t) xs - 2 * xs.length * residual b d ≤ v t) ∧
        ∀ p ∈ L, ok p.2)
    (z : atStage s N u) :
    ∃ e L v, Tally r step N e L v ∧ (0 < s → 1 < L.length) ∧ L.length ≤ 2 ^ (s + d) ∧
      v 0 ≤ b ∧ (∀ t : ℝ, |t| ≤ 1 → u t - 2 * b * residual b d ≤ v t) ∧ ∀ p ∈ L, ok p.2 := by
  have hr : 0 ≤ residual b d := le_min zero_le_one (by positivity)
  induction s generalizing N u with
  | zero =>
    obtain ⟨xs, hb, ha, hu⟩ := h.done z
    obtain ⟨e, L, v, q, hl, hv, hc, ho⟩ := finish ha hb
    have hxb : (xs.length : ℝ) ≤ b := by exact_mod_cast hb
    refine ⟨e, L, v, q, by simp, by simpa using hl, hv.trans hxb, ?_, ho⟩
    intro t ht
    rw [hu t]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxb zero_le_two) hr) _).trans (hc t ht)
  | succ s ih =>
    obtain ⟨A, B, axis, hnext⟩ := h.next z
    have empty : ∀ {P}, live d P [] →
        ∃ e L v, Tally r step P e L v ∧ L.length ≤ 2 ^ (s + d) ∧ v 0 ≤ 0 ∧
          (∀ t : ℝ, |t| ≤ 1 → 0 ≤ v t) ∧ ∀ p ∈ L, ok p.2 := by
      intro P hp
      obtain ⟨e, L, v, q, hl, hv, hc, ho⟩ := finish hp (Nat.zero_le b)
      exact ⟨e, L, v, q, hl.trans (Nat.pow_le_pow_right (by omega) (by omega)),
        by simpa using hv, by simpa [Inventory.cost] using hc, ho⟩
    rcases hnext with ⟨ha, hb⟩ | ⟨ha, hb⟩
    case' inl =>
      obtain ⟨_, _, _, qa, _, la, va, ca, oa⟩ := ih ha
      obtain ⟨_, _, _, qb, lb, vb, cb, ob⟩ := empty hb
    case' inr =>
      obtain ⟨_, _, _, qa, la, va, ca, oa⟩ := empty ha
      obtain ⟨_, _, _, qb, _, lb, vb, cb, ob⟩ := ih hb
    all_goals
      refine ⟨_, _, _, .cut axis qa qb, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_map, List.length_append]
        have := qa.length_pos
        have := qb.length_pos
        omega
      · rw [List.length_map, List.length_append, Nat.add_right_comm s 1 d, pow_succ]
        omega
      · linarith only [va, vb, Nat.cast_nonneg (α := ℝ) b]
      · intro t ht
        linarith only [ca t ht, cb t ht, mul_nonneg (by positivity : 0 ≤ 2 * (b : ℝ)) hr]
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (List.mem_append.mp hq).elim (oa q) (ob q)

end StatMech.Tiles.Diagram
