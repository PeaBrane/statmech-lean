module

public import StatMech.FK.Tiles.Tally

/-!
# Simultaneous counts for median extraction

The median depends only on projection order. A single tree therefore gives the extraction
counts for both marker types, obtained by evaluating the tally at the two endpoints.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.Diagram

variable {M r b d : ℕ} {N : Comb M} {s : List Bool}
  {live : ℕ → Comb M → List Bool → Prop}
  {step : Bool → Comb M → ℝ → Comb M → Comb M → Prop} {ok : Comb M → Prop}

/-- Truncate the median procedure after `d` levels. The same tree bounds the total number
of extractions in half-average and the deficit for every test parameter in `[-1, 1]`. -/
theorem count_median
    (stop : ∀ {d N s}, live d N s → d = 0 ∨ s = [] → ok N)
    (go : ∀ {d N xs c ys}, live (d + 1) N (xs ++ c :: ys) →
      xs.length = (xs ++ c :: ys).length / 2 →
      ∃ e L R, step c N e L R ∧ live d L (xs ++ xs.reverse) ∧ live d R (ys.reverse ++ ys))
    (z : live d N s) (hb : s.length ≤ b) :
    ∃ e L u, Tally r step N e L u ∧ L.length ≤ 2 ^ d ∧ u 0 ≤ s.length ∧
      (∀ t : ℝ, |t| ≤ 1 → Inventory.cost (insertion t) s - 2 * s.length * residual b d ≤ u t) ∧
      ∀ p ∈ L, ok p.2 := by
  induction d generalizing N s with
  | zero =>
    refine ⟨_, _, _, .leaf N, by simp, by simp, ?_, by simpa using stop z (.inl rfl)⟩
    intro t ht
    apply sub_nonpos.mpr
    have hc := Inventory.cost_le (insertion_le ht) s
    by_cases hk : s.length = 0
    · simpa [hk] using hc
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    simpa [residual, min_eq_left hb'] using hc
  | succ d ih =>
    by_cases hk : s = []
    · subst s
      refine ⟨_, _, _, .leaf N, by simp [Nat.one_le_two_pow], by simp, ?_, ?_⟩
      · simp [Inventory.cost]
      · simpa using stop z (.inr rfl)
    have hpos : 0 < s.length := List.length_pos_iff.mpr hk
    obtain ⟨xs, c, ys, rfl, hx, hy⟩ := Inventory.exists_median s hpos
    obtain ⟨hi, hj, hij⟩ := Inventory.counts (c := c) rfl hx.le hy
    obtain ⟨e, A, B, he, ha, hb'⟩ := go z hx
    obtain ⟨e₁, L₁, u, q₁, hl₁, hu, hc₁, h₁⟩ := ih ha (hi.trans hb)
    obtain ⟨e₂, L₂, v, q₂, hl₂, hv, hc₂, h₂⟩ := ih hb' (hj.trans hb)
    have hmean : ((xs ++ xs.reverse).length : ℝ) + (ys.reverse ++ ys).length + 2 =
        2 * (xs ++ c :: ys).length := by exact_mod_cast hij
    refine ⟨_, _, _, .extract he q₁ q₂, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, List.length_append, pow_succ]
      omega
    · rw [show insertion 0 c = 1 by simp [insertion]]
      linarith only [hu, hv, hmean]
    · intro t ht
      linarith only [hc₁ t ht, hc₂ t ht, Inventory.cost_split (insertion t) xs c ys,
        residual_step (d := d) hpos hb, congrArg (fun x : ℝ ↦ x * residual b d) hmean]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (List.mem_append.mp hq).elim (h₁ q) (h₂ q)

end StatMech.Tiles.Diagram
