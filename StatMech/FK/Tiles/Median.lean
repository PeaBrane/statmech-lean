module

public import StatMech.FK.Tiles.SchemeBound

/-!
# Finite truncation of median extractions

In the reflection argument of §9.1 of *Square-lattice FK interfaces and nested loops*, a
median extraction replaces k favorable copies by two sets of at most k copies, of mean size
k − 1. Here the cost of a copy may vary, as it does for the two stencil directions.
The number of levels is chosen before the mesh. The local hypotheses concern a single
extraction and the admissibility of terminal diagrams, not a bound on a completed tree.
-/

@[expose] public section
noncomputable section
open Real

namespace StatMech.Tiles.Diagram

variable {M : ℕ}
variable {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {r n : ℕ} {C : ℝ}

/-- A fraction bounding the deficit after d levels when the initial count is at most b. -/
def residual (b d : ℕ) : ℝ := min 1 ((b : ℝ) / (d + 1))

theorem residual_step {b k d : ℕ} (hk : 1 ≤ k) (hb : k ≤ b) :
    ((k : ℝ) - 1) * residual b d ≤ k * residual b (d + 1) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : (k : ℝ) ≤ b := by exact_mod_cast hb
  unfold residual
  push_cast
  have m := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (b / ((d : ℝ) + 1)))
    (sub_nonneg.mpr h)
  rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ k)]
  refine le_min (by linarith) ?_
  by_cases hbd : (d : ℝ) + 1 + 1 ≤ b
  · have hn : (1 : ℝ) ≤ b / ((d : ℝ) + 1 + 1) := (one_le_div (by positivity)).2 hbd
    exact m.trans (by nlinarith)
  refine (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (b / ((d : ℝ) + 1)))
    (sub_nonneg.mpr h)).trans ?_
  field_simp
  nlinarith

/-- A local transition rule for a favorable inventory. The indices of a state are the
remaining horizon, the diagram, the count and the sum of the exponents of its copies.
The two successor counts and the cost refer to the same extraction. -/
structure Median (n : ℕ) (C : ℝ) (Ext : Comb M → ℝ → Comb M → Comb M → Prop)
    (live : ℕ → Comb M → ℕ → ℝ → Prop) (ok : Comb M → Prop) : Prop where
  stop : ∀ {d N k u}, live d N k u → d = 0 ∨ k = 0 → ok N ∧ u ≤ 2 * (k : ℝ)
  step : ∀ {d N k u}, live (d + 1) N k u → 0 < k →
    ∃ e L R i j v w, Ext N e L R ∧ live d L i v ∧ live d R j w ∧
      i ≤ k ∧ j ≤ k ∧ i + j + 2 = 2 * k ∧
      e ≤ C - (u - (v + w) / 2) * log n

variable {live : ℕ → Comb M → ℕ → ℝ → Prop} {ok : Comb M → Prop}

private theorem stop_bound {d b k : ℕ} {u : ℝ} {N : Comb M}
    (h : Median n C Ext live ok) (hC : 0 ≤ C) (z : live d N k u) (hb : k ≤ b)
    (hs : d = 0 ∨ k = 0) :
    ∃ e L, Scheme r Ext N e L ∧ L.length ≤ 2 ^ d ∧
      e ≤ k * C + (2 * k * residual b d - u) * log n ∧ ∀ p ∈ L, ok p.2 := by
  obtain ⟨ho, hu⟩ := h.stop z hs
  refine ⟨0, [(1, N)], .leaf N, by simp [Nat.one_le_two_pow], ?_, by simpa⟩
  have hku : u ≤ 2 * k * residual b d := by
    rcases hs with rfl | rfl
    · by_cases hk : k = 0
      · simpa [hk] using hu
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      simpa [residual, min_eq_left hb'] using hu
    · simpa using hu
  exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hku) (log_natCast_nonneg n))

/-- The expected residual cost is at most twice the initial count times the residual
fraction. At most 2^d leaves are needed, independently of the torus and the mesh. -/
theorem Median.scheme {b d k : ℕ} {u : ℝ} {N : Comb M} (h : Median n C Ext live ok)
    (hC : 0 ≤ C) (z : live d N k u) (hb : k ≤ b) :
    ∃ e L, Scheme r Ext N e L ∧ L.length ≤ 2 ^ d ∧
      e ≤ k * C + (2 * k * residual b d - u) * log n ∧ ∀ p ∈ L, ok p.2 := by
  induction d generalizing N k u with
  | zero => exact stop_bound h hC z hb (.inl rfl)
  | succ d ih =>
    by_cases hk : k = 0
    · exact stop_bound h hC z hb (.inr hk)
    obtain ⟨e, A, B, i, j, v, w, he, ha, hb', hi, hj, hij, hcost⟩ :=
      h.step z (Nat.pos_of_ne_zero hk)
    obtain ⟨e₁, L₁, hs₁, hl₁, hc₁, h₁⟩ := ih ha (hi.trans hb)
    obtain ⟨e₂, L₂, hs₂, hl₂, hc₂, h₂⟩ := ih hb' (hj.trans hb)
    refine ⟨_, _, .extract he hs₁ hs₂, ?_, ?_, ?_⟩
    · rw [List.length_map, List.length_append, pow_succ]
      omega
    · have hij' : (i : ℝ) + j + 2 = 2 * k := by exact_mod_cast hij
      have hr := mul_le_mul_of_nonneg_right
        (residual_step (d := d) (Nat.pos_of_ne_zero hk) hb) (log_natCast_nonneg n)
      linarith [congrArg (fun x : ℝ ↦ x * C) hij',
        congrArg (fun x : ℝ ↦ x * residual b d * log n) hij']
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (List.mem_append.mp hq).elim (h₁ q) (h₂ q)

end StatMech.Tiles.Diagram
