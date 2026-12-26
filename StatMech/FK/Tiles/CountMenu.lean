module

public import StatMech.FK.Tiles.Tally

/-!
# Both marker counts on one menu

A single choice of child configurations must work for all test parameters.
At a stop, the terminal folds are charged the loss of the corresponding word.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles.Diagram

open Fold

variable {M : ℕ} {α : Type*} {r H b d : ℕ} {f g : α → Bool} {κ η : ℝ}
  {atWord : List Bool → List α → Comb M → Prop}
  {atStage : ℕ → Comb M → (ℝ → ℝ) → Prop}
  {step : Bool → Comb M → ℝ → Comb M → Comb M → Prop} {ok : Comb M → Prop}

/-- Cut at the requested seam, or enter the last folds with a two-label inventory.
The parameter t tests the counts, independently of the exponent in the estimate. -/
def CountPermit (r H : ℕ) (f g : α → Bool) (κ η : ℝ)
    (atWord : List Bool → List α → Comb M → Prop)
    (atStage : ℕ → Comb M → (ℝ → ℝ) → Prop) (job : Request α) : Prop :=
  ∀ N, atWord job.1 job.2.1 N →
    match job.2.2 with
    | none => ∃ s u, 0 < s ∧ s ≤ H ∧ atStage s N u ∧ ∀ t : ℝ, |t| ≤ 1 →
        rate f g t job.2.1 - κ * twoLoss f g job.2.1 - η * job.2.1.length ≤ u t
    | some j => ∃ L R, Axis r N L R ∧
        atWord (false :: job.1) (foldLeft job.2.1 j) L ∧
        atWord (true :: job.1) (foldRight job.2.1 j) R

/-- Propagate the guarantee simultaneously for all marker weights. -/
theorem count_of_menu {p : List Bool} {w : List α} {x : ℝ} {s : ℕ} {N : Comb M}
    {jobs : List (Request α)} (q : Menu f g p w x s jobs)
    (finish : ∀ {s N u}, atStage s N u →
      ∃ e L v, Tally r step N e L v ∧ (0 < s → 1 < L.length) ∧ L.length ≤ 2 ^ (s + d) ∧
        v 0 ≤ b ∧ (∀ t : ℝ, |t| ≤ 1 → u t - 2 * b * residual b d ≤ v t) ∧ ∀ p ∈ L, ok p.2)
    (go : ∀ j ∈ jobs, CountPermit r H f g κ η atWord atStage j) (hw : atWord p w N) :
    ∃ e L v, Tally r step N e L v ∧ 1 < L.length ∧ L.length ≤ 2 ^ (s + H + d) ∧
      v 0 ≤ b ∧ (∀ t : ℝ, |t| ≤ 1 →
        rate f g t w - κ * x - η * w.length - 2 * b * residual b d ≤ v t) ∧
      ∀ p ∈ L, ok p.2 := by
  induction q generalizing N with
  | stop p w =>
    obtain ⟨s, u, hs, hH, hz, he⟩ := go _ (List.mem_cons_self ..) _ hw
    obtain ⟨e, L, v, ha, hl, hj, hb, hv, ho⟩ := finish hz
    refine ⟨e, L, v, ha, hl hs, hj.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      hb, fun t ht ↦ ?_, ho⟩
    exact (sub_le_sub (he t ht) le_rfl).trans (hv t ht)
  | @split p w j x y s t us vs _ _ _ _ ih₁ ih₂ =>
    obtain ⟨L, R, hc, hl, hr⟩ := go _ (List.mem_cons_self ..) _ hw
    obtain ⟨e₁, L₁, v, a₁, l₁, j₁, b₁, h₁, o₁⟩ :=
      ih₁ (fun i hi ↦ go i (by simp [hi])) hl
    obtain ⟨e₂, L₂, u, a₂, l₂, j₂, b₂, h₂, o₂⟩ :=
      ih₂ (fun i hi ↦ go i (by simp [hi])) hr
    refine ⟨_, _, _, .cut hc a₁ a₂, ?_, ?_, by linarith only [b₁, b₂], ?_, ?_⟩
    · rw [List.length_map, List.length_append]
      omega
    · have m₁ := j₁.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show s + H + d ≤ max s t + H + d by omega))
      have m₂ := j₂.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show t + H + d ≤ max s t + H + d by omega))
      rw [List.length_map, List.length_append,
        show max s t + 1 + H + d = max s t + H + d + 1 by omega, pow_succ]
      omega
    · intro z hz
      linarith only [h₁ z hz, h₂ z hz, rate_split f g z w j,
        congrArg (fun n : ℝ ↦ η * n) (length_split w j)]
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (List.mem_append.mp hq).elim (o₁ q) (o₂ q)

end StatMech.Tiles.Diagram
