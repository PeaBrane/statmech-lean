module

public import StatMech.FK.Tiles.Templates
public import StatMech.FK.Tiles.TwoLabels
public import StatMech.FK.Tiles.Inventory

/-!
# A finite menu of folds for two markers

Choose the cuts of the word before choosing a mesh. The two labels have rates 1 + ρ and
1 − ρ. At a terminal word one may still perform whole-word folds and abscissa folds.
Each such step retains the copies on one side and sends the empty inventory to the other.

The geometric hypotheses below are local. They ask for the indicated axis cut of each
accessible configuration, and for an inventory of separated copies at the end. The real
cuts, their clearances, and the diagonal extraction estimates have to be supplied separately.
-/

@[expose] public section
noncomputable section

namespace StatMech.Tiles

namespace Fold

variable {α : Type*} {f g : α → Bool} {w : List α} {x : ℝ}

/-- A branch history (latest choice first), the word there and the requested interior
cut, or `none` to begin the final folds. -/
abbrev Request (α : Type*) := List Bool × List α × Option ℕ

/-- The requests, depth and expected loss of a finite plan. -/
inductive Menu (f g : α → Bool) :
    List Bool → List α → ℝ → ℕ → List (Request α) → Prop
  | stop (p : List Bool) (w : List α) :
      Menu f g p w (twoLoss f g w) 0 [(p, w, none)]
  | split {p w j x y s t us vs} (hj : 0 < j) (hj' : j < w.length)
      (hl : Menu f g (false :: p) (foldLeft w j) x s us)
      (hr : Menu f g (true :: p) (foldRight w j) y t vs) :
      Menu f g p w ((x + y) / 2) (max s t + 1) ((p, w, some j) :: us ++ vs)

theorem Plan.menu (h : Plan (twoLoss f g) w x) (p : List Bool) :
    ∃ s jobs, Menu f g p w x s jobs := by
  induction h generalizing p with
  | stop => exact ⟨_, _, .stop _ _⟩
  | split hj hj' _ _ ih₁ ih₂ =>
    obtain ⟨s, us, hl⟩ := ih₁ (false :: p)
    obtain ⟨t, vs, hr⟩ := ih₂ (true :: p)
    exact ⟨_, _, .split hj hj' hl hr⟩

/-- The total rate of the marker cells in a word. -/
def rate (f g : α → Bool) (ρ : ℝ) (w : List α) : ℝ :=
  (1 + ρ) * marked f w + (1 - ρ) * marked g w

theorem rate_split (f g : α → Bool) (ρ : ℝ) (w : List α) (j : ℕ) :
    rate f g ρ (foldLeft w j) + rate f g ρ (foldRight w j) = 2 * rate f g ρ w := by
  unfold rate
  linarith [congrArg (fun z : ℝ ↦ (1 + ρ) * z) (marked_split f w j),
    congrArg (fun z : ℝ ↦ (1 - ρ) * z) (marked_split g w j)]

/-- A fixed menu for two original copies. The loss budget accommodates a cost of κ for
every minority cell, as well as an error η per cell from the last folds. -/
theorem exists_menu (hfg : ∀ a, f a = true → g a = false)
    (hf : marked f w = 1) (hg : marked g w = 1)
    (ρ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ η > 0, ∀ κ : ℝ, 0 ≤ κ → ∃ x s jobs, Menu f g [] w x s jobs ∧
      2 - c₀ / 4 ≤ rate f g ρ w - κ * x - η * w.length := by
  let η := c₀ / (8 * (w.length + 1))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, fun κ hκ ↦ ?_⟩
  let ε := η / (κ + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨x, h, hx⟩ := purifyTwo f g hfg w hε
  obtain ⟨s, jobs, hu⟩ := h.menu []
  refine ⟨x, s, jobs, hu, ?_⟩
  have he : η * (8 * (w.length + 1)) = c₀ := div_mul_cancel₀ _ (by positivity)
  have he' : ε * (κ + 1) = η := div_mul_cancel₀ _ (by positivity)
  rw [rate, hf, hg]
  linarith [mul_le_mul_of_nonneg_left hx hκ, congrArg (fun u : ℝ ↦ u * w.length) he',
    mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) w.length)]

end Fold

namespace Diagram

open Fold

variable {M : ℕ} [NeZero M] {r b d : ℕ} {N L R : Comb M}
  {live : ℕ → Comb M → ℕ → ℝ → Prop}

/-- One actual preliminary cut with its two reflected combinations. -/
inductive Axis (r : ℕ) (N : Comb M) : Comb M → Comb M → Prop
  | cut {A B : Comb M} (axis : Bool) (k : ZMod M) (hN : N.Perm (A.join axis k B))
      (hk : ∀ p ∈ N ++ A ++ B, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1)
      (hA : ∀ p ∈ A, ∀ q ∈ A, p.2.Agree r axis k q.2)
      (hB : ∀ p ∈ B, ∀ q ∈ B, p.2.Agree r axis k q.2) :
      Axis r N (A.join axis k (A.reflect axis k)) ((B.reflect axis k).join axis k B)

omit [NeZero M] in
theorem Axis.combine {s t : ℕ} {v w : ℝ} (h : Axis r N L R)
    (hl : Template r b d live s L v) (hr : Template r b d live t R w) :
    Template r b d live (max s t + 1) N ((v + w) / 2) := by
  cases h with
  | cut axis k hN hk hA hB => exact .split axis k hN hk hA hB hl hr

/-- Each final fold doubles the required total on the surviving side. The discarded side
has no favorable copies. The terminal instruction supplies the actual ordered inventory
through `live`. -/
structure FinalFolds (r b d : ℕ) (live : ℕ → Comb M → ℕ → ℝ → Prop)
    (atStage : ℕ → Comb M → ℝ → Prop) : Prop where
  done : ∀ {N u}, atStage 0 N u → ∃ k, k ≤ b ∧ live d N k u
  next : ∀ {s N u}, atStage (s + 1) N u → ∃ L R, Axis r N L R ∧
    ((atStage s L (2 * u) ∧ live d R 0 0) ∨ (live d L 0 0 ∧ atStage s R (2 * u)))

variable {atStage : ℕ → Comb M → ℝ → Prop}

omit [NeZero M] in
theorem FinalFolds.template {s : ℕ} {u : ℝ} (h : FinalFolds r b d live atStage)
    (z : atStage s N u) : Template r b d live s N u := by
  induction s generalizing N u with
  | zero =>
    obtain ⟨_, hk, hl⟩ := h.done z
    exact .ready hk hl
  | succ s ih =>
    obtain ⟨L, R, hc, h'⟩ := h.next z
    rcases h' with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simpa using hc.combine (ih hl) (.ready (Nat.zero_le b) hr)
    · simpa using hc.combine (.ready (Nat.zero_le b) hl) (ih hr)

variable {α : Type*} {f g : α → Bool} {ρ κ η : ℝ} {H : ℕ}
  {atWord : List Bool → List α → Comb M → Prop}

/-- The local geometric requirement at one requested word. The first case is a bound on
how many copies are lost at the ends, near minority cells or outside the target residue.
The second is the ability to make the requested cut with the correct child words. -/
def Permit (r H : ℕ) (f g : α → Bool) (ρ κ η : ℝ)
    (atWord : List Bool → List α → Comb M → Prop) (atStage : ℕ → Comb M → ℝ → Prop)
    (job : Request α) : Prop :=
  ∀ N, atWord job.1 job.2.1 N →
    match job.2.2 with
    | none => ∃ s u, 0 < s ∧ s ≤ H ∧ atStage s N u ∧
        rate f g ρ job.2.1 - κ * twoLoss f g job.2.1 - η * job.2.1.length ≤ u
    | some j => ∃ L R, Axis r N L R ∧
        atWord (false :: job.1) (foldLeft job.2.1 j) L ∧
        atWord (true :: job.1) (foldRight job.2.1 j) R

omit [NeZero M] in
/-- Realize a fixed menu by actual cuts, keeping a bound on the depth and the rate. -/
theorem template_of_menu {p : List Bool} {w : List α} {x : ℝ} {s : ℕ}
    {jobs : List (Request α)} (q : Menu f g p w x s jobs)
    (h : FinalFolds r b d live atStage)
    (go : ∀ j ∈ jobs, Permit r H f g ρ κ η atWord atStage j) (hw : atWord p w N) :
    ∃ t u, Template r b d live t N u ∧ 0 < t ∧ t ≤ s + H ∧
      rate f g ρ w - κ * x - η * w.length ≤ u := by
  induction q generalizing N with
  | stop p w =>
    obtain ⟨s, u, hs, hH, hz, he⟩ := go _ (List.mem_cons_self ..) _ hw
    exact ⟨_, _, h.template hz, hs, by omega, he⟩
  | @split p w j x y s t us vs _ _ _ _ ih₁ ih₂ =>
    obtain ⟨L, R, hc, hl, hr⟩ := go _ (List.mem_cons_self ..) _ hw
    obtain ⟨s', v, hv, _, hv', hev⟩ :=
      ih₁ (fun i hi ↦ go i (by simp [hi])) hl
    obtain ⟨t', u, hu, _, hu', heu⟩ :=
      ih₂ (fun i hi ↦ go i (by simp [hi])) hr
    refine ⟨_, _, hc.combine hv hu, by omega, by omega, ?_⟩
    linarith only [hev, heu, rate_split f g ρ w j,
      congrArg (fun z : ℝ ↦ η * z) (length_split w j)]

end Diagram
end StatMech.Tiles
