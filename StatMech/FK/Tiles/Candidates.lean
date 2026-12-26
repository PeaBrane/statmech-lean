module

public import StatMech.FK.Tiles.Extraction
public import StatMech.FK.Tiles.DeepRuns
public import StatMech.FK.Tiles.Abscissa

/-!
# The rate of copies in deep runs and in the target residue class

After choosing a largest class in a terminal word, use all pairs of a deep center and a
successful abscissa, with the rate of that class. This computes the lower bound in the
terminal case of `Diagram.Permit`. It is a count of candidate copies. Clearances and the
identification of these candidates with favorable insertions are geometric requirements.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Fold

variable {α : Type*} (f g : α → Bool) (ρ : ℝ) (w : List α)

/-- Rate of one copy of the selected class, zero if neither marker is selected. -/
def chosenRate : ℝ :=
  let r := fun a ↦ !(f a || g a)
  if max (marked g w) (marked r w) ≤ marked f w then 1 + ρ
  else if marked r w ≤ marked g w then 1 - ρ else 0

variable {ρ f g}

theorem chosenRate_mem (hρ : |ρ| ≤ 1) : chosenRate f g ρ w ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨hp, hm⟩ := abs_le.mp hρ
  simp only [chosenRate, Set.mem_Icc]
  split_ifs <;> constructor <;> linarith

private theorem marked_nonneg (f : α → Bool) : 0 ≤ marked f w := Nat.cast_nonneg _

theorem rate_le_chosen (hfg : ∀ a, f a = true → g a = false) (hρ : |ρ| ≤ 1) :
    rate f g ρ w ≤ chosenRate f g ρ w * w.length + 2 * twoLoss f g w := by
  have hp := marked_partition f g hfg w
  have hm := marked_nonneg w (fun a ↦ !(f a || g a))
  have hf := marked_nonneg w f
  have hg := marked_nonneg w g
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hρ
  have h₁ := mul_le_mul_of_nonneg_right (by linarith : 1 + ρ ≤ 2) hf
  have h₂ := mul_le_mul_of_nonneg_right (by linarith : 1 - ρ ≤ 2) hg
  rw [← largest_loss]
  unfold largest chosenRate rate
  dsimp only
  split
  · linarith [mul_nonneg (by linarith : 0 ≤ 1 + ρ)
      (show 0 ≤ (w.length : ℝ) - marked f w by linarith)]
  split
  · linarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ)
      (show 0 ≤ (w.length : ℝ) - marked g w by linarith)]
  linarith

/-- The error allowance for losing a minority cell and up to `2*k` neighbors. -/
def runCost (k : ℕ) : ℝ := 2 + 2 * (2 * (k : ℝ) + 1)

/-- In units of the counts before the final folds. `φ` is the failed fraction of abscissas. -/
def candidateRate (f g : α → Bool) (ρ φ : ℝ) (k d : ℕ) (w : List α) : ℝ :=
  chosenRate f g ρ w * (w.length - outerMiss (largest f g w) k d w) * (1 - φ)

/-- Uniformly over terminal words, even though the positions of the minority cells and
the chosen marker may depend on the word. -/
theorem candidateRate_ge (hfg : ∀ a, f a = true → g a = false) (hρ : |ρ| ≤ 1)
    {k d : ℕ} {η φ : ℝ} (hd : 2 * k / (2 : ℝ) ^ d ≤ η / 4)
    (hφ : 0 ≤ φ) (hη : φ ≤ η / 4) :
    rate f g ρ w - runCost k * twoLoss f g w - η * w.length ≤
      candidateRate f g ρ φ k d w := by
  by_cases hw : w.length = 0
  · simp [List.length_eq_zero_iff.mp hw, candidateRate, rate, twoLoss, marked]
  have hm : 1 ≤ (w.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
  have ht := outerMiss_le (largest f g w) k d w
  rw [largest_loss] at ht
  let m := outerMiss (largest f g w) k d w
  let z := chosenRate f g ρ w
  have hn : 0 ≤ m := by unfold m outerMiss; positivity
  obtain ⟨hz, hz'⟩ := chosenRate_mem (f := f) (g := g) w hρ
  have hη' : 0 ≤ η / 4 := hφ.trans hη
  have herr : z * m + z * w.length * φ ≤
      2 * ((2 * k + 1) * twoLoss f g w) + η * w.length := by
    have hzm : z * m ≤ 2 * m := mul_le_mul_of_nonneg_right hz' hn
    have hc : z * φ ≤ 2 * (η / 4) := mul_le_mul hz' hη hφ zero_le_two
    change m ≤ _ at ht
    linarith only [hzm, ht, hd, mul_le_mul_of_nonneg_left hm hη',
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) w.length)]
  have hi : 0 ≤ z * m * φ := mul_nonneg (mul_nonneg hz hn) hφ
  unfold runCost candidateRate
  dsimp only [z, m] at herr hi
  linarith only [herr, hi, rate_le_chosen w hfg hρ]

/-- The actual fraction of failed abscissas. -/
def failedFraction (A H width x₀ : ℝ) (cuts : List ℝ) : ℝ :=
  (abscissaMisses A H width (abscissas x₀ cuts) : ℝ) / 2 ^ cuts.length

/-- A common number of vertical folds can be fixed before the run depth `k`.
For every such `k`, a common number of end folds then suffices for all terminal words. -/
theorem candidate_schedule (hfg : ∀ a, f a = true → g a = false) (hρ : |ρ| ≤ 1)
    {H width η gap : ℝ} (hH : 0 < H) (hw : 0 < width) (hη : 0 < η) (hgap : 0 < gap) :
    ∃ n : ℕ, 0 < n ∧ ∀ x₀ A : ℝ,
      ∃ (cuts : List ℝ) (m : ℝ), cuts.length = n ∧ RightCuts x₀ H gap cuts m ∧
        (∃ j : ℤ, m + x₀ = 2 * A + j * (2 * H)) ∧
        ∀ k : ℕ, ∃ d : ℕ, ∀ w : List α,
          rate f g ρ w - runCost k * twoLoss f g w - η * w.length ≤
            candidateRate f g ρ (failedFraction A H width x₀ cuts) k d w := by
  obtain ⟨n, hn, h⟩ := abscissa_concentration H width (η / 4) hH hw (by positivity) gap hgap
  refine ⟨n, hn, fun x₀ A ↦ ?_⟩
  obtain ⟨cs, m, hc, hr, hr', hmiss⟩ := h x₀ A
  refine ⟨cs, m, hc, hr, hr', fun k ↦ ?_⟩
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (2 * (k : ℝ) / (η / 4)) one_lt_two
  refine ⟨d, fun w ↦ candidateRate_ge w hfg hρ ?_ ?_ ?_⟩
  · rw [div_le_iff₀ (by positivity), mul_comm (η / 4)]
    exact ((div_lt_iff₀ (by positivity : 0 < η / 4)).mp hd).le
  · unfold failedFraction
    positivity
  · simp only [length_abscissas, Nat.cast_pow, Nat.cast_ofNat] at hmiss
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ cs.length)).mpr hmiss.le

end StatMech.Tiles.Fold
