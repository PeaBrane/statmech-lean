module

public import StatMech.Percolation.Irregular.Charge
public import StatMech.Percolation.PowersOfTwo.Blocks

/-!
# Blocks with a margin

The set `rich R n ω` has the points whose cluster in the window of radius `R` has at least `n`
points. A block is studied in an interval that has a margin of `W` points on both sides of it. If
this interval lies in a larger one, then the clusters can only grow, so the loss of the block can
only decrease (`loss_pull_le`). Hence the mean loss `away` of a block in the middle of its own
interval bounds the mean loss of a block at any place of a longer interval, and also the probability
that this block is bad.

* `away_le_mean_loss`, `mean_loss_le_away`: the comparison of intervals.
* `away_add_le`: the step from one length to the next, for the mean losses `away`.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open Peapods.LongRange (Config)
open StatMech.Network (openBonds)
namespace StatMech.Excess
namespace Chain
open Hidden (prob prob_mono prob_le_div rates_nonneg)

variable {N M R n : ℕ}

/-! ### Points with a large cluster in their window -/

/-- The window of radius `R` around `x` lies in the interval, and the cluster of `x` in it has at
least `n` points. -/
def RichAt (R n : ℕ) {N : ℕ} (ω : IntervalEdge N → Bool) (x : ℕ) : Prop :=
  ∃ h : R ≤ x ∧ x + R < N, n ≤ size (interval (2 * R + 1))
    (openBonds (pull (x - R) (by omega : x - R + (2 * R + 1) ≤ N) ω)) (center R)

/-- The points whose cluster in the window of radius `R` has at least `n` points. -/
def rich (R n : ℕ) {N : ℕ} (ω : IntervalEdge N → Bool) : Finset (Fin N) := {x | RichAt R n ω x}

theorem mem_rich {ω : IntervalEdge N → Bool} {x : Fin N} : x ∈ rich R n ω ↔ RichAt R n ω x := by
  simp [rich]

theorem richAt_pull {a x : ℕ} (h : a + M ≤ N) (h₁ : R ≤ x) (h₂ : x + R < M)
    (ω : IntervalEdge N → Bool) : RichAt R n (pull a h ω) x ↔ RichAt R n ω (x + a) := by
  have he : pull (x - R) (by omega : x - R + (2 * R + 1) ≤ M) (pull a h ω) =
      pull (x + a - R) (by omega : x + a - R + (2 * R + 1) ≤ N) ω := by
    funext e
    refine congrArg ω (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
    · simp only [shiftEdge, shift]
      omega
  constructor
  · rintro ⟨_, hn⟩
    exact ⟨⟨by omega, by omega⟩, by rwa [he] at hn⟩
  · rintro ⟨_, hn⟩
    exact ⟨⟨h₁, h₂⟩, by rwa [he]⟩

/-- The windows of an interval of the line are windows of the line. -/
theorem richAt_see {x : ℕ} (a : ℤ) (h₁ : R ≤ x) (h₂ : x + R < N) (ω : Config 1) :
    RichAt R n (see a N ω) x ↔ ω ∈ Rich R n (a + x) := by
  have he : pull (x - R) (by omega : x - R + (2 * R + 1) ≤ N) (see a N ω) =
      see (a + x - R) (2 * R + 1) ω := by
    funext e
    have hz (i : ℕ) : a + ((i + (x - R) : ℕ) : ℤ) = a + x - R + (i : ℤ) := by omega
    exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (hz _) (hz _))
  constructor
  · rintro ⟨_, hn⟩
    rw [he] at hn
    exact hn
  · intro hn
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    rw [he]
    exact hn

/-- The set of these points depends only on the pairs of length at most `2 R`. -/
theorem rich_congr {L : ℕ} (hL : 2 * R < L) {ω ω' : IntervalEdge N → Bool}
    (h : ∀ e, separation e < L → ω e = ω' e) : rich R n ω = rich R n ω' := by
  ext x
  rw [mem_rich, mem_rich]
  refine exists_congr fun hx ↦ ?_
  have he : pull (x - R) (by omega : (x : ℕ) - R + (2 * R + 1) ≤ N) ω =
      pull (x - R) (by omega : (x : ℕ) - R + (2 * R + 1) ≤ N) ω' := by
    funext e
    refine h _ ?_
    rw [separation_shiftEdge]
    have := e.1.2.2
    unfold separation
    omega
  rw [he]

/-! ### Blocks in intervals of different length -/

theorem cnt_shift_le {A : Finset (Fin M)} {B : Finset (Fin N)} {a o h : ℕ} (ha : a + M ≤ N)
    (hAB : ∀ x : Fin M, o ≤ (x : ℕ) → (x : ℕ) < o + h → x ∈ A → shift a ha x ∈ B) :
    cnt A o h ≤ cnt B (a + o) h := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn (shift a ha) (fun x hx ↦ ?_)
    (shift_injective a ha).injOn)
  obtain ⟨hA, hs⟩ := mem_inter.mp hx
  obtain ⟨h₁, h₂⟩ := mem_seg.mp hs
  refine mem_coe.mpr (mem_inter.mpr ⟨hAB x h₁ h₂ hA, mem_seg.mpr ?_⟩)
  simp only [shift]
  omega

theorem cnt_shift {A : Finset (Fin M)} {B : Finset (Fin N)} {a o h : ℕ} (ha : a + M ≤ N)
    (ho : o + h ≤ M) (hAB : ∀ x : Fin M, o ≤ (x : ℕ) → (x : ℕ) < o + h →
      (x ∈ A ↔ shift a ha x ∈ B)) : cnt B (a + o) h = cnt A o h := by
  refine le_antisymm ?_ (cnt_shift_le ha fun x h₁ h₂ ↦ (hAB x h₁ h₂).mp)
  refine Nat.cast_le.mpr (card_le_card_of_surjOn (shift a ha) fun y hy ↦ ?_)
  obtain ⟨hB, hs⟩ := mem_inter.mp (mem_coe.mp hy)
  obtain ⟨h₁, h₂⟩ := mem_seg.mp hs
  have hx : (y : ℕ) - a < M := by omega
  have he : shift a ha ⟨y - a, hx⟩ = y := Fin.ext (by simp only [shift]; omega)
  refine ⟨⟨y - a, hx⟩, mem_coe.mpr (mem_inter.mpr ⟨?_, mem_seg.mpr ?_⟩), he⟩
  · refine (hAB _ ?_ ?_).mpr (by rwa [he]) <;> simp only <;> omega
  · simp only
    omega

variable {a o h : ℕ} {ω : IntervalEdge N → Bool}

/-- A block in the interior has the same points with a large cluster in both intervals. -/
theorem cnt_rich_pull (ha : a + M ≤ N) (h₁ : R ≤ o) (h₂ : o + h + R ≤ M) :
    cnt (rich R n ω) (a + o) h = cnt (rich R n (pull a ha ω)) o h := by
  refine cnt_shift ha (by omega) fun x h₃ h₄ ↦ ?_
  rw [mem_rich, mem_rich]
  exact richAt_pull ha (by omega) (by omega) ω

theorem held_pull_le (ha : a + M ≤ N) (h₁ : R ≤ o) (h₂ : o + h + R ≤ M) (x : Fin M) :
    held (interval M) (openBonds (pull a ha ω)) (rich R n (pull a ha ω)) x o h ≤
      held (interval N) (openBonds ω) (rich R n ω) (shift a ha x) (a + o) h := by
  refine cnt_shift_le ha fun y h₃ h₄ hy ↦ ?_
  obtain ⟨hr, hl⟩ := mem_inter.mp hy
  refine mem_inter.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, linked_pull (mem_filter.mp hl).2⟩⟩
  rw [mem_rich] at hr ⊢
  exact (richAt_pull ha (by omega) (by omega) ω).mp hr

/-- In a longer interval the loss of a block is smaller. -/
theorem loss_pull_le (ha : a + M ≤ N) (h₁ : R ≤ o) (h₂ : o + h + R ≤ M) :
    loss (interval N) (openBonds ω) (rich R n ω) (a + o) h ≤
      loss (interval M) (openBonds (pull a ha ω)) (rich R n (pull a ha ω)) o h := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [cnt_rich_pull ha h₁ h₂]
  refine sub_le_sub_left (Real.iSup_le (fun x ↦ (held_pull_le ha h₁ h₂ x).trans
    (held_le_iSup _ _ _)) ?_) _
  exact Real.iSup_nonneg fun x ↦ held_nonneg x _ _

/-! ### The mean loss of a block with a margin -/

/-- The mean loss of a block of length `h` with a margin of `W` points on both sides. -/
def away (K : ℕ → ℝ≥0) (R n W h : ℕ) : ℝ :=
  bitMean (fun e ↦ (rate K (h + 2 * W) e : ℝ)) fun ω ↦
    loss (interval (h + 2 * W)) (openBonds ω) (rich R n ω) W h

variable {K : ℕ → ℝ≥0} {W c : ℕ}

theorem away_nonneg (K : ℕ → ℝ≥0) (R n W h : ℕ) : 0 ≤ away K R n W h :=
  bitMean_nonneg (rates_nonneg _) fun _ ↦ loss_nonneg _ _

/-- A block with the margin `W` in a longer interval. -/
theorem mean_loss_le_away (hRW : R ≤ W) (h₁ : W ≤ c) (h₂ : c + h + W ≤ N) :
    bitMean (fun e ↦ (rate K N e : ℝ))
      (fun ω ↦ loss (interval N) (openBonds ω) (rich R n ω) c h) ≤ away K R n W h := by
  have ha : c - W + (h + 2 * W) ≤ N := by omega
  rw [away, ← bitMean_pull K (c - W) ha]
  refine bitMean_le (rates_nonneg _) fun ω ↦ ?_
  have := loss_pull_le (n := n) (ω := ω) ha hRW (by omega : W + h + R ≤ h + 2 * W)
  rwa [Nat.sub_add_cancel h₁] at this

/-- A block in an interval that is shorter than the margin. -/
theorem away_le_mean_loss (hN : N ≤ W) (h₁ : R ≤ o) (h₂ : o + h + R ≤ N) :
    away K R n W h ≤ bitMean (fun e ↦ (rate K N e : ℝ))
      (fun ω ↦ loss (interval N) (openBonds ω) (rich R n ω) o h) := by
  have ha : W - o + N ≤ h + 2 * W := by omega
  rw [away, ← bitMean_pull K (W - o) ha]
  refine bitMean_le (rates_nonneg _) fun ω ↦ ?_
  have := loss_pull_le (n := n) (ω := ω) ha h₁ h₂
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- The loss of a bad block with many points of `F`. -/
theorem le_loss_of_bad {E : Type*} {G : Network (Fin N) E} {A : Finset E} {F : Finset (Fin N)}
    {τ : ℝ} (hτ : 0 < τ) (hb : Bad τ G A F o h) :
    Joining.defect τ * (cnt F o h / h) ≤ loss G A F o h := by
  have hη := Joining.defect_le hτ
  have hs : ⨆ x, held G A F x o h ≤ (1 - Joining.defect τ) * cnt F o h :=
    Real.iSup_le (fun x ↦ (not_le.mp fun hx ↦ hb ⟨x, hx⟩).le)
      (mul_nonneg (by linarith) (cnt_nonneg _ _ _))
  rw [loss, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- A bad block with many points of `F` is unlikely if the mean loss is small. -/
theorem prob_bad_le {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν) (hh : 0 < h) (hRW : R ≤ W) (h₁ : W ≤ c)
    (h₂ : c + h + W ≤ N) {P : (IntervalEdge N → Bool) → Prop}
    (hP : ∀ ω, P ω → ν * h ≤ cnt (rich R n ω) c h) :
    prob (rate K N) (fun ω ↦ P ω ∧ Bad τ (interval N) (openBonds ω) (rich R n ω) c h) ≤
      away K R n W h / (Joining.defect τ * ν) := by
  have hη := Joining.defect_pos τ
  refine (prob_le_div (f := fun ω ↦ loss (interval N) (openBonds ω) (rich R n ω) c h)
    (fun ω ↦ loss_nonneg _ _) (mul_pos hη hν) fun ω hω ↦ ?_).trans
      (div_le_div_of_nonneg_right (mean_loss_le_away hRW h₁ h₂) (mul_pos hη hν).le)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hη.le) (le_loss_of_bad hτ hω.2)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hh)]
  exact hP ω hω.1

/-! ### The recursion for the mean losses -/

/-- **The step from one length to the next.** The mean loss of a block of length `2 m 2 ^ Γ` is at
most `X (1 + ε)`, up to small terms, if `X` bounds the mean losses for the lengths
`2 m, 4 m, …, m 2 ^ Γ`. -/
theorem away_add_le {Γ m L : ℕ} {β : ℝ≥0} {τ ϑ μ X : ℝ} (hRL : 2 * R < L) (hRW : R ≤ W)
    (H : ∀ N, Setting N Γ m L (fun ω ↦ rich R n ω) β τ ϑ) (hΓ : 0 < Γ)
    (hK : ∀ d, L ≤ d → 4 / 3 * β / (d : ℝ) ^ 2 ≤ K d) (hμ : 0 < μ) (hLμ : 2 * L ≤ μ ^ 2 / 2 * m)
    (hβμ : 1 ≤ β * μ) (hβm : (β : ℝ) ≤ m)
    (hX : ∀ b < Γ, away K R n W (m * 2 ^ (Γ - b)) ≤ X) :
    away K R n W (m * 2 ^ Γ + m * 2 ^ Γ) ≤ X +
      prob (rate K (m * 2 ^ Γ + m * 2 ^ Γ + 2 * W)) (fun ω ↦ ¬Regular (rich R n ω) ϑ m Γ W) +
      (4 * μ + 144 / (√(β * μ) * μ ^ 2) + 72 * Real.exp (-(τ ^ 2 / 16 * β))) *
        (X / (Joining.defect τ * (99 / 100 * ϑ))) +
      (3 * Real.exp (-(τ ^ 2 / 16 * β))) ^ Γ := by
  set N := m * 2 ^ Γ + m * 2 ^ Γ + 2 * W with hN
  have H' := H N
  have hm := H'.pos
  have hτ := H'.τ_pos
  have hϑ : 0 < ϑ := by linarith [H'.τ_le]
  have hX₀ : 0 ≤ X := (away_nonneg _ _ _ _ _).trans (hX 0 hΓ)
  have hη := Joining.defect_pos τ
  have hν : 0 < 99 / 100 * ϑ := by positivity
  have key := mean_loss_le (c := W) (K := K) (B := X / (Joining.defect τ * (99 / 100 * ϑ))) H' hΓ
    (by omega) hK hμ hLμ hβμ hβm (by positivity) fun w b hb i ↦ ?_
  · refine key.trans ?_
    have h₁ := mean_loss_le_away (K := K) (n := n) (N := N) hRW le_rfl
      (by omega : W + m * 2 ^ Γ + W ≤ N)
    have h₂ := mean_loss_le_away (K := K) (n := n) (N := N) (c := W + m * 2 ^ Γ) hRW (by omega)
      (by omega : W + m * 2 ^ Γ + m * 2 ^ Γ + W ≤ N)
    have h₃ := hX 0 hΓ
    rw [Nat.sub_zero] at h₃
    linarith
  · have hh : 0 < m * 2 ^ (Γ - b) := by positivity
    obtain ⟨h₁, h₂⟩ := start_bounds (m := m) (c := W) (w := w) hb.le
    rw [len_eq_two hb, len_eq_two hΓ, Nat.sub_zero] at h₂
    refine (prob_bad_le (P := fun ω ↦ Regular (rich R n ω) ϑ m Γ W) hτ hν hh hRW ?_ ?_
      fun ω hω ↦ ?_).trans (div_le_div_of_nonneg_right (hX b hb) (mul_pos hη hν).le)
    · exact h₁.trans (Nat.le_add_right _ _)
    · unfold side
      split_ifs <;> omega
    · rw [mul_assoc]
      cases i
      · simpa [side] using (hω.half (w := w) hm hb (show 0 < 2 by norm_num)).1
      · simpa [side] using (hω.half (w := w) hm hb (show 1 < 2 by norm_num)).1

end Chain
end StatMech.Excess
