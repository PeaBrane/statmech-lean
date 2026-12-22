module

public import StatMech.Percolation.CriticalDensity.Cut

/-!
# Two different dense clusters next to a cut are unlikely

Suppose two different internal clusters of an interval are dense in the blocks just left and just
right of a cut. By the ceiling every dense internal cluster of the left part lies in the first one
and every dense internal cluster of the right part in the second one. So no open pair joins the
dense pieces of the two parts.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open StatMech.Network (openBonds)
open Peapods.LongRange (Config Pair)
namespace StatMech.Excess.Interface

variable {K : ℕ → ℝ≥0} {N : ℕ}

/-- Two different clusters have at least `s` points in each of the blocks `x - 1 - p` and `x + p`,
respectively, with `g ≤ p < A`. -/
def Crossing (N L x g A : ℕ) (s : ℝ) {γ : Type*} (κ : Fin N → γ) : Prop :=
  ∃ z z', κ z ≠ κ z' ∧ ∀ p, g ≤ p → p < A → s ≤ (cls κ z ∩ blk N L 0 (x - 1 - p)).card ∧
    s ≤ (cls κ z' ∩ blk N L 0 (x + p)).card

/-- Points linked in a part of an interval are linked in the interval. -/
theorem label_shift {n a : ℕ} {ω : Config 1} (h : a + n ≤ N) {u v : Fin n}
    (huv : label n (see a n ω) u = label n (see a n ω) v) :
    label N (see 0 N ω) (shift a h u) = label N (see 0 N ω) (shift a h v) := by
  have h₁ : (interval n).Linked (openBonds (see a n ω)) u v := huv
  rw [← pull_see h (a := 0) (by omega)] at h₁
  exact linked_pull h₁

/-- A dense piece of a part of the interval lies in the dense cluster of the same block. -/
theorem label_of_mem_piece {A₀ L n a i j : ℕ} {s : ℝ} {ω : Config 1} (h : a + n ≤ N)
    (hblk : ∀ v : Fin n, v ∈ blk n L 0 i → shift a h v ∈ blk N L 0 j) (hA : A₀ ≤ s)
    (hc : ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) < 2 * s) {z : Fin N}
    (hz : s ≤ (cls (label N (see 0 N ω)) z ∩ blk N L 0 j).card) {u : Fin n}
    (hu : u ∈ piece n L s (see a n ω) i) :
    label N (see 0 N ω) (shift a h u) = label N (see 0 N ω) z := by
  obtain ⟨-, v, hv, hvu⟩ := mem_piece hu
  refine (label_shift h hvu).symm.trans (eq_of_dense hA (hv.trans (Nat.cast_le.mpr ?_)) hz hc)
  refine card_le_card_of_injOn (shift a h) (fun w hw ↦ ?_) (shift_injective a h).injOn
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hw
  exact mem_inter.mpr ⟨mem_cls.mpr (label_shift h (mem_cls.mp h₁)), hblk w h₂⟩

variable {X Y : ℕ}

/-- An open pair across the cut links its ends. -/
theorem label_of_open_cross {ω : Config 1} (hN : X + Y ≤ N) {u : Fin X} {w : Fin Y}
    (h : ω (cross X u w) = true) :
    label N (see 0 N ω) (shift 0 (by omega) u) = label N (see 0 N ω) (shift X hN w) := by
  have hu := u.2
  have hlt : shift 0 (by omega : 0 + X ≤ N) u < shift X hN w := by
    change (u : ℕ) + 0 < (w : ℕ) + X
    omega
  refine (interval N).edge_linked _ (e := ⟨(_, _), hlt⟩) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  rw [← h]
  change ω s(point (0 + (((u : ℕ) + 0 : ℕ) : ℤ)), point (0 + (((w : ℕ) + X : ℕ) : ℤ))) =
    ω s(point (u : ℕ), point ((X : ℤ) + (w : ℕ)))
  exact congrArg ω (congrArg₂ (fun x y ↦ s(point x, point y)) (by omega) (by omega))

/-- On the ceiling, a crossing closes all pairs between the dense pieces of the two parts. -/
theorem closed_of_crossing {A₀ L x g A : ℕ} {s : ℝ} {ω : Config 1} (hL : 0 < L) (hN : X + Y = N)
    (hX : X = x * L) (hA : A₀ ≤ s)
    (hc : ∀ j, ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) < 2 * s)
    (h : Crossing N L x g A s (label N (see 0 N ω))) :
    ∀ u ∈ leftPieces X L x g A s (see 0 X ω), ∀ w ∈ rightPieces Y L g A s (see X Y ω),
      ω (cross X u w) = false := by
  obtain ⟨z, z', hne, hd⟩ := h
  intro u hu w hw
  obtain ⟨p, hp, hu⟩ := mem_biUnion.mp hu
  obtain ⟨r, hr, hw⟩ := mem_biUnion.mp hw
  have hp := mem_Ico.mp hp
  have hr := mem_Ico.mp hr
  by_contra hopen
  have hopen := Bool.eq_true_of_not_eq_false hopen
  have h₁ : label N (see 0 N ω) (shift 0 (by omega) u) = label N (see 0 N ω) z := by
    refine label_of_mem_piece (a := 0) (by omega) (fun v hv ↦ ?_) hA (hc _) (hd p hp.1 hp.2).1 hu
    have := mem_blk.mp hv
    exact mem_blk.mpr (by simpa [shift] using this)
  have h₂ : label N (see 0 N ω) (shift X hN.le w) = label N (see 0 N ω) z' := by
    refine label_of_mem_piece hN.le (fun v hv ↦ ?_) hA (hc _) (hd r hr.1 hr.2).2 hw
    have := mem_blk.mp hv
    refine mem_blk.mpr ?_
    simp only [shift, hX, add_zero] at this ⊢
    rw [Nat.add_mul_div_right _ _ hL, this, add_comm]
  exact hne (h₁.symm.trans ((label_of_open_cross hN.le hopen).trans h₂))

/-- The probability of a crossing on the ceiling. -/
theorem lineLaw_crossing_le {A₀ L x y g A M R₀ : ℕ} {b t δ : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hKb : ∀ d : ℕ, R₀ ≤ d → b ≤ (d : ℝ) ^ 2 * K d) (hL : 0 < L) (hR₀ : R₀ ≤ L)
    (hN : N = (x + y) * L) (hg : 1 ≤ g) (hgA : g ≤ A) (hAx : A ≤ x) (hAy : A ≤ y)
    (hA : A₀ ≤ t * L)
    (hx : (lineLaw K).real {ω | ¬unfilled (x * L) L (t * L) x (see 0 (x * L) ω) ≤ M} ≤ δ)
    (hy : (lineLaw K).real {ω | ¬unfilled (y * L) L (t * L) y (see 0 (y * L) ω) ≤ M} ≤ δ) :
    (lineLaw K).real {ω | (∀ j, ((big (label N (see 0 N ω)) A₀ (blk N L 0 j)).card : ℝ) <
      2 * (t * L)) ∧ Crossing N L x g A (t * L) (label N (see 0 N ω))} ≤
      2 * δ + Real.exp (-(b * t ^ 2 * (Real.log (A / (2 * (g + 1))) - 1 - 2 * M / g))) := by
  have hcut := lineLaw_cut_le (X := x * L) (Y := y * L) (M := M) hb ht hKb hL hR₀ rfl hg hgA hAx hAy
  have hy' : (lineLaw K).real
      {ω | ¬unfilled (y * L) L (t * L) y (see ((x * L : ℕ) : ℤ) (y * L) ω) ≤ M} ≤ δ :=
    (lineLaw_see_eq K _ 0 (y * L) fun ξ ↦ ¬unfilled (y * L) L (t * L) y ξ ≤ M).trans_le hy
  set S₁ := {ω : Config 1 | ¬unfilled (x * L) L (t * L) x (see 0 (x * L) ω) ≤ M}
  set S₂ := {ω : Config 1 | ¬unfilled (y * L) L (t * L) y (see ((x * L : ℕ) : ℤ) (y * L) ω) ≤ M}
  rw [two_mul δ]
  refine le_trans (measureReal_mono (s₂ := S₁ ∪ S₂ ∪ _) (fun ω hω ↦ ?_) (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add hx hy')) hcut))
  by_cases h₁ : ω ∈ S₁
  · exact Or.inl (Or.inl h₁)
  by_cases h₂ : ω ∈ S₂
  · exact Or.inl (Or.inr h₂)
  exact Or.inr ⟨⟨not_not.mp h₁, not_not.mp h₂⟩,
    closed_of_crossing hL (by rw [hN, Nat.add_mul]) rfl hA hω.1 hω.2⟩

/-! ### Few interfaces leave few unfilled blocks -/

theorem cell_eq_blk {L m : ℕ} (hL : 0 < L) (hm : 0 < m) (i : ℕ) :
    cell (m * L) m i = blk (m * L) L 0 i := by
  ext x
  rw [mem_blk, add_zero, Nat.div_eq_iff hL, cell, mem_filter]
  have h₁ : i * (m * L) = m * (i * L) := by ring
  have h₂ : (i + 1) * (m * L) = m * (i * L + L) := by ring
  rw [h₁, h₂, mul_le_mul_iff_of_pos_left hm, mul_lt_mul_iff_of_pos_left hm]
  simp only [mem_univ, true_and]
  omega

theorem unfilled_le_of_few {L m M : ℕ} {t t' : ℝ} {ω : Config 1} (hL : 0 < L) (hm : 0 < m)
    (ht : t ≤ t') (h : FewInterfaces (m * L) m M t' ω) :
    unfilled (m * L) L (t * L) m (see 0 (m * L) ω) ≤ M := by
  obtain ⟨f, h₁, -⟩ := h
  refine (card_le_card fun i hi ↦ ?_).trans h₁
  obtain ⟨hi, hne⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, fun h ↦ hne ⟨f i, ?_⟩⟩
  have hi := mem_range.mp hi
  have hc : (cell (m * L) m i).card = L := by
    rw [card_cell hm hi]
    have hs (j : ℕ) : start (m * L) m j = j * L := by
      refine le_antisymm ((start_le_iff hm _ _).mpr (le_of_eq (by ring))) ?_
      have := (start_le_iff (n := m * L) hm j _).mp le_rfl
      exact Nat.le_of_mul_le_mul_left (by rwa [show m * (j * L) = j * (m * L) by ring]) hm
    rw [hs, hs, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  unfold Fills at h
  rw [hc, cell_eq_blk hL hm] at h
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans h

/-- If an interval has few interfaces with high probability, it has few unfilled blocks. -/
theorem lineLaw_unfilled_le {L m M : ℕ} {t t' δ : ℝ} (hL : 0 < L) (hm₀ : 0 < m) (ht : t ≤ t')
    (h : 1 - δ ≤ (lineLaw K).real {ω | FewInterfaces (m * L) m M t' ω}) :
    (lineLaw K).real {ω | ¬unfilled (m * L) L (t * L) m (see 0 (m * L) ω) ≤ M} ≤ δ := by
  have hm : MeasurableSet {ω : Config 1 | unfilled (m * L) L (t * L) m (see 0 (m * L) ω) ≤ M} :=
    measurableSet_see 0 (m * L) fun ξ ↦ unfilled (m * L) L (t * L) m ξ ≤ M
  have h₁ := probReal_compl_eq_one_sub (μ := lineLaw K) hm
  have h₂ := h.trans (measureReal_mono (μ := lineLaw K)
    (s₂ := {ω | unfilled (m * L) L (t * L) m (see 0 (m * L) ω) ≤ M})
    (fun ω hω ↦ unfilled_le_of_few hL hm₀ ht hω) (measure_ne_top _ _))
  refine h₁.trans_le ?_
  linarith

end StatMech.Excess.Interface
