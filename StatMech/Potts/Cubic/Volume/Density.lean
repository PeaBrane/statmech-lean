module

public import StatMech.Potts.Cubic.Volume.Boxes

/-!
# Wired order without free arms forces a gap between the mean numbers of open edges

Count the sites of a box that are joined to distance `r` inside their own window. One more open
edge changes this count by at most the number of windows that contain it, so a large multiple of
the number of open edges minus the count is increasing. Comparing its free and wired means gives
the gap, which is proportional to the volume.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Volume

theorem expect_sum {Ω ι : Type*} [Fintype Ω] (μ : Weight Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    (μ.expect fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [Weight.expect_prob, mul_sum]
  exact sum_comm

theorem expect_const_mul {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (a : ℝ) (f : Ω → ℝ) :
    (μ.expect fun x ↦ a * f x) = a * μ.expect f := μ.expect_smul a f

variable {d L r : ℕ}

/-- Edges of the box with both ends within sup distance `r` of `x`. -/
def window (L r : ℕ) (x : Site d) : Finset (bonds d L) :=
  univ.filter fun e ↦ e.1.2 - x ∈ box d r ∧ e.1.2 + dir e.1.1 - x ∈ box d r

/-- Connection from `x` to sup distance `r` using only the edges in its window. -/
def Exits (r : ℕ) (x : box d L) (A : Finset (bonds d L)) : Prop :=
  ∃ y : box d L, y.1 - x.1 ∉ inner d r ∧ (freeNet d L).Linked (A ∩ window L r x.1) x y

theorem mem_window {x : Site d} {e : bonds d L} :
    e ∈ window L r x ↔ e.1.2 - x ∈ box d r ∧ e.1.2 + dir e.1.1 - x ∈ box d r := by
  simp [window]

theorem card_windows_le (X : Finset (box d L)) (e : bonds d L) :
    #(X.filter fun x ↦ e ∈ window L r x.1) ≤ #(box d r) :=
  card_le_card_of_injOn (fun x ↦ e.1.2 - x.1)
    (fun _ hx ↦ (mem_window.mp (mem_filter.mp (mem_coe.mp hx)).2).1)
    fun _ _ _ _ h ↦ Subtype.ext (sub_right_injective h)

/-- In a wired box, a site at distance at least `r` from the faces that is joined to them leaves
its window. -/
theorem exits_of_linked (hr : 0 < r) {x : box d L} (hx : ∀ i, (x.1 i).natAbs + r ≤ L)
    {A : Finset (bonds d L)} (h : (wiredNet d L).Linked A (collapse d L x.1) none) :
    Exits r x A := by
  by_contra hn
  have hn' (y : box d L) (hy : (freeNet d L).Linked (A ∩ window L r x.1) x y) :
      y.1 - x.1 ∈ inner d r := by
    by_contra hy'
    exact hn ⟨y, hy', hy⟩
  let c : Option (inner d L) → Prop := fun u ↦ u.elim False fun z ↦
    (freeNet d L).Linked (A ∩ window L r x.1) x ⟨z.1, (mem_filter.mp z.2).1⟩
  have hc (y : box d L) : c (collapse d L y.1) ↔
      (freeNet d L).Linked (A ∩ window L r x.1) x y := by
    by_cases hy : y.1 ∈ inner d L
    · rw [collapse_some hy]
      rfl
    · rw [collapse_none.mpr hy]
      refine ⟨False.elim, fun hl ↦ hy (mem_inner.mpr fun i ↦ ?_)⟩
      have := mem_inner.mp (hn' y hl) i
      have := hx i
      simp only [Pi.sub_apply] at *
      omega
  have hstep {u v : Site d} (i : Fin d) (hu : u - x.1 ∈ inner d r)
      (huv : v = u + dir i ∨ u = v + dir i) : v - x.1 ∈ box d r := mem_box.mpr fun j ↦ by
    have := mem_inner.mp hu j
    have := natAbs_dir i j
    rcases huv with rfl | rfl <;> simp only [Pi.sub_apply, Pi.add_apply] at * <;> omega
  have hcomp : (wiredNet d L).Compatible A c := by
    intro e he
    refine propext ((hc ((freeNet d L).src e)).trans (Iff.trans ?_ (hc ((freeNet d L).dst e)).symm))
    have hb (y : box d L) (hl : (freeNet d L).Linked (A ∩ window L r x.1) x y) :
        y.1 - x.1 ∈ box d r := (mem_filter.mp (hn' y hl)).1
    constructor
    · intro hl
      have hw : e ∈ window L r x.1 :=
        mem_window.mpr ⟨hb _ hl, hstep e.1.1 (hn' _ hl) (.inl rfl)⟩
      exact Eq.trans hl ((freeNet d L).edge_linked _ (mem_inter.mpr ⟨he, hw⟩))
    · intro hl
      have hw : e ∈ window L r x.1 :=
        mem_window.mpr ⟨hstep e.1.1 (hn' _ hl) (.inr rfl), hb _ hl⟩
      exact Eq.trans hl (Eq.symm ((freeNet d L).edge_linked _ (mem_inter.mpr ⟨he, hw⟩)))
  have hfin : c (collapse d L x.1) = c none := (wiredNet d L).eq_of_compatible A hcomp h
  exact hfin.mp ((hc x).mpr rfl)

/-- Number of sites in `X` whose connection leaves the window. -/
def exitCount (r : ℕ) (X : Finset (box d L)) (A : Finset (bonds d L)) : ℝ :=
  ∑ x ∈ X, if Exits r x A then 1 else 0

theorem exitCount_mono (X : Finset (box d L)) :
    Monotone fun A : Finset (bonds d L) ↦ (#(box d r) : ℝ) * #A - exitCount r X A := by
  intro A B hAB
  have hpoint (x : box d L) : (if Exits r x B then (1 : ℝ) else 0) ≤
      (if Exits r x A then 1 else 0) + ∑ e ∈ B \ A, if e ∈ window L r x.1 then 1 else 0 := by
    have hn : (0 : ℝ) ≤ ∑ e ∈ B \ A, if e ∈ window L r x.1 then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ ↦ by split <;> simp
    by_cases hw : ∃ e ∈ B \ A, e ∈ window L r x.1
    · obtain ⟨e, he, hw⟩ := hw
      have h₁ : (1 : ℝ) ≤ ∑ e ∈ B \ A, if e ∈ window L r x.1 then (1 : ℝ) else 0 := by
        refine le_trans (ite_eq_left hw).ge
          (single_le_sum (f := fun e ↦ if e ∈ window L r x.1 then (1 : ℝ) else 0) (fun _ _ ↦ ?_) he)
        split <;> simp
      split <;> split <;> linarith
    · have heq : B ∩ window L r x.1 = A ∩ window L r x.1 := by
        ext e
        simp only [mem_inter, and_congr_left_iff]
        refine fun he ↦ ⟨fun hb ↦ ?_, fun ha ↦ hAB ha⟩
        by_contra ha
        exact hw ⟨e, mem_sdiff.mpr ⟨hb, ha⟩, he⟩
      have hiff : Exits r x B ↔ Exits r x A := by simp only [Exits, heq]
      simp only [hiff]
      exact le_add_of_nonneg_right hn
  have hcount : exitCount r X B ≤ exitCount r X A + #(box d r) * #(B \ A) := by
    calc
      _ ≤ ∑ x ∈ X, ((if Exits r x A then (1 : ℝ) else 0) +
          ∑ e ∈ B \ A, if e ∈ window L r x.1 then 1 else 0) := sum_le_sum fun x _ ↦ hpoint x
      _ = exitCount r X A + ∑ e ∈ B \ A, (#(X.filter fun x ↦ e ∈ window L r x.1) : ℝ) := by
        rw [sum_add_distrib, sum_comm]
        simp only [exitCount, sum_boole]
      _ ≤ _ := by
        have : ∑ e ∈ B \ A, (#(X.filter fun x ↦ e ∈ window L r x.1) : ℝ) ≤
            ∑ e ∈ B \ A, (#(box d r) : ℝ) :=
          sum_le_sum fun e _ ↦ Nat.cast_le.mpr (card_windows_le X e)
        rw [sum_const, nsmul_eq_mul, mul_comm] at this
        linarith
  have hcard : (#(B \ A) : ℝ) + #A = #B := by exact_mod_cast card_sdiff_add_card_eq_card hAB
  have : (#(box d r) : ℝ) * #B = #(box d r) * #(B \ A) + #(box d r) * #A := by
    rw [← hcard, mul_add]
  dsimp only
  linarith

variable {q : ℕ} [NeZero q] {β : ℝ}

/-- Mean number of open edges in the free box. -/
def freeOpen (d q : ℕ) [NeZero q] (β : ℝ) (L : ℕ) : ℝ := (freeLaw d q β L).expect fun A ↦ (#A : ℝ)

/-- Mean number of open edges in the wired box. -/
def wiredOpen (d q : ℕ) [NeZero q] (β : ℝ) (L : ℕ) : ℝ := (wiredLaw d q β L).expect fun A ↦ (#A : ℝ)

/-- The gap between the mean numbers of open edges is of the order of the volume. -/
theorem density_gap (hr : 0 < r) (hrL : r ≤ L) {ε : ℝ} (hf : freeArm d q β (2 * L) r ≤ ε) :
    #(box d (L - r)) * (order d q β - ε) ≤
      #(box d r) * (wiredOpen d q β L - freeOpen d q β L) := by
  let X : Finset (box d L) := univ.filter fun x ↦ x.1 ∈ box d (L - r)
  have hX : #X = #(box d (L - r)) := by
    refine card_bij (fun x _ ↦ x.1) (fun x hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦ ?_
    have hyL : y ∈ box d L := mem_box.mpr fun i ↦ (mem_box.mp hy i).trans (Nat.sub_le _ _)
    exact ⟨⟨y, hyL⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
  have hfree (x : box d L) :
      ((freeLaw d q β L).expect fun A ↦ if Exits r x A then (1 : ℝ) else 0) ≤ ε := by
    refine le_trans (prob_mono _ fun A hA ↦ ?_) ((freeArm_shift (q := q) (β := β) (m := 2 * L) x
      (fun i ↦ by have := mem_box.mp x.2 i; omega) r).trans hf)
    obtain ⟨y, hy, hl⟩ := hA
    refine ⟨y, ?_, (freeNet d L).linked_mono _ inter_subset_left hl⟩
    rw [mem_inner] at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    exact hi.trans (single_le_sum (f := fun i ↦ ((y.1 - x.1) i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  have hwired (x : box d L) (hx : x ∈ X) : order d q β ≤
      (wiredLaw d q β L).expect fun A ↦ if Exits r x A then (1 : ℝ) else 0 := by
    refine (order_le d q (2 * L) β).trans ((wiredArm_shift x.1
      (fun i ↦ by have := mem_box.mp x.2 i; omega)).trans (prob_mono _ fun A hA ↦ ?_))
    refine exits_of_linked hr (fun i ↦ ?_) hA
    have := mem_box.mp (mem_filter.mp hx).2 i
    omega
  have hcomp := fk_le_of_hom (G := freeNet d L) (H := wiredNet d L)
    (fun x ↦ collapse d L x.1) (Function.Embedding.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (act_nonneg β) (one_le_cast q) (exitCount_mono (r := r) X)
  have hexp (μ : Weight (Finset (bonds d L))) :
      (μ.expect fun A ↦ (#(box d r) : ℝ) * #A - exitCount r X A) =
        #(box d r) * (μ.expect fun A ↦ (#A : ℝ)) -
          ∑ x ∈ X, μ.expect fun A ↦ if Exits r x A then (1 : ℝ) else 0 := by
    rw [← expect_const_mul, ← expect_sum, eq_sub_iff_add_eq, ← Weight.expect_add]
    simp only [exitCount, sub_add_cancel]
  simp only [map_refl] at hcomp
  rw [hexp, hexp] at hcomp
  have h₁ : ∑ x ∈ X, ((freeLaw d q β L).expect fun A ↦ if Exits r x A then (1 : ℝ) else 0) ≤
      #(box d (L - r)) * ε := by
    rw [← hX, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ ↦ hfree x
  have h₂ : #(box d (L - r)) * order d q β ≤
      ∑ x ∈ X, (wiredLaw d q β L).expect fun A ↦ if Exits r x A then (1 : ℝ) else 0 := by
    rw [← hX, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx ↦ hwired x hx
  unfold wiredOpen freeOpen
  unfold freeLaw at h₁ ⊢
  unfold wiredLaw at h₂ ⊢
  linarith

end StatMech.Cubic.Volume
