module

public import StatMech.Percolation.CriticalDensity.InterfaceCross
public import StatMech.Percolation.CriticalDensity.Runs

/-!
# One dense cluster or a crossing

An interval with few interfaces is cut into few runs of blocks, each filled by one cluster. At a
suitable pair of lengths either all long runs belong to one cluster, which then fills all but few
blocks, or two long runs of different clusters are close to each other. The second case is a
crossing at a point of a coarse grid.
-/
@[expose] public section
noncomputable section
open Classical Finset
open Peapods.LongRange (Config)
namespace StatMech.Excess.Interface
open Runs

/-- Either one cluster fills all but few blocks, or there is a crossing at a multiple of the smaller
of two consecutive lengths. -/
theorem dense_or_crossing {N L Q M : ℕ} {t : ℝ} {ω : Config 1} (hL : 0 < L) (hQ : 0 < Q)
    (hN : N = Q * L) (h : FewInterfaces N Q M t ω) {l : ℕ → ℕ} (hl : Antitone l)
    (hl₀ : ∀ i, 0 < l i) : ∃ i ≤ 2 * M + 1,
      (∃ x : Fin N, ((range Q).filter fun p ↦
        ¬t * L ≤ (cls (label N (see 0 N ω)) x ∩ blk N L 0 p).card).card ≤
          2 * M + (2 * M + 1) * l (i + 1)) ∨
      ∃ y, ∀ A, A + l (i + 1) ≤ l i → A ≤ y * l (i + 1) ∧ y * l (i + 1) + A ≤ Q ∧
        Crossing N L (y * l (i + 1)) (2 * M + (2 * M + 1) * l (i + 1) + l (i + 1)) A (t * L)
          (label N (see 0 N ω)) := by
  obtain ⟨f, hf₁, hf₂⟩ := h
  have hcb (i : ℕ) : cell N Q i = blk N L 0 i := by
    subst hN
    exact cell_eq_blk hL hQ i
  set κ := label N (see 0 N ω)
  set S₁ := (range Q).filter fun i ↦ ¬Fills N Q t ω (f i) i
  set S₂ := (range (Q - 1)).filter fun i ↦ f (i + 1) ∉ internalCluster N ω (f i)
  set S := S₁ ∪ S₂
  have hS : S.card ≤ 2 * M := by
    have h₁ : S₁.card ≤ M := hf₁
    have h₂ : S₂.card ≤ M := hf₂
    exact (card_union_le _ _).trans (by omega)
  have hcell (i : ℕ) (hi : i < Q) : (cell N Q i).card = L := by
    rw [hcb]
    refine le_antisymm (card_blk_le hL 0 i) ?_
    have h₁ : L ≤ (cell N Q i).card := by
      rw [card_cell hQ hi]
      have hs (j : ℕ) : start N Q j = j * L := by
        refine le_antisymm ((start_le_iff hQ _ _).mpr (le_of_eq (by rw [hN]; ring))) ?_
        have := (start_le_iff (n := N) hQ j _).mp le_rfl
        exact Nat.le_of_mul_le_mul_left
          (by rwa [show Q * (j * L) = j * N by rw [hN]; ring]) hQ
      rw [hs, hs, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    rwa [hcb] at h₁
  have fill {u Γ p : ℕ} (hu : Free Q S u Γ) (h₁ : u ≤ p) (h₂ : p < u + Γ) :
      t * L ≤ (cls κ (f p) ∩ blk N L 0 p).card := by
    have hp : p < Q := by have := hu.1; omega
    have h₃ := hu.2 p h₁ h₂
    have h₄ : Fills N Q t ω (f p) p := by
      by_contra h
      exact h₃ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hp, h⟩))
    unfold Fills at h₄
    rw [hcell p hp, hcb] at h₄
    exact h₄
  have same {Γ : ℕ} (u p : ℕ) (hu : Free Q S u Γ) (h₁ : u ≤ p) (h₂ : p < u + Γ) :
      κ (f p) = κ (f u) := by
    induction p, h₁ using Nat.le_induction with
    | base => rfl
    | succ p hp ih =>
      have h₃ := hu.2 p hp (by omega)
      have h₄ : f (p + 1) ∈ internalCluster N ω (f p) := by
        by_contra h
        have := hu.1
        exact h₃ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩))
      exact (mem_cls.mp h₄).symm.trans (ih (by omega))
  obtain ⟨i, hi, hlevel⟩ := exists_level (Q := Q) (S := S) l hl
  refine ⟨i, by omega, ?_⟩
  set γ := l (i + 1)
  set Γ := l i
  have hγ : 0 < γ := hl₀ _
  set w := 2 * M + (2 * M + 1) * γ
  have hw : ((range Q).filter fun p ↦ ¬Long Q S Γ p).card ≤ w := by
    refine (card_not_long_le (hl₀ i) hlevel).trans ?_
    exact add_le_add hS (Nat.mul_le_mul_right _ (by omega))
  by_cases hall : ∀ u v, Free Q S u Γ → Free Q S v Γ → κ (f u) = κ (f v)
  · left
    by_cases hex : ∃ u, Free Q S u Γ
    · obtain ⟨u, hu⟩ := hex
      refine ⟨f u, (card_le_card fun p hp ↦ ?_).trans hw⟩
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨h₁, ?_⟩
      rintro ⟨v, hv₁, hv₂, hv⟩
      refine h₂ ?_
      rw [cls_congr ((hall u v hu hv).trans (same v p hv hv₁ hv₂).symm)]
      exact fill hv hv₁ hv₂
    · refine ⟨f 0, (card_le_card fun p hp ↦ ?_).trans hw⟩
      refine mem_filter.mpr ⟨(mem_filter.mp hp).1, ?_⟩
      rintro ⟨v, -, -, hv⟩
      exact hex ⟨v, hv⟩
  · right
    push Not at hall
    obtain ⟨u, v, hu, hv, hne, huv, hvw⟩ := exists_close_runs (g := fun p ↦ κ (f p))
      (fun u p hu h₁ h₂ ↦ same u p hu h₁ h₂) hw hall
    set y := (u + Γ + (γ - 1)) / γ
    have hy₁ : u + Γ ≤ y * γ := by
      have : u + Γ + (γ - 1) < y * γ + γ := Nat.lt_div_mul_add hγ
      omega
    have hy₂ : y * γ ≤ u + Γ + (γ - 1) := Nat.div_mul_le_self _ _
    have hvQ := hv.1
    refine ⟨y, fun A hA ↦ ⟨by omega, by omega, f u, f v, hne, fun p hp₁ hp₂ ↦ ⟨?_, ?_⟩⟩⟩
    · have h₁ : u ≤ y * γ - 1 - p := by omega
      have h₂ : y * γ - 1 - p < u + Γ := by omega
      rw [← cls_congr (same u _ hu h₁ h₂)]
      exact fill hu h₁ h₂
    · have h₁ : v ≤ y * γ + p := by omega
      have h₂ : y * γ + p < v + Γ := by omega
      rw [← cls_congr (same v _ hv h₁ h₂)]
      exact fill hv h₁ h₂

/-- A cluster that fills all but `w` blocks fills every cell of a coarser partition. -/
theorem fills_of_few_unfilled {N L Q m w : ℕ} {t t₁ e : ℝ} {ω : Config 1} (hL : 0 < L) (hm : 0 < m)
    (hN : N = Q * L) (ht₀ : 0 ≤ t₁) (ht₁ : t₁ ≤ 1) (he : 0 ≤ e) (ht : t + e ≤ t₁)
    (hLm : (2 + w) * L * m ≤ e * ((N : ℝ) - m)) {x : Fin N}
    (hx : ((range Q).filter fun p ↦
      ¬t₁ * L ≤ (cls (label N (see 0 N ω)) x ∩ blk N L 0 p).card).card ≤ w) :
    ∀ i < m, Fills N m t ω x i := by
  intro i hi
  let p : ℕ → ℕ := fun i ↦ start N m i / L
  have hp : Monotone p := fun i j h ↦ Nat.div_le_div_right (start_mono hm h)
  have hpm : p m = Q := by simp only [p, start_top hm, hN, Nat.mul_div_cancel _ hL]
  have hsub (q) (hq : q ∈ Ioo (p i) (p (i + 1))) : blk N L 0 q ⊆ cell N m i := fun u hu ↦ by
    obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hq
    rw [← mem_blk.mp hu, add_zero] at h₁ h₂
    exact (mem_cell_iff hm).mpr
      ⟨(Nat.lt_of_div_lt_div h₁).le, Nat.lt_of_div_lt_div h₂⟩
  set J := (Ioo (p i) (p (i + 1))).filter fun q ↦
    t₁ * L ≤ (cls (label N (see 0 N ω)) x ∩ blk N L 0 q).card
  have hsum : ∑ q ∈ J, (cls (label N (see 0 N ω)) x ∩ blk N L 0 q).card ≤
      (internalCluster N ω x ∩ cell N m i).card := by
    rw [← card_biUnion fun q _ q' _ hne ↦ disjoint_left.mpr fun u hu hu' ↦
      hne ((mem_blk.mp (mem_inter.mp hu).2).symm.trans (mem_blk.mp (mem_inter.mp hu').2))]
    exact card_le_card (biUnion_subset.mpr fun q hq ↦
      inter_subset_inter_left (hsub q (mem_filter.mp hq).1))
  have hJ : p (i + 1) - p i - 1 ≤ J.card + w := by
    rw [← Nat.card_Ioo, ← card_filter_add_card_filter_not (s := Ioo (p i) (p (i + 1))) fun q ↦
      t₁ * L ≤ (cls (label N (see 0 N ω)) x ∩ blk N L 0 q).card]
    refine Nat.add_le_add_left ((card_le_card fun q hq ↦ ?_).trans hx) _
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hq
    have h₃ := hp (Nat.succ_le_of_lt hi)
    rw [hpm] at h₃
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ioo.mp h₁).2.trans_le h₃), h₂⟩
  have hfilled : (J.card : ℝ) * (t₁ * L) ≤ (internalCluster N ω x ∩ cell N m i).card := by
    refine le_trans ?_ (Nat.cast_le.mpr hsum)
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun q hq ↦ (mem_filter.mp hq).2
  have hcard : ((cell N m i).card : ℝ) - (2 + w) * L ≤ J.card * (L : ℝ) := by
    have h₁ : start N m (i + 1) < (p (i + 1) + 1) * L := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add hL
    have h₂ : p i * L ≤ start N m i := Nat.div_mul_le_self _ _
    have h₃ : (cell N m i).card ≤ J.card * L + (2 + w) * L := by
      rw [card_cell hm hi, ← Nat.add_mul]
      have h₄ : p (i + 1) + 1 ≤ J.card + (2 + w) + p i := by omega
      have h₅ := Nat.mul_le_mul_right L h₄
      rw [Nat.add_mul _ (p i)] at h₅
      omega
    have h₄ : ((cell N m i).card : ℝ) ≤ J.card * (L : ℝ) + (2 + w) * L := by exact_mod_cast h₃
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hcard ht₀
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have he' : (2 + w) * L ≤ e * (cell N m i).card := by
    have h₂ := mul_le_mul_of_nonneg_left (le_card_cell (n := N) hm hi) he
    have h₃ : (2 + w) * L * m ≤ e * (cell N m i).card * m := by linarith
    exact le_of_mul_le_mul_right h₃ hm'
  have h₂ : t₁ * ((2 + w) * L) ≤ (2 + w) * L := mul_le_of_le_one_left (by positivity) ht₁
  have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (cell N m i).card)
  unfold Fills
  linarith

end StatMech.Excess.Interface
