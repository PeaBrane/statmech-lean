module

public import StatMech.Percolation.CriticalDensity.Defs
public import StatMech.Percolation.CriticalDensity.ScaleChoice

/-!
# Large couplings, dense blocks and slow variation

The definitions behind the absence of percolation at the critical point of one-dimensional kernels
heavier than the inverse square.
-/

@[expose] public section
noncomputable section
open NNReal Filter Topology Finset
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess

variable {J : ℕ → ℝ≥0}

/-- The largest `t` such that at least `ε N` of the rates `J 1, …, J N` are at least `t`. This is
the `⌈ε N⌉`-th largest of these rates. -/
def level (J : ℕ → ℝ≥0) (ε : ℝ) (N : ℕ) : ℝ≥0 :=
  sSup {t | ε * N ≤ #{d ∈ Icc 1 N | t ≤ J d}}

/-- The supremum in `level` is attained. -/
theorem le_level_iff {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {N : ℕ} (hN : 0 < N) {t : ℝ≥0} :
    t ≤ level J ε N ↔ ε * N ≤ #{d ∈ Icc 1 N | t ≤ J d} := by
  set S : Set ℝ≥0 := {t | ε * N ≤ #{d ∈ Icc 1 N | t ≤ J d}} with hS
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbdd : BddAbove S := by
    refine ⟨(Icc 1 N).sup J, fun t ht ↦ ?_⟩
    have h : (0 : ℝ) < #{d ∈ Icc 1 N | t ≤ J d} := (mul_pos hε hN').trans_le ht
    obtain ⟨d, hd⟩ := card_pos.mp (Nat.cast_pos.mp h)
    exact (mem_filter.mp hd).2.trans (le_sup (f := J) (mem_filter.mp hd).1)
  have h0 : (0 : ℝ≥0) ∈ S := by
    have : ({d ∈ Icc 1 N | (0 : ℝ≥0) ≤ J d} : Finset ℕ) = Icc 1 N :=
      filter_true_of_mem fun _ _ ↦ zero_le
    rw [hS, Set.mem_ofPred_eq, this, Nat.card_Icc, Nat.add_sub_cancel]
    exact mul_le_of_le_one_left hN'.le hε'
  have hmono {t u : ℝ≥0} (h : ∀ d ∈ Icc 1 N, u ≤ J d → t ≤ J d) (hu : u ∈ S) : t ∈ S := by
    have hu : ε * N ≤ #{d ∈ Icc 1 N | u ≤ J d} := hu
    refine hu.trans (Nat.cast_le.mpr (card_le_card fun d hd ↦ ?_))
    obtain ⟨hd, hu⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd, h d hd hu⟩
  have hmem : sSup S ∈ S := by
    rcases eq_zero_or_pos (sSup S) with h | h
    · rwa [h]
    · have hlt : ({d ∈ Icc 1 N | J d < sSup S} : Finset ℕ).sup J < sSup S :=
        (Finset.sup_lt_iff h).mpr fun d hd ↦ (mem_filter.mp hd).2
      obtain ⟨u, hu, hlu⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hlt
      refine hmono (fun d hd hud ↦ ?_) hu
      by_contra! hd'
      exact absurd ((le_sup (f := J) (mem_filter.mpr ⟨hd, hd'⟩)).trans_lt hlu) hud.not_gt
  exact ⟨fun h ↦ hmono (fun _ _ hd ↦ h.trans hd) hmem, fun h ↦ le_csSup hbdd h⟩

/-- The condition on the large couplings: `Φ(2^k)` is infinitely often a small fraction of
`ε ∑_{j ≤ k} 4^j b_j`, where `b_j` is the `⌈ε 2^j⌉`-th largest of `J 1, …, J (2^j)`. -/
def LevelCondition (J : ℕ → ℝ≥0) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ᶠ k in atTop,
    crossing J (2 ^ k) ≤ δ * (ε * ∑ j ∈ range (k + 1), 4 ^ j * (level J ε (2 ^ j) : ℝ))

/-- `K` has dense blocks if for some `η > 0` and arbitrarily large `N`, with probability at least
`η`, some internal cluster of `{0, …, N - 1}` has at least `η N` points. -/
def DenseBlocks (K : ℕ → ℝ≥0) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ᶠ N : ℕ in atTop,
    η ≤ (lineLaw K).real {ω | ∃ x : Fin N, η * N ≤ #(internalCluster N ω x)}

/-- A sequence that is positive for large `n` varies slowly if `g ⌊r n⌋ / g n → 1` for all
`r > 0`. -/
def SlowlyVarying (g : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < g n) ∧
    ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ g ⌊r * n⌋₊ / g n) atTop (𝓝 1)

end StatMech.Excess
