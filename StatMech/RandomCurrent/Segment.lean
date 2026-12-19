module

public import StatMech.RandomCurrent.GhostPath
public import StatMech.RandomCurrent.Correlation

/-! Uniform source transport along a segment of a walk. A repeated edge contributes
at most once to the set of available bonds. The parity flow then cancels backtracking. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} (G : Network V E) (u : ℕ → V) {J : E → ℝ} {F I : Finset E}
  {t : ℝ} {i j s : ℕ}

theorem exists_segment_bonds (hij : i ≤ j)
    (hstep : ∀ k, i ≤ k → k < j → ∃ e ∈ F,
      (G.src e = u k ∧ G.dst e = u (k + 1)) ∨ (G.dst e = u k ∧ G.src e = u (k + 1))) :
    ∃ A ⊆ F, A.card ≤ j - i ∧ G.Linked A (u i) (u j) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨∅, empty_subset _, by simp, rfl⟩
  | succ j hij ih =>
    obtain ⟨A, hA, hc, ha⟩ := ih fun k hk hkj ↦ hstep k hk (Nat.lt_succ_of_lt hkj)
    obtain ⟨e, he, hor⟩ := hstep j hij (Nat.lt_succ_self j)
    refine ⟨insert e A, insert_subset he hA, (card_insert_le e A).trans ?_, ?_⟩
    · omega
    have h := G.edge_linked (insert e A) (mem_insert_self e A)
    refine Eq.trans (G.linked_mono A (subset_insert e A) ha) ?_
    rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rwa [← hx, ← hy]
    · rw [← hx, ← hy]
      exact Eq.symm h

/-- A walk of length at most `s` on bonds with hyperbolic tangent at least `t` yields
a switching set with transport factor at least `t ^ s`, even when the walk is not simple. -/
theorem exists_segment_path [Fintype E] (hFI : F ⊆ I) (ht : 0 < t) (ht1 : t ≤ 1)
    (hJ : ∀ e ∈ F, t ≤ Real.tanh (J e)) (hij : i ≤ j) (hs : j - i ≤ s)
    (hstep : ∀ k, i ≤ k → k < j → ∃ e ∈ F,
      (G.src e = u k ∧ G.dst e = u (k + 1)) ∨ (G.dst e = u k ∧ G.src e = u (k + 1))) :
    ∃ S ⊆ I, (∑ f ∈ S, pair (G.src f) (G.dst f)) = pair (u i) (u j) ∧
      t ^ s ≤ ∏ f ∈ S, Real.tanh (J f) := by
  obtain ⟨A, hA, hc, ha⟩ := exists_segment_bonds G u hij hstep
  obtain ⟨S, hS, hp⟩ := exists_pair_sum_of_linked G ha
  have hSF := hS.trans hA
  refine ⟨S, hSF.trans hFI, hp, ?_⟩
  calc
    t ^ s ≤ t ^ S.card :=
      pow_le_pow_of_le_one ht.le ht1 ((card_le_card hS).trans (hc.trans hs))
    _ = ∏ _ ∈ S, t := (prod_const t).symm
    _ ≤ ∏ f ∈ S, Real.tanh (J f) := prod_le_prod₀ (fun _ _ ↦ ht.le) fun f hf ↦ hJ f (hSF hf)

end StatMech.RandomCurrent
