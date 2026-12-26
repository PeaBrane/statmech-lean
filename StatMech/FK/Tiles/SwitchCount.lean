module

public import StatMech.FK.Tiles.SwitchParity
public import StatMech.FK.Tiles.WiredSmoothing

/-!
# Counting loops on a capped torus

Fix arbitrary reference smoothings. When we switch a tile, the loop count goes up by
at most one. If the corresponding bond merges two clusters of the reference network,
the loop count goes down by one. This gives both count bounds by comparison with the two
extreme configurations, with no planarity assumption on the caps.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M} {σ : Tile M → Bool}

private theorem wire_one (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (t : Tile M) :
    (D.network cap σ).count {t} +
      (if D.port cap σ (t, 0) = D.port cap σ (t, 2) then 0 else 1) = D.loops cap σ := by
  have h := (D.network cap σ).count_insert ∅ t
  have e (u v : D.Loop cap σ) : (D.network cap σ).Linked ∅ u v ↔ u = v :=
    ⟨(D.network cap σ).eq_of_compatible ∅ (σ := id) (by simp [Network.Compatible]),
      fun h ↦ congrArg _ h⟩
  rw [e, count_empty_network] at h
  by_cases hp : D.port cap σ (t, 0) = D.port cap σ (t, 2)
  · rw [ite_eq_left hp]
    rwa [ite_eq_left (show (D.network cap σ).src t = (D.network cap σ).dst t from hp)] at h
  rw [ite_eq_right hp]
  rwa [ite_eq_right (show (D.network cap σ).src t ≠ (D.network cap σ).dst t from hp)] at h

/-- Switch deficit at a set of bonds. It vanishes at the reference smoothing. -/
def deficit (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (A : Finset (Tile M)) : ℤ :=
  2 * ((D.network cap σ).count A : ℤ) + A.card - D.loops cap (switched σ A) - D.loops cap σ

theorem deficit_empty (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool) :
    D.deficit cap σ ∅ = 0 := by
  have hs : switched σ ∅ = σ := by funext t; simp [switched]
  rw [deficit, hs, count_empty_network, card_empty]
  omega

theorem deficit_insert (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    {A : Finset (Tile M)} {t : Tile M} (ht : t ∉ A) :
    D.deficit cap σ A ≤ D.deficit cap σ (insert t A) := by
  let τ := switched σ A
  let τ' := switched σ (insert t A)
  have hsame (u : Tile M) (hu : u ≠ t) : τ u = τ' u := by simp [τ, τ', switched, hu]
  have hflip : τ t ≠ τ' t := by simp [τ, τ', switched, ht]
  have he : (D.network cap τ).count {t} = (D.network cap τ').count {t} :=
    network_count_eq hw hc fun u hu ↦ hsame u (by simpa using hu)
  have hb := (D.network cap σ).count_insert A t
  have ho := D.wire_one cap τ t
  have hn := D.wire_one cap τ' t
  rw [← he] at hn
  unfold deficit
  rw [card_insert_of_notMem ht]
  change 2 * _ + _ - (D.loops cap τ : ℤ) - _ ≤ 2 * _ + _ - (D.loops cap τ' : ℤ) - _
  split at hb
  · split at ho <;> split at hn <;> omega
  next h =>
    have hne : D.port cap τ (t, 0) ≠ D.port cap τ (t, 2) := by
      intro hp
      exact h (port_eq_linked hw hc (A := A) (fun u hu ↦ by simp [τ, switched, hu]) hp)
    rw [ite_eq_right hne] at ho
    rw [ite_eq_left (port_eq_of_flip hw hc hsame hflip hne)] at hn
    omega

theorem deficit_mono (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap) :
    Monotone (D.deficit cap σ) := by
  intro A B h
  have hu (C : Finset (Tile M)) : D.deficit cap σ A ≤ D.deficit cap σ (C ∪ A) := by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert t C hC ih =>
      rw [insert_union]
      by_cases ht : t ∈ C ∪ A
      · rwa [insert_eq_of_mem ht]
      exact ih.trans (deficit_insert hw hc ht)
  simpa only [union_eq_left.mpr h] using hu B

/-- It suffices to control the two opposite reference loop counts and the number of
connected components after opening every bond. -/
theorem loop_count_bounds (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    {h : ℕ} (he : D.deficit cap σ univ ≤ h) (A : Finset (Tile M)) :
    2 * (D.network cap σ).count A + A.card ≤
      D.loops cap (switched σ A) + D.loops cap σ + h ∧
    D.loops cap (switched σ A) + D.loops cap σ ≤
      2 * (D.network cap σ).count A + A.card := by
  have hl := (deficit_mono (σ := σ) hw hc (show A ⊆ univ from subset_univ _)).trans he
  have hu := deficit_mono (σ := σ) hw hc (show ∅ ⊆ A from empty_subset _)
  rw [deficit_empty] at hu
  unfold deficit at hu hl
  omega

end StatMech.Tiles.Diagram
