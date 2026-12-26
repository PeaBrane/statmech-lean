module

public import StatMech.FK.Tiles.LoopNetwork

/-!
# Changing the smoothing at wired tiles

Each wired tile joins the two arcs of its reference smoothing. All four ports then belong to
one cluster, so either choice of smoothing there gives the same cluster count.
-/
@[expose] public section
noncomputable section
open Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {cap : Flag M → Flag M}
variable {σ τ : Tile M → Bool} {A : Finset (Tile M)}

private theorem wired_port (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    (σ : Tile M → Bool) {t : Tile M} (ht : t ∈ A) (i : Fin 4) :
    (D.network cap σ).block A (D.port cap σ (t, i)) =
      (D.network cap σ).block A (D.port cap σ (t, 0)) := by
  let b := (D.network cap σ).block A
  have h₂ : b (D.port cap σ (t, 2)) = b (D.port cap σ (t, 0)) :=
    Eq.symm ((D.network cap σ).edge_linked A ht)
  have sides : ∀ j : Fin 4, j = 0 ∨ j = 2 ∨ partner (σ t) j = 0 ∨ partner (σ t) j = 2 := by
    cases σ t <;> simp [forall_four, partner]
  have h := congrArg b (port_pass hw hc σ (t, i))
  simp only [pass] at h
  rcases sides i with rfl | rfl | hi | hi
  · rfl
  · exact h₂
  · rw [hi] at h
    exact h
  · rw [hi] at h
    exact h.trans h₂

private theorem block_eq_of_port_eq (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    (ha : ∀ u, u ∉ A → σ u = τ u) {f g : Flag M} (hp : D.port cap τ f = D.port cap τ g) :
    (D.network cap σ).block A (D.port cap σ f) = (D.network cap σ).block A (D.port cap σ g) := by
  have hfg := mem_loopOf.mp ((port_eq_iff hw hc).mp hp)
  clear hp
  induction hfg with
  | refl => rfl
  | @tail x y _ h ih =>
    apply ih.trans
    rcases h with (rfl | h) | h
    · by_cases hx : x.1 ∈ A
      · exact (wired_port hw hc σ hx x.2).trans (wired_port hw hc σ hx _).symm
      rw [← ha x.1 hx]
      exact congrArg _ (port_pass hw hc σ x)
    · exact congrArg _ (port_eq hw hc (.inl (.inr h)))
    · exact congrArg _ (port_eq hw hc (.inr h))

/-- If the two arcs of a tile lie on the same loop after changing only wired smoothings,
their original loops are connected by wired tiles. -/
theorem port_eq_linked (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    {σ τ : Tile M → Bool} {A : Finset (Tile M)} (ha : ∀ u, u ∉ A → σ u = τ u)
    {t : Tile M} (hp : D.port cap τ (t, 0) = D.port cap τ (t, 2)) :
    (D.network cap σ).Linked A ((D.network cap σ).src t) ((D.network cap σ).dst t) :=
  block_eq_of_port_eq hw hc ha hp

private theorem network_count_le (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    (ha : ∀ u, u ∉ A → σ u = τ u) :
    (D.network cap σ).count A ≤ (D.network cap τ).count A := by
  -- Send a τ-loop to the σ-cluster of any one of its flags.
  let pick := Function.surjInv (D.port_surjective cap τ)
  let label := fun v ↦ (D.network cap σ).block A (D.port cap σ (pick v))
  have hlabel (f : Flag M) :
      label (D.port cap τ f) = (D.network cap σ).block A (D.port cap σ f) :=
    block_eq_of_port_eq hw hc ha (Function.surjInv_eq (D.port_surjective cap τ) _)
  have compat : (D.network cap τ).Compatible A label := by
    intro t ht
    change label (D.port cap τ (t, 0)) = label (D.port cap τ (t, 2))
    rw [hlabel, hlabel]
    exact (D.network cap σ).edge_linked A ht
  let proj := ((D.network cap τ).colorEquiv A _).symm ⟨label, compat⟩
  unfold Network.count
  apply Fintype.card_le_of_surjective proj
  intro q
  refine Quotient.inductionOn q ?_
  intro v
  obtain ⟨f, rfl⟩ := D.port_surjective cap σ v
  exact ⟨(D.network cap τ).block A (D.port cap τ f), hlabel f⟩

/-- The number of clusters after wiring the tiles in `A` depends only on the smoothings
outside `A`. -/
theorem network_count_eq (hw : ∀ f, D.wall (opp f) = D.wall f) (hc : D.Caps cap)
    {σ τ : Tile M → Bool} {A : Finset (Tile M)} (ha : ∀ u, u ∉ A → σ u = τ u) :
    (D.network cap σ).count A = (D.network cap τ).count A :=
  le_antisymm (network_count_le hw hc ha) (network_count_le hw hc fun u h ↦ (ha u h).symm)

end StatMech.Tiles.Diagram
