module

public import StatMech.RandomCurrent.Bulk
public import StatMech.RandomCurrent.GGR

/-! Reduction in §7 of the Ising one-arm paper from ghost connections to ordinary
two-arm events. Any occupied path from the inner box to the ghost must first
hit its boundary. Edges of zero coupling may be omitted from the boundary test. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E)
  {J : E → ℝ} {I M : Finset E} {D S : Finset V} {δ : V} {b : E → Bool}

theorem sector_supported {a c : (V → Bit) → Bit} (h : sector G J I a c b ≠ 0)
    (e : E) (he : b e = true) : J e ≠ 0 := by
  intro hJ
  apply h
  unfold sector
  refine sum_eq_zero fun p _ ↦ sum_eq_zero fun r _ ↦ ?_
  split
  · refine prod_eq_zero (mem_univ e) ?_
    by_cases hp : p e = 0 <;> by_cases hr : r e = 0 <;>
      simp [joint, single, he, hJ, hp, hr]
  rfl

theorem law_supported (h : law G J I b ≠ 0) (e : E) (he : b e = true) : J e ≠ 0 := by
  apply sector_supported G (I := I) (a := 0) (c := 0) _ e he
  exact fun hz ↦ h (by rw [law, hz, zero_div])

namespace GGR

variable (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S) (hδ : δ ∉ S)
  (hD : ∀ e, e ∉ M → J e ≠ 0 → (G.src e ∈ S → G.src e ∈ D) ∧ (G.dst e ∈ S → G.dst e ∈ D))

include hS hδ hD in
theorem hits_boundary_of_ghost (hb : ∀ f, b f = true → J f ≠ 0)
    {x : V} (hx : x ∈ S) (h : G.Linked (bonds univ b) x δ) :
    ∃ d ∈ D, G.Linked (bonds M b) d x := by
  by_contra hsep
  let test (v : V) := v ∈ S ∧ G.Linked (bonds M b) v x
  have ht : G.Compatible (bonds univ b) test := by
    intro e he
    have ho := (mem_filter.mp he).2
    by_cases hem : e ∈ M
    · have hl : G.block (bonds M b) (G.src e) = G.block (bonds M b) (G.dst e) :=
        G.edge_linked _ (mem_filter.mpr ⟨hem, ho⟩)
      simp only [test, (hS e hem).1, (hS e hem).2, Network.Linked, hl]
    obtain ⟨hs, hd⟩ := hD e hem (hb e ho)
    exact propext (iff_of_false (fun hh ↦ hsep ⟨_, hs hh.1, hh.2⟩)
      (fun hh ↦ hsep ⟨_, hd hh.1, hh.2⟩))
  have hd : test δ := (G.eq_of_compatible _ ht h).mp ⟨hx, rfl⟩
  exact hδ hd.1

theorem mem_twoArm_of_split {e : E} (hM : M ⊆ I)
    (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S) (hδ : δ ∉ S)
    (hD : ∀ e, e ∉ M → J e ≠ 0 → (G.src e ∈ S → G.src e ∈ D) ∧ (G.dst e ∈ S → G.dst e ∈ D))
    (hb : ∀ f, b f = true → J f ≠ 0) (he : e ∈ M)
    (hx : G.Linked (bonds univ b) (G.src e) δ) (hy : G.Linked (bonds univ b) (G.dst e) δ)
    (hn : ¬G.Linked (bonds I b) (G.src e) (G.dst e)) :
    e ∈ twoArm G M D (bonds M b) := by
  have hs : bonds M b ⊆ bonds I b := filter_subset_filter _ hM
  refine (mem_twoArm G M D _).mpr ⟨he, fun hem ↦ hn (G.edge_linked _ (hs hem)), ?_, ?_, ?_⟩
  · exact hits_boundary_of_ghost G hS hδ hD hb (hS e he).1 hx
  · exact hits_boundary_of_ghost G hS hδ hD hb (hS e he).2 hy
  exact fun h ↦ hn (G.linked_mono _ hs h)

/-- The sum of the pairwise split probabilities only needs the two-arm count
inside the smaller graph. Its boundary is deterministic even with random ghost bonds. -/
theorem sum_splitProb_le (hJ : ∀ e, 0 ≤ J e) (hM : M ⊆ I)
    (hS : ∀ e ∈ M, G.src e ∈ S ∧ G.dst e ∈ S) (hδ : δ ∉ S)
    (hD : ∀ e, e ∉ M → J e ≠ 0 → (G.src e ∈ S → G.src e ∈ D) ∧ (G.dst e ∈ S → G.dst e ∈ D)) :
    ∑ e ∈ M, splitProb G J I δ (G.src e) (G.dst e) ≤
      ∑ b, law G J I b * ((twoArm G M D (bonds M b)).card : ℝ) := by
  unfold splitProb
  rw [sum_comm]
  refine sum_le_sum fun b _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  by_cases h : law G J I b = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (law_nonneg G hJ I b)
  intro e he
  obtain ⟨he, hx, hy, hn⟩ := mem_filter.mp he
  exact mem_twoArm_of_split G hM hS hδ hD (law_supported G h) he hx hy hn

end GGR
end StatMech.RandomCurrent
