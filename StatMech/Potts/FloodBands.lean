module

public import StatMech.Potts.DualFlood
public import StatMech.Potts.BandAmplification

/-!
# Separating a dual exploration in disjoint bands

A face label orders the layers from the protected region to the seeds. A separator
between two levels uses only edges of that band, even if the labels have large jumps.
The bound on jumps is used only to make bands with disjoint interiors edge-disjoint.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.DualFlood
open Reveal

variable {F E ι : Type*} [Fintype E] (D : Network F E) (g : F → ℕ)

/-- Omit edges entirely at or below the inner level or at or above the outer level. -/
def bandEdges (i j : ℕ) : Finset E :=
  univ.filter fun e ↦ (i < g (D.src e) ∨ i < g (D.dst e)) ∧
    (g (D.src e) < j ∨ g (D.dst e) < j)

/-- No closed dual path runs from the outer levels to the inner levels. -/
def bandEvent (i j : ℕ) : Finset E → Prop :=
  (tree D {x | j ≤ g x} {x | g x ≤ i}).success

theorem bandEvent_mono (i j : ℕ) : Monotone (bandEvent D g i j) :=
  success_mono D _ _

variable {i j k l : ℕ}

/-- Every separating interface is supported in the band. -/
theorem interface_subset_bandEdges {R : Set F} (hs : {x | j ≤ g x} ⊆ R)
    (hp : Disjoint R {x | g x ≤ i}) : interface D R ⊆ bandEdges D g i j := by
  intro e he
  have hc := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · by_contra! h
    exact hc (iff_of_false (fun hx ↦ Set.disjoint_left.mp hp hx h.1)
      (fun hx ↦ Set.disjoint_left.mp hp hx h.2))
  by_contra! h
  exact hc (iff_of_true (hs h.1) (hs h.2))

/-- Closing all bonds outside the band leaves its separation event unchanged. -/
theorem bandEvent_support [DecidableEq E] (i j : ℕ) (A : Finset E) :
    bandEvent D g i j (A ∩ bandEdges D g i j) ↔ bandEvent D g i j A := by
  refine ⟨bandEvent_mono D g i j inter_subset_left, ?_⟩
  intro ha
  obtain ⟨R, hs, hp, he⟩ := (success_iff_separator D {x | j ≤ g x} {x | g x ≤ i} A).mp ha
  exact success_of_separator D _ _ hs hp (subset_inter he (interface_subset_bandEdges D g hs hp))

/-- Disjointness also holds for larger label jumps if the gap absorbs the excess. -/
theorem bandEdges_disjoint_of_gap {d : ℕ}
    (step : ∀ e, g (D.src e) ≤ g (D.dst e) + d ∧ g (D.dst e) ≤ g (D.src e) + d)
    (gap : j + d ≤ k + 1) : Disjoint (bandEdges D g i j) (bandEdges D g k l) := by
  refine disjoint_left.mpr fun e ha hb ↦ ?_
  have hu := (mem_filter.mp ha).2.2
  have hl := (mem_filter.mp hb).2.1
  have he := step e
  omega

theorem bandEdges_disjoint
    (step : ∀ e, g (D.src e) ≤ g (D.dst e) + 1 ∧ g (D.dst e) ≤ g (D.src e) + 1)
    (gap : j ≤ k) : Disjoint (bandEdges D g i j) (bandEdges D g k l) :=
  bandEdges_disjoint_of_gap D g step (Nat.add_le_add_right gap 1)

theorem bandEdges_pairwise (s : Finset ι) (lo hi : ι → ℕ)
    (step : ∀ e, g (D.src e) ≤ g (D.dst e) + 1 ∧ g (D.dst e) ≤ g (D.src e) + 1)
    (sep : (s : Set ι).Pairwise fun a b ↦ hi a ≤ lo b ∨ hi b ≤ lo a) :
    (s : Set ι).PairwiseDisjoint (fun a ↦ bandEdges D g (lo a) (hi a)) := by
  intro a ha b hb hab
  rcases sep ha hb hab with h | h
  · exact bandEdges_disjoint D g step h
  exact (bandEdges_disjoint D g step h).symm

variable (S P : Set F)

/-- A separator in any intermediate layer blocks the exploration from all seeds. -/
theorem success_of_band (hs : ∀ x ∈ S, j ≤ g x) (hp : ∀ x ∈ P, g x ≤ i)
    {A : Finset E} (ha : bandEvent D g i j A) : (tree D S P).success A := by
  obtain ⟨R, hS, hP, he⟩ := (success_iff_separator D {x | j ≤ g x} {x | g x ≤ i} A).mp ha
  exact success_of_separator D S P (R := R) (fun x hx ↦ hS (hs x hx))
    (hP.mono_right fun x hx ↦ hp x hx) he

theorem hit_band [DecidableEq E] (hs : ∀ x ∈ S, j ≤ g x) (hp : ∀ x ∈ P, g x ≤ i)
    (A : Finset E) : bandEvent D g i j (A ∩ bandEdges D g i j) → (tree D S P).success A :=
  fun ha ↦ success_of_band D g S P hs hp ((bandEvent_support D g i j A).mp ha)

/-- The only probabilistic inputs are Holley comparison and the individual separator
probabilities under the law with all edges outside the band closed. -/
theorem failureProbability_le_pow [DecidableEq E] (s : Finset ι) (lo hi : ι → ℕ)
    (step : ∀ e, g (D.src e) ≤ g (D.dst e) + 1 ∧ g (D.dst e) ≤ g (D.src e) + 1)
    (sep : (s : Set ι).Pairwise fun a b ↦ hi a ≤ lo b ∨ hi b ≤ lo a)
    (hs : ∀ a ∈ s, ∀ x ∈ S, hi a ≤ g x) (hp : ∀ a ∈ s, ∀ x ∈ P, g x ≤ lo a)
    {μ ν : Weight (Finset E)} (h : Holley μ ν) {δ : ℝ}
    (hl : ∀ a ∈ s, ∃ hf : 0 < event μ (shutEdges (bandEdges D g (lo a) (hi a))ᶜ),
      δ ≤ event (condition μ _ hf) (bandEvent D g (lo a) (hi a))) :
    (tree D S P).failureProbability ν ≤ (1 - δ) ^ s.card :=
  (tree D S P).failureProbability_le_of_bands h (bandEdges_pairwise D g s lo hi step sep)
    (fun a _ ↦ bandEvent_mono D g (lo a) (hi a)) hl
    (fun a ha ↦ hit_band D g S P (hs a ha) (hp a ha))

end StatMech.DualFlood

namespace StatMech.ThreeState.SquareBox
open DualFlood Reveal

/-- For the square FK law, the comparison and positivity of all conditioning events
are automatic. The lower bounds concern fixed bands with free boundary. -/
theorem flood_failureProbability_le_pow {F ι : Type*} {m : ℕ}
    (D : Network F (Edge m)) (g : F → ℕ) (S P : Set F) (s : Finset ι) (lo hi : ι → ℕ)
    (step : ∀ e, g (D.src e) ≤ g (D.dst e) + 1 ∧ g (D.dst e) ≤ g (D.src e) + 1)
    (sep : (s : Set ι).Pairwise fun a b ↦ hi a ≤ lo b ∨ hi b ≤ lo a)
    (hs : ∀ a ∈ s, ∀ x ∈ S, hi a ≤ g x) (hp : ∀ a ∈ s, ∀ x ∈ P, g x ≤ lo a)
    {δ : ℝ} (hl : ∀ a ∈ s, δ ≤ event (shutLaw (bandEdges D g (lo a) (hi a))ᶜ)
      (bandEvent D g (lo a) (hi a))) :
    (tree D S P).failureProbability (squareFK m) ≤ (1 - δ) ^ s.card :=
  failureProbability_le_of_bands (tree D S P) (bandEdges_pairwise D g s lo hi step sep)
    (fun a _ ↦ bandEvent_mono D g (lo a) (hi a)) hl
    (fun a ha ↦ hit_band D g S P (hs a ha) (hp a ha))

end StatMech.ThreeState.SquareBox
