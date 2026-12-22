module

public import StatMech.Potts.Cubic.Domination.Mirror

/-!
# Splitting an edge cost across a bond reflection

The two folds of a configuration do not vary across the cut. If a crossing edge has distinct
end values, at least one fold therefore has fewer disagreeing edges than the original.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Domination

variable {d N : ℕ} [NeZero N] {A R : Type*}

/-- Number of edges with unequal end values. -/
def defects (u : Torus d N → A) : ℕ := #{e : Fin d × Torus d N | u e.2 ≠ u (tail e)}

namespace Mirror
variable (s : Mirror d N)

def foldL (x : Torus d N) : Torus d N := if s.left x then x else s.flip x

def foldR (x : Torus d N) : Torus d N := if s.left x then s.flip x else x

def cuts : Finset (Fin d × Torus d N) := {e | s.left e.2 ≠ s.left (tail e)}

/-- The left endpoint of a crossing edge. -/
def tip (e : Fin d × Torus d N) : Torus d N := s.foldL e.2

omit [NeZero N] in
theorem tip_left (e : Fin d × Torus d N) : s.left (s.tip e) = true := by
  cases hx : s.left e.2 <;> simp [tip, foldL, hx, s.swap]

variable [AddCommMonoid R]

def halfCost (g : A → A → R) (u : Torus d N → A) : R :=
  ∑ e : Fin d × Torus d N, if s.left e.2 ∧ s.left (tail e) then g (u e.2) (u (tail e)) else 0

theorem halfCost_congr (g : A → A → R) {u v : Torus d N → A}
    (h : ∀ x, s.left x → u x = v x) : s.halfCost g u = s.halfCost g v := by
  unfold halfCost
  refine sum_congr rfl fun e _ ↦ ?_
  split
  · next hx => rw [h _ hx.1, h _ hx.2]
  · rfl

private theorem halfCost_flip (g : A → A → R) (hg : ∀ x y, g x y = g y x) (u : Torus d N → A) :
    s.halfCost g (u ∘ s.flip) = ∑ e : Fin d × Torus d N,
      if ¬s.left e.2 ∧ ¬s.left (tail e) then g (u e.2) (u (tail e)) else 0 := by
  unfold halfCost
  rw [← Equiv.sum_comp s.edgePerm]
  refine sum_congr rfl fun e _ ↦ ?_
  rcases s.ends e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₂, h₁]
    simp [s.swap, s.invol _]
  · rw [h₁, h₂]
    simp [s.swap, s.invol _, and_comm, hg]

/-- Reflection identifies both half sums with sums over the same set of edges, with one
interaction between the two copies for each crossing edge. -/
theorem cost_split (g : A → A → R) (hg : ∀ x y, g x y = g y x) (u : Torus d N → A) :
    ∑ e : Fin d × Torus d N, g (u e.2) (u (tail e)) =
      s.halfCost g u + s.halfCost g (u ∘ s.flip) +
        ∑ e ∈ s.cuts, g (u (s.tip e)) (u (s.flip (s.tip e))) := by
  rw [s.halfCost_flip g hg, halfCost, cuts, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hc : s.left e.2 = s.left (tail e)
  · cases hx : s.left e.2 <;> simp [← hc, hx]
  · have he := s.cross e hc
    cases hx : s.left e.2 <;> simp [he, tip, foldL, hx, s.swap, s.invol _, hg]

/-- Both halves of a folded configuration have the same internal cost and no cut cost. -/
theorem fold_cost (g : A → A → R) (hg : ∀ x y, g x y = g y x) (hz : ∀ x, g x x = 0)
    (u : Torus d N → A) (hu : ∀ x, u (s.flip x) = u x) :
    ∑ e : Fin d × Torus d N, g (u e.2) (u (tail e)) = s.halfCost g u + s.halfCost g u := by
  rw [s.cost_split g hg, show u ∘ s.flip = u from funext hu]
  simp [hu, hz]

private def broken (x y : A) : ℕ := if x ≠ y then 1 else 0

private theorem broken_symm (x y : A) : broken x y = broken y x := by
  simp only [broken, ne_comm]

private theorem broken_self (x : A) : broken x x = 0 := by simp [broken]

private theorem defects_eq_sum (u : Torus d N → A) :
    defects u = ∑ e : Fin d × Torus d N, broken (u e.2) (u (tail e)) := by
  simp only [defects, broken, sum_boole, Nat.cast_id]

/-- A disagreement across the reflecting plane makes the two folds have fewer defects on
average. This is the tie breaker in the maximization argument. -/
theorem defects_lt (u : Torus d N → A) (e : Fin d × Torus d N) (h₁ : s.left e.2)
    (h₂ : ¬s.left (tail e)) (h₃ : u e.2 ≠ u (tail e)) :
    defects (u ∘ s.foldL) + defects (u ∘ s.foldR) < 2 * defects u := by
  have hL (x : Torus d N) : (u ∘ s.foldL) (s.flip x) = (u ∘ s.foldL) x := by
    cases hx : s.left x <;> simp [foldL, s.swap, hx, s.invol _]
  have hR (x : Torus d N) : (u ∘ s.foldR) (s.flip x) = (u ∘ s.foldR) x := by
    cases hx : s.left x <;> simp [foldR, s.swap, hx, s.invol _]
  have hl : s.halfCost broken (u ∘ s.foldL) = s.halfCost broken u :=
    s.halfCost_congr broken fun x hx ↦ by simp [foldL, hx]
  have hr : s.halfCost broken (u ∘ s.foldR) = s.halfCost broken (u ∘ s.flip) :=
    s.halfCost_congr broken fun x hx ↦ by simp [foldR, hx]
  have hc : s.left e.2 ≠ s.left (tail e) := by simp [h₁, h₂]
  have hp : 0 < ∑ f ∈ s.cuts, broken (u (s.tip f)) (u (s.flip (s.tip f))) := by
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨e, mem_filter.mpr ⟨mem_univ _, hc⟩, ?_⟩
    rw [show s.tip e = e.2 by simp [tip, foldL, h₁], ← s.cross e hc]
    simp [broken, h₃]
  simp only [defects_eq_sum]
  rw [s.fold_cost broken broken_symm broken_self _ hL,
    s.fold_cost broken broken_symm broken_self _ hR, hl, hr, s.cost_split broken broken_symm]
  omega

end Mirror
end StatMech.Cubic.Domination
