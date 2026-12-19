module

public import StatMech.RandomCurrent.TorusMirrorBase

/-! Splitting a symmetric edge cost across a bond reflection. The two folds have
no variation across the cut. If a crossing bond has distinct values, at least one
fold therefore has fewer defects than the original configuration. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {N : ℕ} [NeZero N]

/-- Number of bonds with unequal endpoint values, counting parallel bonds separately. -/
def defects (u : Vertex N → ℝ) : ℕ :=
  (univ.filter fun e : Edge N ↦ u e.2 ≠ u (nextV e.1 e.2)).card

namespace Mirror
variable (s : Mirror N)

def foldL (x : Vertex N) : Vertex N := if s.left x then x else s.flip x

def foldR (x : Vertex N) : Vertex N := if s.left x then s.flip x else x

def cuts : Finset (Edge N) := univ.filter fun e ↦ s.left e.2 ≠ s.left (nextV e.1 e.2)

/-- The left endpoint of a crossing edge. -/
def tip (e : Edge N) : Vertex N := s.foldL e.2

theorem tip_left (e : Edge N) : s.left (s.tip e) = true := by
  cases hx : s.left e.2 <;> simp [tip, foldL, hx, s.swap]

variable {A R : Type*} [AddCommMonoid R]

def halfCost (g : A → A → R) (u : Vertex N → A) : R :=
  ∑ e : Edge N, if s.left e.2 ∧ s.left (nextV e.1 e.2) then g (u e.2) (u (nextV e.1 e.2)) else 0

theorem halfCost_congr (g : A → A → R) {u v : Vertex N → A}
    (h : ∀ x, s.left x → u x = v x) : s.halfCost g u = s.halfCost g v := by
  unfold halfCost
  refine sum_congr rfl fun e _ ↦ ?_
  split
  · next hx => rw [h _ hx.1, h _ hx.2]
  · rfl

private theorem halfCost_flip (g : A → A → R) (hg : ∀ x y, g x y = g y x)
    (u : Vertex N → A) :
    s.halfCost g (u ∘ s.flip) =
      ∑ e : Edge N, if ¬s.left e.2 ∧ ¬s.left (nextV e.1 e.2)
        then g (u e.2) (u (nextV e.1 e.2)) else 0 := by
  unfold halfCost
  rw [← Equiv.sum_comp s.edgePerm]
  refine sum_congr rfl fun e _ ↦ ?_
  rcases s.ends e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₂, h₁]
    simp [s.swap, s.invol _]
  · rw [h₁, h₂]
    simp [s.swap, s.invol _, and_comm, hg]

/-- Reflection identifies both half sums with sums over the same set of bonds,
with one interaction between the two copies for each crossing bond. -/
theorem cost_split (g : A → A → R) (hg : ∀ x y, g x y = g y x) (u : Vertex N → A) :
    (∑ e : Edge N, g (u e.2) (u (nextV e.1 e.2))) =
      s.halfCost g u + s.halfCost g (u ∘ s.flip) +
        ∑ e ∈ s.cuts, g (u (s.tip e)) (u (s.flip (s.tip e))) := by
  rw [s.halfCost_flip g hg, halfCost, cuts, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hc : s.left e.2 = s.left (nextV e.1 e.2)
  · cases hx : s.left e.2 <;> simp [← hc, hx]
  · have he := s.cross e.1 e.2 hc
    cases hx : s.left e.2 <;> simp [he, tip, foldL, hx, s.swap, s.invol _, hg]

def halfEnergy (u : Vertex N → ℝ) : ℝ := s.halfCost (fun x y ↦ (x - y) ^ 2) u

theorem halfEnergy_congr {u v : Vertex N → ℝ} (h : ∀ x, s.left x → u x = v x) :
    s.halfEnergy u = s.halfEnergy v :=
  s.halfCost_congr _ h

theorem energy_split (u : Vertex N → ℝ) :
    edgeEnergy u = s.halfEnergy u + s.halfEnergy (u ∘ s.flip) +
      ∑ e ∈ s.cuts, (u (s.tip e) - u (s.flip (s.tip e))) ^ 2 :=
  s.cost_split (fun x y ↦ (x - y) ^ 2) sub_sq_comm u

/-- Both copies of a folded configuration have identical internal cost and no cut cost. -/
theorem fold_cost (g : A → A → R) (hg : ∀ x y, g x y = g y x) (hz : ∀ x, g x x = 0)
    (u : Vertex N → A) (hu : ∀ x, u (s.flip x) = u x) :
    (∑ e : Edge N, g (u e.2) (u (nextV e.1 e.2))) =
      s.halfCost g u + s.halfCost g u := by
  rw [s.cost_split g hg, show u ∘ s.flip = u from funext hu]
  simp [hu, hz]

private def broken (x y : ℝ) : ℕ := if x ≠ y then 1 else 0

private theorem broken_symm (x y : ℝ) : broken x y = broken y x := by
  simp only [broken, ne_comm]

private theorem broken_self (x : ℝ) : broken x x = 0 := by simp [broken]

private theorem defects_eq_sum (u : Vertex N → ℝ) :
    defects u = ∑ e : Edge N, broken (u e.2) (u (nextV e.1 e.2)) := by
  simp only [defects, broken, sum_boole, Nat.cast_id]

/-- A disagreement on the reflecting plane gives strict improvement in the sum of
the two defect counts. This is the tie breaker in the maximization argument. -/
theorem defects_lt (u : Vertex N → ℝ) (e : Edge N) (h₁ : s.left e.2)
    (h₂ : ¬ s.left (nextV e.1 e.2)) (h₃ : u e.2 ≠ u (nextV e.1 e.2)) :
    defects (u ∘ s.foldL) + defects (u ∘ s.foldR) < 2 * defects u := by
  have hL (x : Vertex N) : (u ∘ s.foldL) (s.flip x) = (u ∘ s.foldL) x := by
    cases hx : s.left x <;> simp [foldL, s.swap, hx, s.invol _]
  have hR (x : Vertex N) : (u ∘ s.foldR) (s.flip x) = (u ∘ s.foldR) x := by
    cases hx : s.left x <;> simp [foldR, s.swap, hx, s.invol _]
  have hl : s.halfCost broken (u ∘ s.foldL) = s.halfCost broken u :=
    s.halfCost_congr broken fun x hx ↦ by simp [foldL, hx]
  have hr : s.halfCost broken (u ∘ s.foldR) = s.halfCost broken (u ∘ s.flip) :=
    s.halfCost_congr broken fun x hx ↦ by simp [foldR, hx]
  have hc : s.left e.2 ≠ s.left (nextV e.1 e.2) := by simp [h₁, h₂]
  have hp : 0 < ∑ f ∈ s.cuts, broken (u (s.tip f)) (u (s.flip (s.tip f))) := by
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨e, mem_filter.mpr ⟨mem_univ _, hc⟩, ?_⟩
    rw [show s.tip e = e.2 by simp [tip, foldL, h₁], ← s.cross e.1 e.2 hc]
    simp [broken, h₃]
  simp only [defects_eq_sum]
  rw [s.fold_cost broken broken_symm broken_self _ hL,
    s.fold_cost broken broken_symm broken_self _ hR, hl, hr, s.cost_split broken broken_symm]
  omega

end Mirror
end StatMech.RandomCurrent.Torus
