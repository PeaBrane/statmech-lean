module

public import StatMech.RandomCurrent.TorusCS
public import StatMech.RandomCurrent.TorusMirror

/-!
# Gaussian domination on the even torus

The reflection argument for the infrared bound of ADCS §3.3. To test a field it
suffices to maximize over its finite set of values. Among maximizers take one with
the fewest unequal neighboring pairs. Both reflections through such a pair are
still maximizers by Cauchy–Schwarz, but their mean number of unequal pairs is smaller.
-/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Torus
open Box

variable {N : ℕ} [NeZero N] {β : ℝ}

private theorem shifted_pos (β : ℝ) (u : Vertex N → ℝ) : 0 < shifted β u :=
  sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

private theorem shifted_flat (β : ℝ) (u : Vertex N → ℝ)
    (hu : ∀ e : Edge N, u e.2 = u (nextV e.1 e.2)) :
    shifted β u = shifted β (0 : Vertex N → ℝ) := by
  unfold shifted
  refine sum_congr rfl fun σ _ ↦ congrArg Real.exp (congrArg (-(β / 2) * ·) ?_)
  unfold edgeEnergy
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [hu e, sub_sub_sub_cancel_right, Pi.zero_apply, sub_zero]

/-- Reflection improvement for a single bond suffices for the global maximum.
Composing with all endomaps enumerates every field with values in the original range. -/
private theorem gaussian_of_reflections (cost : (Vertex N → ℝ) → ℕ)
    (href : ∀ (u : Vertex N → ℝ) (e : Edge N), u e.2 ≠ u (nextV e.1 e.2) →
      ∃ l r : Vertex N → Vertex N,
        shifted β u ^ 2 ≤ shifted β (u ∘ l) * shifted β (u ∘ r) ∧
        cost (u ∘ l) + cost (u ∘ r) < 2 * cost u) :
    Gaussian N β := by
  classical
  intro u
  let Z (f : Vertex N → Vertex N) := shifted β (u ∘ f)
  obtain ⟨g, -, hg⟩ := exists_max_image univ Z univ_nonempty
  let S := univ.filter fun f ↦ Z f = Z g
  have hS : S.Nonempty := ⟨g, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image S (fun f ↦ cost (u ∘ f)) hS
  have heq := (mem_filter.mp hf).2
  have hmax (k) : Z k ≤ Z f := (hg k (mem_univ _)).trans_eq heq.symm
  suffices hflat : ∀ e : Edge N, (u ∘ f) e.2 = (u ∘ f) (nextV e.1 e.2) from
    (hmax id).trans_eq (shifted_flat β _ hflat)
  intro e
  by_contra hne
  obtain ⟨l, r, hcs, hcost⟩ := href (u ∘ f) e hne
  have hZ (k) : 0 < Z k := shifted_pos β _
  change Z f ^ 2 ≤ Z (f ∘ l) * Z (f ∘ r) at hcs
  rw [sq] at hcs
  have hleft : Z f ≤ Z (f ∘ l) :=
    le_of_mul_le_mul_right
      (hcs.trans (mul_le_mul_of_nonneg_left (hmax _) (hZ _).le)) (hZ _)
  have hright : Z f ≤ Z (f ∘ r) :=
    le_of_mul_le_mul_left
      (hcs.trans (mul_le_mul_of_nonneg_right (hmax _) (hZ _).le)) (hZ _)
  have tied (k) (hk : Z f ≤ Z k) : cost (u ∘ f) ≤ cost (u ∘ k) :=
    hmin k (mem_filter.mpr ⟨mem_univ _, ((hmax k).antisymm hk).trans heq⟩)
  apply hcost.not_ge
  rw [two_mul]
  exact Nat.add_le_add (tied _ hleft) (tied _ hright)

/-- Gaussian domination for the nearest-neighbor Ising model on every even cubic torus. -/
theorem gaussian (heven : Even N) {β : ℝ} (hβ : 0 < β) : Gaussian N β := by
  refine gaussian_of_reflections defects fun u e hne ↦ ?_
  obtain ⟨s, h₁, h₂⟩ := exists_mirror heven e
  exact ⟨s.foldL, s.foldR, s.shifted_cs hβ u, s.defects_lt u e h₁ (by simp [h₂]) hne⟩

end StatMech.RandomCurrent.Torus
