module

public import StatMech.Potts.Cubic.Domination.Split
public import StatMech.RandomCurrent.GaussianKernel

/-!
# Gaussian domination on the even periodic cube

Colors are placed at arbitrary points of a finite-dimensional space, and neighbours interact
through the squared distance of their shifted positions. The partition sum is largest when
the shift vanishes. To test a field it suffices to maximize over its finite set of values.
Among maximizers take one with the fewest disagreeing edges. Both reflections through such an
edge are still maximizers by Cauchy–Schwarz, but on average they have fewer disagreements.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Domination

variable {d N : ℕ} [NeZero N] {C I : Type*} [Fintype C] [Fintype I]

def gap (a b : I → ℝ) : ℝ := ∑ i, (a i - b i) ^ 2

theorem gap_comm (a b : I → ℝ) : gap a b = gap b a :=
  sum_congr rfl fun _ _ ↦ sub_sq_comm _ _

/-- Sum over the edges of the squared distance between the end values. -/
def energy (u : Torus d N → I → ℝ) : ℝ := ∑ e : Fin d × Torus d N, gap (u e.2) (u (tail e))

/-- Partition sum of colors placed at `s` and displaced by the field `u`. -/
def shifted (β : ℝ) (s : C → I → ℝ) (u : Torus d N → I → ℝ) : ℝ :=
  ∑ σ : Torus d N → C, Real.exp (-(β / 2) * energy fun x ↦ s (σ x) - u x)

namespace Mirror
variable (m : Mirror d N) (s : C → I → ℝ)

private abbrev L := {x : Torus d N // m.left x = true}

omit [NeZero N] in
private theorem flip_left {x : Torus d N} (hx : ¬m.left x = true) : m.left (m.flip x) = true := by
  simp [m.swap, hx]

omit [NeZero N] [Fintype C] in
private def halves : (Torus d N → C) ≃ (m.L → C) × (m.L → C) where
  toFun σ := (fun x ↦ σ x, fun x ↦ σ (m.flip x))
  invFun ab x := if hx : m.left x = true then ab.1 ⟨x, hx⟩ else ab.2 ⟨m.flip x, m.flip_left hx⟩
  left_inv σ := by
    funext x
    dsimp
    split
    · rfl
    · rw [m.invol x]
  right_inv ab := by
    apply Prod.ext <;> funext x
    · simp [x.property]
    · simp [m.swap, x.property, m.invol x]

private def part (u : m.L → I → ℝ) (a : m.L → C) (x : Torus d N) : I → ℝ :=
  if h : m.left x = true then s (a ⟨x, h⟩) - u ⟨x, h⟩ else 0

private def halfWeight (β : ℝ) (u : m.L → I → ℝ) (a : m.L → C) : ℝ :=
  Real.exp (-(β / 2) * m.halfCost gap (m.part s u a))

private def boundary (u : m.L → I → ℝ) (a : m.L → C) (e : m.cuts × I) : ℝ :=
  m.part s u a (m.tip e.1) e.2

private def glued (β : ℝ) (u v : m.L → I → ℝ) : ℝ :=
  ∑ a : m.L → C, ∑ b : m.L → C, m.halfWeight s β u a * m.halfWeight s β v b *
    Real.exp (-(β / 2) * ∑ e : m.cuts × I, (m.boundary s u a e - m.boundary s v b e) ^ 2)

private theorem shifted_glued (β : ℝ) (u : Torus d N → I → ℝ) :
    shifted β s u = m.glued s β (fun x ↦ u x) (fun x ↦ u (m.flip x)) := by
  let l : m.L → I → ℝ := fun x ↦ u x
  let r : m.L → I → ℝ := fun x ↦ u (m.flip x)
  let F (ab : (m.L → C) × (m.L → C)) :=
    m.halfWeight s β l ab.1 * m.halfWeight s β r ab.2 *
      Real.exp (-(β / 2) * ∑ e : m.cuts × I, (m.boundary s l ab.1 e - m.boundary s r ab.2 e) ^ 2)
  calc
    shifted β s u = ∑ σ, F (m.halves σ) := by
      refine sum_congr rfl fun σ _ ↦ ?_
      let f := fun x ↦ s (σ x) - u x
      have hl (x) (hx : m.left x = true) : m.part s l (m.halves σ).1 x = f x := by
        rw [part, dite_eq_left hx]
        rfl
      have hr (x) (hx : m.left x = true) : m.part s r (m.halves σ).2 x = (f ∘ m.flip) x := by
        rw [part, dite_eq_left hx]
        rfl
      have hc : (∑ e : m.cuts × I, (m.boundary s l (m.halves σ).1 e -
          m.boundary s r (m.halves σ).2 e) ^ 2) =
          ∑ e ∈ m.cuts, gap (f (m.tip e)) (f (m.flip (m.tip e))) := by
        rw [Fintype.sum_prod_type]
        simp only [boundary, hl _ (m.tip_left _), hr _ (m.tip_left _), Function.comp_apply]
        exact sum_coe_sort m.cuts (fun e ↦ gap (f (m.tip e)) (f (m.flip (m.tip e))))
      unfold F halfWeight energy
      rw [m.cost_split gap gap_comm f, m.halfCost_congr gap hl, m.halfCost_congr gap hr, hc,
        mul_add, mul_add, Real.exp_add, Real.exp_add]
    _ = ∑ ab, F ab := Equiv.sum_comp m.halves F
    _ = _ := Fintype.sum_prod_type F

/-- The shifted partition sum is log-convex under bond reflection. -/
theorem shifted_cs {β : ℝ} (hβ : 0 ≤ β) (u : Torus d N → I → ℝ) :
    shifted β s u ^ 2 ≤ shifted β s (u ∘ m.foldL) * shifted β s (u ∘ m.foldR) := by
  let l : m.L → I → ℝ := fun x ↦ u x
  let r : m.L → I → ℝ := fun x ↦ u (m.flip x)
  have hL : shifted β s (u ∘ m.foldL) = m.glued s β l l := by
    rw [m.shifted_glued]
    congr 1 <;> funext x <;> simp [l, foldL, m.swap, x.property, m.invol x]
  have hR : shifted β s (u ∘ m.foldR) = m.glued s β r r := by
    rw [m.shifted_glued]
    congr 1 <;> funext x <;> simp [r, foldR, m.swap, x.property]
  rw [hL, hR, m.shifted_glued]
  exact RandomCurrent.Torus.gaussian_cs (div_nonneg hβ zero_le_two) (m.halfWeight s β l)
    (m.halfWeight s β r) (m.boundary s l) (m.boundary s r)

end Mirror

variable {β : ℝ} (s : C → I → ℝ)

theorem shifted_pos [Nonempty C] (β : ℝ) (u : Torus d N → I → ℝ) : 0 < shifted β s u :=
  sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

/-- A field that agrees along every edge does not change the partition sum. -/
theorem shifted_flat (β : ℝ) (u : Torus d N → I → ℝ)
    (hu : ∀ e : Fin d × Torus d N, u e.2 = u (tail e)) :
    shifted β s u = shifted β s (0 : Torus d N → I → ℝ) := by
  unfold shifted energy gap
  refine sum_congr rfl fun σ _ ↦ congrArg Real.exp (congrArg (-(β / 2) * ·) ?_)
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [hu e, Pi.sub_apply, sub_sub_sub_cancel_right, Pi.zero_apply, sub_zero]

/-- Improvement by reflection at a single edge suffices for the global maximum. Composing with
all endomaps enumerates every field with values in the original range. -/
private theorem dominated_of_reflections [Nonempty C]
    (href : ∀ (u : Torus d N → I → ℝ) (e : Fin d × Torus d N), u e.2 ≠ u (tail e) →
      ∃ l r : Torus d N → Torus d N,
        shifted β s u ^ 2 ≤ shifted β s (u ∘ l) * shifted β s (u ∘ r) ∧
        defects (u ∘ l) + defects (u ∘ r) < 2 * defects u)
    (u : Torus d N → I → ℝ) : shifted β s u ≤ shifted β s (0 : Torus d N → I → ℝ) := by
  let Z (f : Torus d N → Torus d N) := shifted β s (u ∘ f)
  obtain ⟨g, -, hg⟩ := exists_max_image univ Z univ_nonempty
  let S := univ.filter fun f ↦ Z f = Z g
  have hS : S.Nonempty := ⟨g, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image S (fun f ↦ defects (u ∘ f)) hS
  have heq := (mem_filter.mp hf).2
  have hmax (k) : Z k ≤ Z f := (hg k (mem_univ _)).trans_eq heq.symm
  suffices hflat : ∀ e : Fin d × Torus d N, (u ∘ f) e.2 = (u ∘ f) (tail e) from
    (hmax id).trans_eq (shifted_flat s β _ hflat)
  intro e
  by_contra hne
  obtain ⟨l, r, hcs, hcost⟩ := href (u ∘ f) e hne
  have hZ (k) : 0 < Z k := shifted_pos s β _
  change Z f ^ 2 ≤ Z (f ∘ l) * Z (f ∘ r) at hcs
  rw [sq] at hcs
  have hleft : Z f ≤ Z (f ∘ l) := le_of_mul_le_mul_right
    (hcs.trans (mul_le_mul_of_nonneg_left (hmax _) (hZ _).le)) (hZ _)
  have hright : Z f ≤ Z (f ∘ r) := le_of_mul_le_mul_left
    (hcs.trans (mul_le_mul_of_nonneg_right (hmax _) (hZ _).le)) (hZ _)
  have tied (k) (hk : Z f ≤ Z k) : defects (u ∘ f) ≤ defects (u ∘ k) :=
    hmin k (mem_filter.mpr ⟨mem_univ _, ((hmax k).antisymm hk).trans heq⟩)
  apply hcost.not_ge
  rw [two_mul]
  exact Nat.add_le_add (tied _ hleft) (tied _ hright)

/-- **Gaussian domination** on every even periodic cube, for any finite set of colors placed at
arbitrary points of a finite-dimensional space: no displacement field increases the
partition sum. -/
theorem shifted_le (hN : Even N) (hβ : 0 ≤ β) (u : Torus d N → I → ℝ) :
    shifted β s u ≤ shifted β s (0 : Torus d N → I → ℝ) := by
  rcases isEmpty_or_nonempty C with hC | hC
  · simp [shifted]
  refine dominated_of_reflections s (fun u e hne ↦ ?_) u
  obtain ⟨m, h₁, h₂⟩ := exists_mirror hN e
  exact ⟨m.foldL, m.foldR, m.shifted_cs s hβ u, m.defects_lt u e h₁ (by simp [h₂]) hne⟩

end StatMech.Cubic.Domination
