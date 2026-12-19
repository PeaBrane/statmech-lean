module

public import StatMech.RandomCurrent.TorusSplit
public import StatMech.RandomCurrent.GaussianKernel

/-! Cauchy–Schwarz across a bond reflection. The crossing bonds give a Gaussian
kernel on the values of the shifted spins along the interface. -/
@[expose] public section
noncomputable section
namespace StatMech.RandomCurrent.Torus.Mirror
open Box Finset

variable {N : ℕ} [NeZero N] (s : Mirror N)

private abbrev L := {x : Vertex N // s.left x = true}
private abbrev Spins := s.L → Bit

private def halves : (Vertex N → Bit) ≃ s.Spins × s.Spins where
  toFun σ := (fun x => σ x, fun x => σ (s.flip x))
  invFun ab x :=
    if hx : s.left x = true then ab.1 ⟨x, hx⟩
    else ab.2 ⟨s.flip x, by simp [s.swap, hx]⟩
  left_inv σ := by
    funext x
    dsimp
    split
    · rfl
    · rw [s.invol x]
  right_inv ab := by
    apply Prod.ext <;> funext x
    · simp [x.property]
    · simp [s.swap, x.property, s.invol x]

private def part (u : s.L → ℝ) (a : s.Spins) (x : Vertex N) : ℝ :=
  if h : s.left x = true then spin (a ⟨x, h⟩) - u ⟨x, h⟩ else 0

private def halfWeight (β : ℝ) (u : s.L → ℝ) (a : s.Spins) : ℝ :=
  Real.exp (-(β / 2) * s.halfEnergy (s.part u a))

private def boundary (u : s.L → ℝ) (a : s.Spins) (e : s.cuts) : ℝ :=
  s.part u a (s.tip e)

private def glued (β : ℝ) (u v : s.L → ℝ) : ℝ :=
  ∑ a : s.Spins, ∑ b : s.Spins,
    s.halfWeight β u a * s.halfWeight β v b *
      Real.exp (-(β / 2) * ∑ e : s.cuts, (s.boundary u a e - s.boundary v b e) ^ 2)

private theorem shifted_glued (β : ℝ) (u : Vertex N → ℝ) :
    shifted β u = s.glued β (fun x => u x) (fun x => u (s.flip x)) := by
  let l : s.L → ℝ := fun x => u x
  let r : s.L → ℝ := fun x => u (s.flip x)
  let F (ab : s.Spins × s.Spins) :=
    s.halfWeight β l ab.1 * s.halfWeight β r ab.2 *
      Real.exp (-(β / 2) * ∑ e : s.cuts, (s.boundary l ab.1 e - s.boundary r ab.2 e) ^ 2)
  calc
    shifted β u = ∑ σ, F (s.halves σ) := by
      refine sum_congr rfl fun σ _ => ?_
      let f := fun x => spin (σ x) - u x
      have hl (x) (hx : s.left x = true) :
          s.part l (s.halves σ).1 x = f x := by
        rw [part, dite_eq_left hx]
        rfl
      have hr (x) (hx : s.left x = true) :
          s.part r (s.halves σ).2 x = (f ∘ s.flip) x := by
        rw [part, dite_eq_left hx]
        rfl
      have hc : (∑ e : s.cuts, (s.boundary l (s.halves σ).1 e -
          s.boundary r (s.halves σ).2 e) ^ 2) =
          ∑ e ∈ s.cuts, (f (s.tip e) - f (s.flip (s.tip e))) ^ 2 := by
        simp only [boundary, hl _ (s.tip_left _), hr _ (s.tip_left _), Function.comp_apply]
        exact sum_coe_sort s.cuts (fun e => (f (s.tip e) - f (s.flip (s.tip e))) ^ 2)
      unfold F halfWeight
      rw [s.energy_split f, s.halfEnergy_congr hl, s.halfEnergy_congr hr, hc,
        mul_add, mul_add, Real.exp_add, Real.exp_add]
    _ = ∑ ab, F ab := Equiv.sum_comp s.halves F
    _ = _ := Fintype.sum_prod_type F

/-- The shifted partition function is log-convex under bond reflection. -/
theorem shifted_cs {β : ℝ} (hβ : 0 < β) (u : Vertex N → ℝ) :
    shifted β u ^ 2 ≤ shifted β (u ∘ s.foldL) * shifted β (u ∘ s.foldR) := by
  let l : s.L → ℝ := fun x => u x
  let r : s.L → ℝ := fun x => u (s.flip x)
  have hL : shifted β (u ∘ s.foldL) = s.glued β l l := by
    rw [s.shifted_glued]
    congr 1 <;> funext x <;> simp [l, foldL, s.swap, x.property, s.invol x]
  have hR : shifted β (u ∘ s.foldR) = s.glued β r r := by
    rw [s.shifted_glued]
    congr 1 <;> funext x <;> simp [r, foldR, s.swap, x.property]
  rw [hL, hR, s.shifted_glued]
  exact gaussian_cs (half_pos hβ).le (s.halfWeight β l) (s.halfWeight β r)
    (s.boundary l) (s.boundary r)

end StatMech.RandomCurrent.Torus.Mirror
