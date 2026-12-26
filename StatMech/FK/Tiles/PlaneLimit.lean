module

public import StatMech.FK.Tiles.MixedDifference
public import Mathlib.Data.PNat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Passing the mixed difference estimate to a plane limit

At each fixed mesh and probe, take the large torus limit first. The finite estimate has the
same constant for every torus, so no rate of convergence or common volume threshold is needed.
The mesh can then tend to zero uniformly over the probes.

`TorusStencil.IsLimit.of_probes` reduces identification of the limiting norm to convergence of
the six vacuum expectations and the common positive normalisation. Convergence of these model
quantities and the finite diagram hypotheses remain inputs.
-/
@[expose] public section
noncomputable section
open Filter Real Topology
namespace StatMech.Tiles

/-- One torus with the two paths of a mixed difference. The side length may change along a
sequence. `B` is in units of the empty torus and is shared by all six evaluations. -/
structure TorusStencil where
  M : ℕ+
  D : Diagram M
  v : Tile M
  l : List ℤ
  m : List ℤ
  a : Fin 2 → ℤ
  b : ℤ
  B : ℝ

namespace TorusStencil

variable (t : TorusStencil) (lam : ℝ)

/-- The unnormalised mixed difference, before division by the empty torus. -/
def root : ℂ := t.D.stencil lam t.v t.l t.m t.a t.b

/-- The full denominator of the absolute mixed difference. -/
def denominator : ℝ := ‖(Diagram.empty t.M).value lam‖ * t.B

/-- A vacuum expectation. `none` leaves the first path unchanged, and `some e` extends it by two
steps in direction `e`. The second path is extended exactly when `u` is true. -/
def probe (e : Option (Fin 2)) (u : Bool) : ℂ :=
  t.D.twoPaths lam t.v (e.elim t.l fun i ↦ t.l ++ [t.a i, t.a i])
    (if u then t.m ++ [t.b, t.b] else t.m) / (Diagram.empty t.M).value lam

/-- The high combination of differences in `z` applied to a simple difference in `u`. -/
def mixed (H : Option (Fin 2) → Bool → ℂ) : ℂ :=
  ∑ e : Fin 2, Complex.I ^ (e : ℕ) *
    (H (some e) true - H none true - H (some e) false + H none false)

private theorem mixed_probe :
    mixed (t.probe lam) = t.root lam / (Diagram.empty t.M).value lam := by
  simp only [mixed, root, Diagram.stencil, Finset.sum_div, mul_div_assoc, add_div, sub_div]
  rfl

variable {lam} {c₀ A : ℝ} {T : ℕ → TorusStencil} {w : ℂ}

/-- A growing sequence of tori whose normalised mixed differences converge in magnitude to
`‖w‖`. The denominator need only be positive on a tail. -/
structure IsLimit (T : ℕ → TorusStencil) (lam : ℝ) (w : ℂ) : Prop where
  grows : Tendsto (fun k ↦ ((T k).M : ℕ)) atTop atTop
  positive : ∀ᶠ k in atTop, 0 < (T k).denominator lam
  converges : Tendsto (fun k ↦ ‖(T k).root lam‖ / (T k).denominator lam) atTop (𝓝 ‖w‖)

/-- With a common positive limit `B` of the normalisers, pointwise convergence to `Ξ` suffices
for the stencil of `H = Ξ / B`. Each of the six limits is at fixed mesh. -/
theorem IsLimit.of_probes (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hM : Tendsto (fun k ↦ ((T k).M : ℕ)) atTop atTop)
    {Ξ : Option (Fin 2) → Bool → ℂ} {B : ℝ} (hB : 0 < B)
    (hlim : Tendsto (fun k ↦ (T k).B) atTop (𝓝 B))
    (hΞ : ∀ e u, Tendsto (fun k ↦ (T k).probe lam e u) atTop (𝓝 (Ξ e u))) :
    IsLimit T lam (mixed fun e u ↦ Ξ e u / (B : ℂ)) := by
  refine ⟨hM, ?_, ?_⟩
  · filter_upwards [hlim.eventually (lt_mem_nhds hB)] with k hk
    exact mul_pos (Diagram.norm_value_empty_pos h₀ (by linarith [pi_pos])) hk
  have hm : Tendsto (fun k ↦ mixed ((T k).probe lam)) atTop (𝓝 (mixed Ξ)) := by
    unfold mixed
    refine tendsto_finsetSum _ fun e _ ↦ ?_
    exact ((((hΞ (some e) true).sub (hΞ none true)).sub (hΞ (some e) false)).add
      (hΞ none false)).const_mul _
  have he : mixed (fun e u ↦ Ξ e u / (B : ℂ)) = mixed Ξ / (B : ℂ) := by
    simp only [mixed, Finset.sum_div, mul_div_assoc, add_div, sub_div]
  rw [he, norm_div, Complex.norm_of_nonneg hB.le]
  refine (hm.norm.div hlim hB.ne').congr' ?_
  filter_upwards with k
  simp only [Pi.div_apply, mixed_probe, norm_div, div_div, denominator]

/-- If the plane mixed difference is nonzero, so is the root on every sufficiently large torus
of the sequence. -/
theorem IsLimit.eventually_ne_zero (h : IsLimit T lam w) (hw : w ≠ 0) :
    ∀ᶠ k in atTop, (T k).root lam ≠ 0 := by
  filter_upwards [h.converges.eventually (lt_mem_nhds (norm_pos_iff.mpr hw))] with k hk
  intro he
  simp [he] at hk

/-- The finite hypotheses may have different witnesses on each torus, at fixed values of
`lam`, `c₀`, `A`, `δ`, `K`, `J` and the mesh parameter `n`. -/
def Supported (lam c₀ A δ K : ℝ) (J n : ℕ) : Prop :=
  ∃ (r : ℕ) (f g : Flag t.M) (Ext : Diagram.Comb t.M → ℝ → Diagram.Comb t.M →
      Diagram.Comb t.M → Prop) (P Q : ℝ) (G : ℝ → ℝ) (β : Diagram t.M → ℝ),
    t.D.Geometry lam J r t.v t.l t.m t.a t.b f g ∧
    (∀ p ∈ t.D.stencilTerms lam t.v t.l t.m t.a t.b, β p.2 = β t.D) ∧
    Diagram.Inputs lam c₀ A δ K J n r t.D (t.D.stencilTerms lam t.v t.l t.m t.a t.b)
      Ext P Q G β t.B

/-- A limit to which the finite estimate applies. For a zero limit no finite hypotheses are
required. Otherwise they suffice eventually, for nonzero roots only. -/
def Approximated (lam c₀ A δ K : ℝ) (J n : ℕ) (w : ℂ) : Prop :=
  ∃ T : ℕ → TorusStencil, IsLimit T lam w ∧
    (w ≠ 0 → ∀ᶠ k in atTop, (T k).root lam ≠ 0 → (T k).Supported lam c₀ A δ K J n)

/-- **Uniform power saving for plane limits.** The loss `δ` is chosen before `K`, and the
constant before the mesh, the probes and their torus sequences. Multiplying by `n²` gives
uniform convergence to zero over all such limits. -/
theorem plane_power_saving (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hc₀ : 0 < c₀) (hA : 0 ≤ A)
    (J : ℕ) : ∃ δ > 0, ∀ K : ℝ, ∃ C > 0,
      (∀ n : ℕ, 2 ≤ n → ∀ w : ℂ, Approximated lam c₀ A δ K J n w →
        ‖w‖ ≤ C * (n : ℝ) ^ (-2 - c₀ / 4)) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, Approximated lam c₀ A δ K J n w →
        (n : ℝ) ^ 2 * ‖w‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := Diagram.stencil_le_of_geometry h₀ h₁ hc₀ hA J
  refine ⟨δ, hδ, fun K ↦ ?_⟩
  obtain ⟨C, hC⟩ := h K
  have hpos : 0 < max C 1 := one_pos.trans_le (le_max_right ..)
  have bound (n : ℕ) (hn : 2 ≤ n) (w : ℂ) (hw : Approximated lam c₀ A δ K J n w) :
      ‖w‖ ≤ max C 1 * (n : ℝ) ^ (-2 - c₀ / 4) := by
    by_cases he : w = 0
    · rw [he, norm_zero]
      positivity
    obtain ⟨T, ht, hs⟩ := hw
    refine le_trans (le_of_tendsto ht.converges ?_)
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    filter_upwards [ht.positive, ht.eventually_ne_zero he, hs he] with k hp hk hi
    obtain ⟨r, f, g, Ext, P, Q, G, β, hg, hβ, hI⟩ := hi hk
    apply (div_le_iff₀ hp).mpr
    rw [denominator, mul_comm ‖_‖, ← mul_assoc]
    exact hC _ n r (T k).D (T k).v (T k).l (T k).m (T k).a (T k).b f g Ext P Q G β
      (T k).B hn hg hβ hI
  refine ⟨max C 1, hpos, bound, fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ max C 1 * (n : ℝ) ^ (-(c₀ / 4))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by positivity : 0 < c₀ / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul (max C 1)
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds hε)] with n hn hsmall
  intro w hw
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ (n : ℝ) ^ 2 * (max C 1 * (n : ℝ) ^ (-2 - c₀ / 4)) :=
      mul_le_mul_of_nonneg_left (bound n hn w hw) (by positivity)
    _ = max C 1 * (n : ℝ) ^ (-(c₀ / 4)) := by
      rw [mul_left_comm, ← Real.rpow_two, ← Real.rpow_add hn']
      ring_nf
    _ < ε := hsmall

end TorusStencil
end StatMech.Tiles
