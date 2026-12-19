module

public import StatMech.RandomCurrent.TorusBound
public import StatMech.RandomCurrent.TorusZero
public import StatMech.RandomCurrent.LatticePlacement
public import StatMech.RandomCurrent.PinBox

/-! Take the periodic-volume limit in the subcritical region, then let the temperature
approach the critical point, as in ADS §3.3. All test sets remain fixed during both limits. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace StatMech.RandomCurrent.Torus
open Box NearestNeighbor

/-- Place all the test sites simultaneously, preserving the integer displacements
before reduction modulo the period. -/
theorem eventually_place (B : Finset (Fin 3 → ℤ)) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin 3 → ℤ) → Vertex (2 * (n + 1)),
      ∀ x ∈ B, ∀ y ∈ B, coord (f x) - coord (f y) = x - y := by
  let a : Vertex 1 := fun _ => 0
  obtain ⟨k, _, U, _, hu⟩ := exists_lattice_placement B a
  filter_upwards [eventually_ge_atTop k] with n hn
  have hs : ∀ _ : Fin 3, 0 + k ≤ 2 * (n + 1) := fun _ => by omega
  refine ⟨fun x => translate (fun _ => 0) hs (U x a), ?_⟩
  intro x hx y hy
  funext i
  simpa only [Pi.sub_apply, coord, translate_val, zero_add] using hu x hx y hy i

private theorem subcritical_bound {β : ℝ} (hβ : 0 < β) (hz : Box.spontaneous β = 0)
    (hg : ∀ (n : ℕ) [NeZero n], Gaussian (2 * n) β) (B : Finset (Fin 3 → ℤ))
    (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (hcomp : ∀ x ∈ B, ∀ y ∈ B, ∀ᶠ n : ℕ in atTop,
      ∀ a b : Vertex (2 * (n + 1)), coord a - coord b = x - y → C x y ≤ two β a b) :
    ∑ x ∈ B, ∑ y ∈ B, C x y ≤ (2 / β) * ∑ x ∈ B, ∑ y ∈ B, green (x - y) := by
  have hG (x y : Fin 3 → ℤ) :
      Tendsto (fun n => greenSum (n + 1) (x - y)) atTop (𝓝 (green (x - y))) :=
    (greenSum_tendsto le_rfl _).comp (tendsto_add_atTop_nat 1)
  have hlim := ((tendsto_pair_sum B hG).const_mul (2 / β)).add
    (((zeroMode_tendsto hβ hz).const_mul 2).mul_const ((B.card : ℝ)^2))
  rw [mul_zero, zero_mul, add_zero] at hlim
  apply ge_of_tendsto hlim
  have hpair : ∀ᶠ n : ℕ in atTop, ∀ x ∈ B, ∀ y ∈ B,
      ∀ a b : Vertex (2 * (n + 1)), coord a - coord b = x - y → C x y ≤ two β a b :=
    (eventually_all_finset B).mpr fun x hx =>
      (eventually_all_finset B).mpr fun y hy => hcomp x hx y hy
  filter_upwards [hpair, eventually_place B] with n hp hplace
  obtain ⟨f, hf⟩ := hplace
  have heq : (∑ x ∈ B, ∑ y ∈ B, greenSum (n + 1) (coord (f x) - coord (f y))) =
      ∑ x ∈ B, ∑ y ∈ B, greenSum (n + 1) (x - y) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => congrArg _ (hf x hx y hy)
  have ht' := torus_bound hβ (hg (n + 1)) B f
  rw [heq] at ht'
  exact le_trans (sum_le_sum fun x hx =>
    sum_le_sum fun y hy => hp x hx y hy _ _ (hf x hx y hy)) ht'

/-- Uniform averaged infrared estimate for any family of finite kernels that
embeds below the periodic two-point function, pair by pair. -/
theorem averaged_bound {βc : ℝ} (hβc : 0 < βc)
    (hsub : ∀ β ∈ Set.Ioo 0 βc, Box.spontaneous β = 0)
    (hg : ∀ (n : ℕ) [NeZero n] (β : ℝ), 0 < β → Gaussian (2 * n) β)
    (B : Finset (Fin 3 → ℤ)) (C : ℝ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (hc : ∀ x y, Continuous (fun β => C β x y))
    (hcomp : ∀ β ∈ Set.Ioo 0 βc, ∀ x ∈ B, ∀ y ∈ B, ∀ᶠ n : ℕ in atTop,
      ∀ a b : Vertex (2 * (n + 1)), coord a - coord b = x - y → C β x y ≤ two β a b) :
    ∑ x ∈ B, ∑ y ∈ B, C βc x y ≤ (2 / βc) * ∑ x ∈ B, ∑ y ∈ B, green (x - y) := by
  have hscale : Tendsto (fun β : ℝ => 2 / β) (𝓝[<] βc) (𝓝 (2 / βc)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div tendsto_id hβc.ne')
  have hleft (x y) : Tendsto (fun β => C β x y) (𝓝[<] βc) (𝓝 (C βc x y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((hc x y).tendsto βc)
  apply le_of_tendsto_of_tendsto (tendsto_pair_sum B hleft) (hscale.mul_const _)
  filter_upwards [Ioo_mem_nhdsLT hβc] with β hβ
  exact subcritical_bound hβ.1 (hsub β hβ) (fun n _ => hg n β hβ.1) B (C β) (hcomp β hβ)

end StatMech.RandomCurrent.Torus
