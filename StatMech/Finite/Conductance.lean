module

public import StatMech.Finite.Bonds
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Sym.Sym2

/-!
# Effective conductance of a finite multigraph

The effective conductance between two vertices is defined by the Dirichlet principle, for a finite
set of edges of a `Network` with weights `y ≥ 0`. This file proves Rayleigh monotonicity, a test
that recognizes the minimizing potential, the splitting off of the edges that join the two vertices
directly, and that the conductance vanishes exactly when no path of positive weight joins them.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped ENNReal
namespace StatMech.Network

variable {V E : Type*} (G : Network V E) (y : E → ℝ)

/-- The Dirichlet energy of the potential `f` on the edges in `D` with conductances `y`. -/
def energy (D : Finset E) (f : V → ℝ) : ℝ :=
  ∑ e ∈ D, y e * (f (G.src e) - f (G.dst e)) ^ 2

/-- The effective conductance between `u` and `v` of the edges in `D`, by the Dirichlet principle:
the least energy of a potential that is `1` at `u` and `0` at `v`. -/
def conductance (D : Finset E) (u v : V) : ℝ :=
  ⨅ f : {f : V → ℝ // f u = 1 ∧ f v = 0}, G.energy y D f

/-- The effective resistance, which is `∞` when the conductance is zero. -/
def resistance (D : Finset E) (u v : V) : ℝ≥0∞ :=
  (ENNReal.ofReal (G.conductance y D u v))⁻¹

variable {G y}

theorem energy_nonneg (hy : ∀ e, 0 ≤ y e) (D : Finset E) (f : V → ℝ) : 0 ≤ G.energy y D f :=
  sum_nonneg fun e _ ↦ mul_nonneg (hy e) (sq_nonneg _)

theorem energy_mono (hy : ∀ e, 0 ≤ y e) {A B : Finset E} (h : A ⊆ B) (f : V → ℝ) :
    G.energy y A f ≤ G.energy y B f :=
  sum_le_sum_of_subset_of_nonneg h fun e _ _ ↦ mul_nonneg (hy e) (sq_nonneg _)

private theorem nonempty_potential {u v : V} (huv : u ≠ v) :
    Nonempty {f : V → ℝ // f u = 1 ∧ f v = 0} :=
  ⟨fun x ↦ if x = u then 1 else 0, by simp, by simp [huv.symm]⟩

/-- Every potential that is `1` at `u` and `0` at `v` bounds the conductance from above. -/
theorem conductance_le_energy (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} {f : V → ℝ}
    (hu : f u = 1) (hv : f v = 0) : G.conductance y D u v ≤ G.energy y D f :=
  ciInf_le (f := fun f : {f : V → ℝ // f u = 1 ∧ f v = 0} ↦ G.energy y D f)
    ⟨0, by rintro _ ⟨f, rfl⟩; exact energy_nonneg hy D f.1⟩ ⟨f, hu, hv⟩

theorem le_conductance (D : Finset E) {u v : V} (huv : u ≠ v) {c : ℝ}
    (h : ∀ f : V → ℝ, f u = 1 → f v = 0 → c ≤ G.energy y D f) : c ≤ G.conductance y D u v :=
  have := nonempty_potential huv
  le_ciInf fun f ↦ h f f.2.1 f.2.2

theorem conductance_nonneg (hy : ∀ e, 0 ≤ y e) (D : Finset E) (u v : V) :
    0 ≤ G.conductance y D u v :=
  Real.iInf_nonneg fun f ↦ energy_nonneg hy D f.1

/-- If all admissible potentials have the same energy `c`, then `c` is the conductance. -/
theorem conductance_eq_of_forall (D : Finset E) {u v : V} (huv : u ≠ v) {c : ℝ}
    (h : ∀ f : V → ℝ, f u = 1 → f v = 0 → G.energy y D f = c) : G.conductance y D u v = c := by
  have := nonempty_potential huv
  unfold conductance
  rw [iInf_congr fun f : {f : V → ℝ // f u = 1 ∧ f v = 0} ↦ h f f.2.1 f.2.2, ciInf_const]

/-- Sanity check: a single edge between `u` and `v` has its own weight as conductance. -/
theorem conductance_singleton (e : E) (h : G.src e ≠ G.dst e) :
    G.conductance y {e} (G.src e) (G.dst e) = y e :=
  conductance_eq_of_forall _ h fun f hu hv ↦ by simp [energy, hu, hv]

/-- Rayleigh monotonicity in the set of edges. -/
theorem conductance_mono (hy : ∀ e, 0 ≤ y e) {A B : Finset E} (h : A ⊆ B) {u v : V}
    (huv : u ≠ v) : G.conductance y A u v ≤ G.conductance y B u v :=
  le_conductance B huv fun f hu hv ↦ (conductance_le_energy hy A hu hv).trans (energy_mono hy h f)

/-- An admissible potential `h` has the least energy as soon as its bilinear energy with every
admissible potential `f` equals its own energy. -/
theorem conductance_eq_energy (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v)
    {h : V → ℝ} (hu : h u = 1) (hv : h v = 0)
    (H : ∀ f : V → ℝ, f u = 1 → f v = 0 →
      ∑ e ∈ D, y e * ((h (G.src e) - h (G.dst e)) * (f (G.src e) - f (G.dst e))) =
        G.energy y D h) :
    G.conductance y D u v = G.energy y D h := by
  refine le_antisymm (conductance_le_energy hy D hu hv) (le_conductance D huv fun f hfu hfv ↦ ?_)
  have h₀ : G.energy y D (fun x ↦ f x - h x) = G.energy y D f - 2 * G.energy y D h +
      G.energy y D h := by
    nth_rw 1 [← H f hfu hfv]
    simp only [energy, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ by ring
  linarith [energy_nonneg (G := G) hy D fun x ↦ f x - h x]

/-- The edges that join `u` and `v` directly add their total weight to the conductance. -/
theorem conductance_eq_add (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    G.conductance y D u v = ∑ e ∈ D with s(G.src e, G.dst e) = s(u, v), y e +
      G.conductance y (D.filter fun e ↦ s(G.src e, G.dst e) ≠ s(u, v)) u v := by
  have key : ∀ f : V → ℝ, f u = 1 → f v = 0 → G.energy y D f =
      ∑ e ∈ D with s(G.src e, G.dst e) = s(u, v), y e +
        G.energy y (D.filter fun e ↦ s(G.src e, G.dst e) ≠ s(u, v)) f := by
    intro f hu hv
    unfold energy
    rw [← sum_filter_add_sum_filter_not D fun e ↦ s(G.src e, G.dst e) = s(u, v)]
    congr 1
    refine sum_congr rfl fun e he ↦ ?_
    rcases Sym2.eq_iff.mp (mem_filter.mp he).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, hu, hv]
  refine le_antisymm ?_ (le_conductance D huv fun f hu hv ↦ ?_)
  · rw [← sub_le_iff_le_add']
    refine le_conductance _ huv fun f hu hv ↦ ?_
    rw [sub_le_iff_le_add', ← key f hu hv]
    exact conductance_le_energy hy D hu hv
  · rw [key f hu hv]
    gcongr
    exact conductance_le_energy hy _ hu hv

/-- Along a path of edges of positive weight, the squared potential difference is at most a
constant times the energy. -/
private theorem exists_sq_sub_le (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V}
    (h : G.Linked (D.filter fun e ↦ 0 < y e) u v) :
    ∃ K : ℝ, ∀ f : V → ℝ, (f u - f v) ^ 2 ≤ K * G.energy y D f := by
  have r : Relation.EqvGen (G.step (D.filter fun e ↦ 0 < y e)) u v := Quotient.exact h
  clear h
  induction r with
  | rel a b hr =>
    obtain ⟨e, he, rfl, rfl⟩ := hr
    obtain ⟨heD, hpos⟩ := mem_filter.mp he
    refine ⟨(y e)⁻¹, fun f ↦ ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact single_le_sum (f := fun e ↦ y e * (f (G.src e) - f (G.dst e)) ^ 2)
      (fun e _ ↦ mul_nonneg (hy e) (sq_nonneg _)) heD
  | refl a => exact ⟨0, fun f ↦ by simp⟩
  | symm a b _ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨K, fun f ↦ (sub_sq_comm (f b) (f a)).trans_le (hK f)⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨K, hK⟩ := ih₁
    obtain ⟨L, hL⟩ := ih₂
    refine ⟨2 * K + 2 * L, fun f ↦ ?_⟩
    nlinarith [hK f, hL f, sq_nonneg (f a - f b - (f b - f c))]

/-- The conductance vanishes exactly when no path of edges of positive weight joins `u` to `v`. -/
theorem conductance_eq_zero_iff (hy : ∀ e, 0 ≤ y e) (D : Finset E) {u v : V} (huv : u ≠ v) :
    G.conductance y D u v = 0 ↔ ¬ G.Linked (D.filter fun e ↦ 0 < y e) u v := by
  constructor
  · intro h₀ hl
    obtain ⟨K, hK⟩ := exists_sq_sub_le hy D hl
    have hK₁ : ∀ f : V → ℝ, f u = 1 → f v = 0 → 1 ≤ K * G.energy y D f := fun f hu hv ↦ by
      simpa [hu, hv] using hK f
    have hpos : 0 < K := by
      obtain ⟨f, hu, hv⟩ := nonempty_potential huv
      exact pos_of_mul_pos_left (one_pos.trans_le (hK₁ f hu hv)) (energy_nonneg hy D f)
    have := le_conductance (G := G) (y := y) D huv (c := K⁻¹) fun f hu hv ↦ by
      rw [inv_le_iff_one_le_mul₀' hpos]
      exact hK₁ f hu hv
    exact (inv_pos.mpr hpos).not_ge (this.trans_eq h₀)
  · intro hn
    refine le_antisymm ?_ (conductance_nonneg hy D u v)
    let f : V → ℝ := fun x ↦ if G.Linked (D.filter fun e ↦ 0 < y e) u x then 1 else 0
    refine (conductance_le_energy hy D (f := f) (ite_eq_left rfl) (ite_eq_right hn)).trans_eq ?_
    refine sum_eq_zero fun e he ↦ ?_
    rcases (hy e).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have hl := G.edge_linked (D.filter fun e ↦ 0 < y e) (mem_filter.mpr ⟨he, h⟩)
      have : f (G.src e) = f (G.dst e) :=
        if_congr ⟨fun h ↦ Eq.trans h hl, fun h ↦ Eq.trans h (Eq.symm hl)⟩ rfl rfl
      simp [this]

end StatMech.Network
