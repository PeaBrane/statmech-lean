module

public import StatMech.RandomCurrent.Common
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The current representation of finite Ising correlations (ADCS, equations (2.3)–(2.4)).
Expanding each Boltzmann factor in the two characters of ℤ/2ℤ and summing over spins
imposes the flux constraint. Couplings can have either sign throughout. -/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*}

/-- Encode the two spin values by bits, with the plus spin at zero. -/
def spin (u : Bit) : ℝ := if u = 0 then 1 else -1

private theorem bit_cases : ∀ u : Bit, u = 0 ∨ u = 1 := by decide

@[simp] theorem spin_zero : spin 0 = 1 := ite_eq_left rfl

@[simp] theorem spin_one : spin 1 = -1 := ite_eq_right one_ne_zero

theorem spin_add (u v : Bit) : spin (u + v) = spin u * spin v := by
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    simp [show (1 : Bit) + 1 = 0 by decide]

@[simp] theorem spin_mul_self (u : Bit) : spin u * spin u = 1 := by
  rcases bit_cases u with rfl | rfl <;> simp

theorem spin_sum (s : Finset E) (f : E → Bit) :
    spin (∑ e ∈ s, f e) = ∏ e ∈ s, spin (f e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih => rw [sum_insert he, prod_insert he, spin_add, ih]

private theorem exp_edge (t : ℝ) (u : Bit) :
    Real.exp (t * spin u) = ∑ p : Bit, spin (p * u) * single t p := by
  rw [show (univ : Finset Bit) = {0, 1} by decide, sum_pair (by decide : (0 : Bit) ≠ 1)]
  rcases bit_cases u with rfl | rfl
  · simp [single, Real.cosh_add_sinh]
  · simp [single, ← sub_eq_add_neg, Real.cosh_sub_sinh]

variable [Fintype E] (G : Network V E) (J : E → ℝ)

/-- The Boltzmann factor, with inverse temperature absorbed into the couplings. -/
def spinWeight (σ : V → Bit) : ℝ :=
  Real.exp (∑ e, J e * (spin (σ (G.src e)) * spin (σ (G.dst e))))

theorem spinWeight_expand [DecidableEq E] (σ : V → Bit) :
    spinWeight G J σ = ∑ p, spin (flux G p σ) * mass J p := by
  simp only [spinWeight, Real.exp_sum, ← spin_add, exp_edge]
  rw [Fintype.prod_sum]
  exact Fintype.sum_congr _ _ fun p ↦ by rw [prod_mul_distrib, flux, spin_sum, mass]

theorem flux_add_color (p : E → Bit) (σ τ : V → Bit) :
    flux G p (σ + τ) = flux G p σ + flux G p τ := by
  simp only [flux, Pi.add_apply, ← sum_add_distrib]
  exact Fintype.sum_congr _ _ fun e ↦ by rw [add_add_add_comm, mul_add]

variable [Fintype V] [DecidableEq V]

/-- If the sources disagree, translating by a distinguishing coloring reverses the sign. -/
theorem spin_orthogonality (a b : (V → Bit) → Bit)
    (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) (hb : ∀ σ τ, b (σ + τ) = b σ + b τ) :
    (∑ σ, spin (a σ) * spin (b σ)) = if b = a then (2 : ℝ) ^ Fintype.card V else 0 := by
  by_cases h : b = a
  · subst b
    simp [Bit, ZMod.card]
  rw [ite_eq_right h]
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
  have ht : spin (a τ) * spin (b τ) = -1 := by
    rcases bit_cases (a τ) with h₁ | h₁ <;> rcases bit_cases (b τ) with h₂ | h₂ <;>
      simp [h₁, h₂] at hτ ⊢
  apply eq_zero_of_neg_eq
  rw [← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.addLeft τ) _ _ fun σ ↦ ?_
  change _ = spin (a (τ + σ)) * spin (b (τ + σ))
  rw [ha, hb, spin_add, spin_add, mul_mul_mul_comm, ht, neg_one_mul]

variable [DecidableEq E]

/-- A prescribed spin insertion selects exactly those edge parities with matching flux. -/
theorem spinSum_eq (a : (V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    (∑ σ, spin (a σ) * spinWeight G J σ) = 2 ^ Fintype.card V * Z G J a := by
  simp only [spinWeight_expand, mul_sum, ← mul_assoc]
  rw [sum_comm, Z, mul_sum]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  rw [← sum_mul, spin_orthogonality a _ ha (flux_add_color G p)]
  split <;> simp

theorem spinPartition_eq :
    (∑ σ, spinWeight G J σ) = 2 ^ Fintype.card V * Z G J 0 := by
  simpa using spinSum_eq G J 0 (by simp)

omit [DecidableEq E] in
theorem spinPartition_pos : 0 < ∑ σ, spinWeight G J σ :=
  sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

/-- Summing the spins gives strict positivity even for signed couplings. -/
theorem Z_zero_pos_signed : 0 < Z G J 0 := by
  have h := spinPartition_pos G J
  rw [spinPartition_eq] at h
  exact pos_of_mul_pos_right h (pow_pos two_pos _).le

/-- The ratio of current masses gives the Ising expectation of the source character. -/
theorem corr_eq_spin (a : (V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr G J a = (∑ σ, spin (a σ) * spinWeight G J σ) / ∑ σ, spinWeight G J σ := by
  rw [spinSum_eq G J a ha, spinPartition_eq, mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]
  rfl

theorem corr_pair_eq_spin (x y : V) :
    corr G J (pair x y) =
      (∑ σ : V → Bit, spin (σ x) * spin (σ y) * spinWeight G J σ) / ∑ σ, spinWeight G J σ := by
  rw [corr_eq_spin G J _ (fun σ τ ↦ add_add_add_comm (σ x) (τ x) (σ y) (τ y))]
  simp only [pair, spin_add]

/-- A nonadditive source never occurs. Every other normalized current sum is the
expectation of a sign, including for signed couplings. -/
theorem abs_corr_le_one (a : (V → Bit) → Bit) : |corr G J a| ≤ 1 := by
  by_cases ha : ∀ σ τ, a (σ + τ) = a σ + a τ
  · have hp := spinPartition_pos G J
    rw [corr_eq_spin G J a ha, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
    have hw : 0 < spinWeight G J σ := Real.exp_pos _
    rw [abs_mul, abs_of_pos hw]
    rcases bit_cases (a σ) with h | h <;> simp [h]
  · have hz : ∀ p, flux G p ≠ a := by
      rintro p rfl
      exact ha (flux_add_color G p)
    simp [corr, Z, hz]

/-! ### The ghost vertex and a pinning field

The map to spins relative to the ghost is exactly two-to-one. This removes the ghost
normalization from every correlation, including insertions of odd cardinality. -/

/-- One auxiliary vertex and a ghost edge at every site. Zero couplings are allowed. -/
def ghostNetwork : Network (Option V) (E ⊕ V) where
  src := Sum.elim (fun e ↦ some (G.src e)) some
  dst := Sum.elim (fun e ↦ some (G.dst e)) (fun _ ↦ none)

variable (h : V → ℝ)

def ghostCoupling : E ⊕ V → ℝ := Sum.elim J h

/-- Choosing `h v = β * g v` with exterior degree `g` gives plus boundary conditions. -/
def fieldWeight (σ : V → Bit) : ℝ :=
  spinWeight G J σ * Real.exp (∑ v, h v * spin (σ v))

def relative (σ : Option V → Bit) : V → Bit := fun v ↦ σ (some v) + σ none

omit [Fintype V] [DecidableEq V] in
theorem relative_add (σ τ : Option V → Bit) : relative (σ + τ) = relative σ + relative τ := by
  funext v
  exact add_add_add_comm (σ (some v)) (τ (some v)) (σ none) (τ none)

omit [Fintype V] [DecidableEq V] in
theorem pair_relative (x y : V) :
    (pair x y) ∘ relative = pair (some x) (some y) := by
  funext σ
  simp only [Function.comp_apply, pair, relative]
  rw [add_add_add_comm, ZModModule.add_self, add_zero]

/-- Keep the ghost bit alongside the relative coloring to recover the original coloring. -/
def relativeEquiv : (Option V → Bit) ≃ Bit × (V → Bit) where
  toFun σ := (σ none, relative σ)
  invFun b := fun v ↦ Option.casesOn v b.1 (fun x ↦ b.2 x + b.1)
  left_inv σ := by
    funext v
    cases v <;> simp [relative, add_assoc, ZModModule.add_self]
  right_inv b := by
    refine Prod.ext rfl ?_
    funext x
    simp [relative, add_assoc, ZModModule.add_self]

omit [DecidableEq E] [DecidableEq V] in
theorem spinWeight_ghost (σ : Option V → Bit) :
    spinWeight (ghostNetwork G) (ghostCoupling J h) σ = fieldWeight G J h (relative σ) := by
  rw [fieldWeight, spinWeight, spinWeight, Fintype.sum_sum_type, Real.exp_add]
  congr 2
  · refine Fintype.sum_congr _ _ fun e ↦ ?_
    change J e * _ = J e * _
    simp only [ghostNetwork, Sum.elim_inl, ← spin_add]
    rw [show relative σ (G.src e) + relative σ (G.dst e) =
        σ (some (G.src e)) + σ (some (G.dst e)) from
      congrFun (pair_relative (G.src e) (G.dst e)) σ]
  · exact Fintype.sum_congr _ _ fun x ↦ congrArg (h x * ·) (spin_add _ _).symm

omit [DecidableEq E] in
theorem sum_ghost_eq (f : (V → Bit) → ℝ) :
    (∑ σ, f (relative σ) * spinWeight (ghostNetwork G) (ghostCoupling J h) σ) =
      2 * ∑ σ, f σ * fieldWeight G J h σ := by
  simp only [spinWeight_ghost]
  let F : Bit × (V → Bit) → ℝ := fun b ↦ f b.2 * fieldWeight G J h b.2
  calc
    _ = ∑ b, F b := Equiv.sum_comp relativeEquiv F
    _ = _ := by rw [Fintype.sum_prod_type]; simp [F, Bit, ZMod.card]

/-- A source on the ordinary vertices automatically determines the ghost parity. -/
theorem corr_ghost_eq_field (a : (V → Bit) → Bit) (ha : ∀ σ τ, a (σ + τ) = a σ + a τ) :
    corr (ghostNetwork G) (ghostCoupling J h) (a ∘ relative) =
      (∑ σ, spin (a σ) * fieldWeight G J h σ) / ∑ σ, fieldWeight G J h σ := by
  have hadd : ∀ σ τ, (a ∘ relative) (σ + τ) = (a ∘ relative) σ + (a ∘ relative) τ := by
    intro σ τ
    simp only [Function.comp_apply, relative_add, ha]
  have hpart := sum_ghost_eq G J h (fun _ ↦ 1)
  simp only [one_mul] at hpart
  rw [corr_eq_spin (ghostNetwork G) (ghostCoupling J h) _ hadd, hpart]
  change (∑ σ, (spin ∘ a) (relative σ) * _) / _ = _
  rw [sum_ghost_eq G J h (spin ∘ a), mul_div_mul_left _ _ two_ne_zero]
  rfl

theorem corr_ghost_eq_magnetization (x : V) :
    corr (ghostNetwork G) (ghostCoupling J h) (pair (some x) none) =
      (∑ σ, spin (σ x) * fieldWeight G J h σ) / ∑ σ, fieldWeight G J h σ :=
  corr_ghost_eq_field G J h (fun σ ↦ σ x) (fun _ _ ↦ rfl)

theorem corr_ghost_pair_eq_spin (x y : V) :
    corr (ghostNetwork G) (ghostCoupling J h) (pair (some x) (some y)) =
      (∑ σ, spin (σ x) * spin (σ y) * fieldWeight G J h σ) / ∑ σ, fieldWeight G J h σ := by
  rw [← pair_relative, corr_ghost_eq_field G J h (pair x y)
    (fun σ τ ↦ add_add_add_comm (σ x) (τ x) (σ y) (τ y))]
  simp only [pair, spin_add]

omit [Fintype E] [Fintype V] in
theorem mask_ghostCoupling (I : Finset E) :
    mask (I.map .inl) (ghostCoupling J h) = ghostCoupling (mask I J) 0 := by
  funext e
  cases e <;> simp [mask, ghostCoupling, mem_map]

/-- The first current has only ordinary edges in the free-plus switching identity. -/
theorem corr_mask_ghost_pair (x y : V) :
    corr (ghostNetwork G) (mask (univ.map .inl) (ghostCoupling J h))
      (pair (some x) (some y)) = corr G J (pair x y) := by
  have hmask : mask univ J = J := by funext e; simp [mask]
  rw [mask_ghostCoupling, hmask, corr_ghost_pair_eq_spin, corr_pair_eq_spin G J]
  simp [fieldWeight]

end StatMech.RandomCurrent
