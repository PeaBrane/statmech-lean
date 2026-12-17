module

public import StatMech.CFT.Orbit
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A unitary model of the six-channel orbit

A Fibonacci doublet is carried by each of the three charge pairings.
The change of basis exchanges two pairings and acts by a real reflection
on each doublet. This constructs a representation with the stated algebraic
data. Identification with analytic continuation of germs is separate.
-/
@[expose] public section
noncomputable section
open scoped Real Matrix ComplexConjugate

namespace StatMech.ThreeState.Concrete

abbrev Doublet := ℂ × ℂ
abbrev Triple := Doublet × Doublet × Doublet

/-- Inverse golden ratio. -/
def c : ℝ := 2 * Real.cos (π / 5) - 1

private theorem c_quad : c ^ 2 + c = 1 := by
  unfold c
  linear_combination Real.quadratic_root_cos_pi_div_five

private theorem c_nonneg : 0 ≤ c := by
  rw [c, Real.cos_pi_div_five]
  have h : 1 ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

private theorem reflection_coeff : (c : ℂ) ^ 2 + (Real.sqrt c : ℂ) ^ 2 = 1 := by
  exact_mod_cast show c ^ 2 + Real.sqrt c ^ 2 = 1 by rw [Real.sq_sqrt c_nonneg, c_quad]

/-- The Fibonacci change of basis. -/
def F : Doublet →ₗ[ℂ] Doublet where
  toFun x := (c * x.1 + Real.sqrt c * x.2, Real.sqrt c * x.1 - c * x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp <;> ring

theorem F_involutive (x : Doublet) : F (F x) = x := by
  apply Prod.ext <;> simp only [F, LinearMap.coe_mk, AddHom.coe_mk]
  · linear_combination x.1 * reflection_coeff
  · linear_combination x.2 * reflection_coeff

/-- The two exchange phases in the charged sector, parafermion first. -/
def R : Doublet →ₗ[ℂ] Doublet where
  toFun x := (spinRotation 8 * x.1, spinRotation (-1) * x.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' a x := by ext <;> simp [mul_left_comm]

private theorem trace_RF :
    (spinRotation 8 - spinRotation (-1)) * c = spinRotation 11 := by
  have hcos : spinRotation 3 + spinRotation (-3) = 2 * (Real.cos (π / 5) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, spinRotation, spinRotation]
    push_cast
    rw [show (3 : ℂ) * (π * Complex.I / 15) = π / 5 * Complex.I by ring,
      show (-3 : ℂ) * (π * Complex.I / 15) = -(π / 5) * Complex.I by ring]
    ring
  have he : spinRotation 8 - spinRotation (-1) =
      spinRotation 11 * (spinRotation 3 + spinRotation (-3)) := by
    rw [mul_add, ← spinRotation_add, ← spinRotation_add, show (11 + 3 : ℤ) = -1 + 15 by decide,
      spinRotation_add_fifteen, show (11 + -3 : ℤ) = 8 by decide]
    ring
  have hc : (2 * (Real.cos (π / 5) : ℂ)) * c = 1 := by
    exact_mod_cast show 2 * Real.cos (π / 5) * c = 1 by
      rw [show 2 * Real.cos (π / 5) = c + 1 by unfold c; ring]
      linear_combination c_quad
  rw [he, hcos, mul_assoc, hc, mul_one]

/-- Cayley-Hamilton on the doublet. The determinant equals the squared trace. -/
private theorem RF_sq (x : Doublet) :
    R (F (R (F x))) = spinRotation 11 • R (F x) +
      (spinRotation 8 * spinRotation (-1)) • x := by
  rw [← trace_RF]
  apply Prod.ext <;>
    simp only [F, R, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination spinRotation 8 * spinRotation (-1) * x.1 * reflection_coeff
  · linear_combination spinRotation 8 * spinRotation (-1) * x.2 * reflection_coeff

theorem RF_cube (x : Doublet) : R (F (R (F (R (F x))))) = spinRotation 18 • x := by
  have h : spinRotation 11 * spinRotation 11 = -(spinRotation 8 * spinRotation (-1)) := by
    rw [← spinRotation_add, ← spinRotation_add, ← spinRotation_add_fifteen]
    rfl
  rw [RF_sq, RF_sq, smul_add, smul_smul, h, smul_smul, add_right_comm, neg_smul,
    neg_add_cancel, zero_add, ← spinRotation_add, ← spinRotation_add]
  rfl

def h : ℝ := Real.sqrt 2 / 2

private theorem h_norm : 2 * (h : ℂ) ^ 2 = 1 := by
  exact_mod_cast show 2 * h ^ 2 = 1 by
    rw [h, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Coordinates in the three charge sectors. The second doublet uses the
opposite order of its antisymmetric component to absorb the phase sign. -/
def coords : Paths ≃ₗ[ℂ] Triple where
  toFun x := ((x 5, x 4), (h * (x 0 + x 1), h * (x 2 + x 3)),
    (h * (x 0 - x 1), h * (x 3 - x 2)))
  invFun y := ![h * (y.2.1.1 + y.2.2.1), h * (y.2.1.1 - y.2.2.1),
    h * (y.2.1.2 - y.2.2.2), h * (y.2.1.2 + y.2.2.2), y.1.2, y.1.1]
  left_inv x := by
    funext i
    fin_cases i <;> simp
    · linear_combination x 0 * h_norm
    · linear_combination x 1 * h_norm
    · linear_combination x 2 * h_norm
    · linear_combination x 3 * h_norm
  right_inv y := by
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;> simp
    · linear_combination y.2.1.1 * h_norm
    · linear_combination y.2.1.2 * h_norm
    · linear_combination y.2.2.1 * h_norm
    · linear_combination y.2.2.2 * h_norm
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp <;> ring

/-- The scalar for exchanging the two neutral sectors. -/
def p := spinRotation (-10)

private theorem phases :
    phase 0 = p * spinRotation 8 ∧ phase 1 = -(p * spinRotation 8) ∧
    phase 2 = -(p * spinRotation (-1)) ∧ phase 3 = p * spinRotation (-1) ∧
    phase 4 = spinRotation (-1) ∧ phase 5 = spinRotation 8 := by
  simp only [p, phase, ← spinRotation_add, ← spinRotation_add_fifteen, spinRotation_eq_iff]
  decide

theorem coords_first (x : Paths) :
    coords (first x) = (R (coords x).1, p • R (coords x).2.2, p • R (coords x).2.1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := phases
  simp [coords, R, first_apply, h0, h1, h2, h3, h4, h5]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- Crossing is a reflection on each doublet, swapping the outer sectors. -/
def cross : Triple →ₗ[ℂ] Triple where
  toFun y := (F y.2.2, F y.2.1, F y.1)
  map_add' x y := by simp
  map_smul' a x := by simp

def H : Paths →ₗ[ℂ] Paths := coords.symm.toLinearMap.comp (cross.comp coords.toLinearMap)

theorem coords_H (x : Paths) :
    coords (H x) = (F (coords x).2.2, F (coords x).2.1, F (coords x).1) := by
  simp [H, cross]

theorem H_involutive (x : Paths) : H (H x) = x := by
  apply coords.injective
  simp only [coords_H, F_involutive]

theorem half_twist (x : Paths) :
    first (H (first (H (first (H x))))) = spinRotation (-2) • x := by
  have h₁ : p * (p * spinRotation 18) = spinRotation (-2) := by
    rw [p, ← spinRotation_add, ← spinRotation_add]
    rfl
  apply coords.injective
  simp only [coords_first, coords_H, map_smul, RF_cube, smul_smul, mul_assoc, h₁]
  rfl

/-- Second exchange, conjugate to the first by crossing. -/
def T : Paths ≃ₗ[ℂ] Paths :=
  LinearEquiv.ofInjectiveEndo (H.comp ((Matrix.toLin' exchange).comp H)) (by
    have h₀ : Function.Injective first := by
      intro x y hxy
      funext i
      apply mul_left_cancel₀ (phase_ne_zero i)
      simpa only [first_apply] using congrFun hxy i
    have hH : Function.Injective H := Function.Involutive.injective H_involutive
    exact hH.comp (h₀.comp hH))

theorem T_apply (x : Paths) : T x = H (first (H x)) := rfl

theorem rtr (x : Paths) : first (T (first x)) = spinRotation (-2) • H x := by
  simpa only [T_apply, H_involutive] using half_twist (H x)

theorem trt (x : Paths) : T (first (T x)) = spinRotation (-2) • H x := by
  rw [T_apply, T_apply, half_twist, map_smul]

theorem central (x : Paths) : first (T (first (T (first (T x))))) = twist • x := by
  rw [rtr, trt, map_smul, H_involutive, smul_smul, ← spinRotation_add, twist_eq_spinRotation]
  rfl

/-- Transport a linear map on charge sectors to a matrix in the exchange eigenbasis. -/
def transport (L : Triple →ₗ[ℂ] Triple) : Pairing :=
  LinearMap.toMatrix' (coords.symm.toLinearMap.comp (L.comp coords.toLinearMap))

theorem coords_transport (L : Triple →ₗ[ℂ] Triple) (x : Paths) :
    coords (transport L *ᵥ x) = L (coords x) := by
  simp [transport, LinearMap.toMatrix'_mulVec]

def S := transport {
  toFun y := (y.1, 0, 0)
  map_add' := by intros; simp
  map_smul' := by intros; simp }

def U := transport {
  toFun y := (0, y.2.1, 0)
  map_add' := by intros; simp
  map_smul' := by intros; simp }

def V := transport {
  toFun y := (0, 0, y.2.2)
  map_add' := by intros; simp
  map_smul' := by intros; simp }

theorem coords_S (x : Paths) : coords (S *ᵥ x) = ((coords x).1, 0, 0) :=
  coords_transport _ _

theorem coords_U (x : Paths) : coords (U *ᵥ x) = (0, (coords x).2.1, 0) :=
  coords_transport _ _

theorem coords_V (x : Paths) : coords (V *ᵥ x) = (0, 0, (coords x).2.2) :=
  coords_transport _ _

theorem conjugate (L M : Pairing) (e : ∀ x, L *ᵥ first x = first (M *ᵥ x)) :
    star exchange * L * exchange = M := by
  have h : L * exchange = exchange * M := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact e x
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp exchange_unitary, Matrix.one_mul]

private theorem coords_seed : coords seed = ((0, 1), 0, 0) := by
  simp [coords, seed]

/-- A witness to all the algebraic conditions of the four-spin orbit. -/
def orbit : Orbit where
  T := T
  braid x := (rtr x).trans (trt x).symm
  central := central
  S := S
  U := U
  V := V
  fixed := conjugate S S fun x ↦ coords.injective (by simp [coords_S, coords_first])
  swap := conjugate U V fun x ↦ coords.injective (by simp [coords_U, coords_V, coords_first])
  back := conjugate V U fun x ↦ coords.injective (by simp [coords_U, coords_V, coords_first])
  ts x := coords.injective (by simp [T_apply, coords_H, coords_first, coords_S, coords_U])
  tu x := coords.injective (by simp [T_apply, coords_H, coords_first, coords_S, coords_U])
  tv x := coords.injective (by simp [T_apply, coords_H, coords_first, coords_V])
  charged := coords.injective (by simp [coords_S, coords_seed])
  neutral := coords.injective (by simp [coords_U, coords_seed])
  other := coords.injective (by simp [coords_V, coords_seed])

private def form (x y : Doublet) := star x.1 * y.1 + star x.2 * y.2

private theorem form_F (x y : Doublet) : form (F x) (F y) = form x y := by
  simp [form, F]
  linear_combination (conj x.1 * y.1 + conj x.2 * y.2) * reflection_coeff

private theorem coords_form (x y : Paths) :
    form (coords x).1 (coords y).1 + form (coords x).2.1 (coords y).2.1 +
      form (coords x).2.2 (coords y).2.2 = star x ⬝ᵥ y := by
  simp [coords, form, dotProduct, Fin.sum_univ_succ]
  linear_combination (conj (x 0) * y 0 + conj (x 1) * y 1 + conj (x 2) * y 2 +
    conj (x 3) * y 3) * h_norm

theorem H_isometry (x y : Paths) : star (H x) ⬝ᵥ H y = star x ⬝ᵥ y := by
  rw [← coords_form, ← coords_form x, coords_H, coords_H, form_F, form_F, form_F]
  ring

private theorem adjoint (M : Pairing) (x y : Paths) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (star M *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose]

private theorem pairing_ext {M N : Pairing}
    (h : ∀ x y : Paths, star x ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ (N *ᵥ y)) : M = N := by
  rw [Matrix.ext_iff_mulVec]
  intro y
  funext i
  simpa only [star_star, single_dotProduct, one_mul] using h (star (Pi.single i 1)) y

theorem T_isometry (x y : Paths) : star (T x) ⬝ᵥ T y = star x ⬝ᵥ y := by
  rw [T_apply, T_apply, H_isometry, first, first, adjoint, Matrix.mulVec_mulVec,
    Matrix.mem_unitaryGroup_iff'.mp exchange_unitary, Matrix.one_mulVec, H_isometry]

/-- Unitarity in the original six-channel basis. -/
theorem orbit_unitary :
    LinearMap.toMatrix' orbit.T.toLinearMap ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  apply pairing_ext
  intro x y
  rw [← Matrix.mulVec_mulVec, ← adjoint, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
  exact T_isometry x y

/-- Each pairing is self-adjoint in these coordinates. -/
theorem self_adjoint : star S = S ∧ star U = U ∧ star V = V := by
  refine ⟨pairing_ext ?_, pairing_ext ?_, pairing_ext ?_⟩ <;>
    intro x y <;> rw [← adjoint, ← coords_form, ← coords_form x] <;>
    simp [coords_S, coords_U, coords_V, form]

end StatMech.ThreeState.Concrete
