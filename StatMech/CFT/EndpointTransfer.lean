module

public import StatMech.CFT.SpinGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One signed Ward commutator for both endpoint tests

Work on invariant algebraic domains. The first argument of the pairing is in the
contragredient module at infinity (the conjugate bra space in a unitary realization).
Equation (7.5) at one fixes the derivative by its zero mode. Its negative and positive
indices give the two endpoint recursions of §8.1 for the very same matrix coefficient.

Contour deformation, passage to the invariant domains and identification of the
physical insertion with these coefficients are external inputs.
-/
@[expose] public section
noncomputable section

namespace StatMech.Virasoro

/-- Translation raises the energy by one, also when a descendant vanishes. -/
theorem translation_energy {H : Type*} [AddCommGroup H] [Module ℂ H] {c a : ℂ}
    {R : Virasoro H c} {v : H} (hv : R.mode 0 v = a • v) (ℓ : ℕ) :
    R.mode 0 ((R.mode (-1) ^ ℓ) v) = (a + ℓ) • ((R.mode (-1) ^ ℓ) v) := by
  induction ℓ with
  | zero => simpa using hv
  | succ ℓ ih =>
    rw [pow_succ', mul_apply_eq_comp, energy_shift ih]
    simp [add_assoc]

end StatMech.Virasoro

namespace StatMech.ThreeState.Kac

variable {K B : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Signed Ward commutator at one for an insertion of weight `h`. The derivative
coefficient `D` is common to all indices, including zero. -/
def SignedWard {c : ℂ} (A : Virasoro K c) (C : Virasoro B c) (h : ℂ)
    (M : B →ₗ[ℂ] K →ₗ[ℂ] ℂ) (D : B → K → ℂ) : Prop :=
  ∀ (n : ℤ) u v, M (C.mode (-n) u) v - M u (A.mode n v) =
    D u v + ((n : ℂ) + 1) * h * M u v

namespace SignedWard

variable {c h a b : ℂ} {A : Virasoro K c} {C : Virasoro B c}
  {M : B →ₗ[ℂ] K →ₗ[ℂ] ℂ} {D : B → K → ℂ} {u : B} {v : K}

/-- The zero mode forces the derivative of the homogeneous power in (7.3). -/
theorem derivative (hw : SignedWard A C h M D) (hv : A.mode 0 v = a • v)
    (hu : C.mode 0 u = b • u) : D u v = (b - a - h) * M u v := by
  have e := hw 0 u v
  rw [neg_zero, hu, hv, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    Int.cast_zero] at e
  linear_combination -e

/-- Eliminate the derivative before choosing the endpoint or the descendant level. -/
theorem transfer (hw : SignedWard A C h M D) (hv : A.mode 0 v = a • v)
    (hu : C.mode 0 u = b • u) (n : ℤ) :
    M (C.mode (-n) u) v - M u (A.mode n v) = (b - a + n * h) * M u v := by
  rw [hw n u v, hw.derivative hv hu]
  ring

variable {T : Virasoro K (4 / 5)} {U : Virasoro B (4 / 5)}

/-- The negative indices move a mode on the ket to a positive mode on the bra. -/
theorem atZero (hw : SignedWard T U (1 / 15) M D) (hv : T.HighestWeight a v)
    (hu : U.HighestWeight b u) : EndpointWard T v (M u) a b := by
  intro k ℓ hk _
  have e := hw.transfer (Virasoro.translation_energy hv.energy ℓ) hu.energy (-(k : ℤ))
  rw [neg_neg, hu.positive _ (Int.natCast_pos.mpr hk), map_zero, LinearMap.zero_apply,
    Int.cast_neg, Int.cast_natCast] at e
  linear_combination -e

/-- The positive indices move a mode on the bra to a positive mode on the ket. -/
theorem atInfinity (hw : SignedWard T U (1 / 15) M D) (hv : T.HighestWeight a v)
    (hu : U.HighestWeight b u) : EndpointWard U u (M.flip v) b a := by
  intro k ℓ hk _
  have e := hw.transfer hv.energy (Virasoro.translation_energy hu.energy ℓ) (k : ℤ)
  rw [hv.positive _ (Int.natCast_pos.mpr hk), map_zero, Int.cast_natCast] at e
  simp only [LinearMap.flip_apply]
  linear_combination e

/-- Both null tests use the same nonvanishing primary coefficient. -/
theorem endpoints (hw : SignedWard T U (1 / 15) M D) (ht : T.IsUnitary) (hu : U.IsUnitary)
    (hv : T.HighestWeight a v) (hb : U.HighestWeight b u) (hn : M u v ≠ 0) :
    EndpointCheck a b ∧ EndpointCheck b a :=
  ⟨⟨K, _, _, T, v, M u, ht, hv, hn, hw.atZero hv hb⟩,
   ⟨B, _, _, U, u, M.flip v, hu, hb, hn, hw.atInfinity hv hb⟩⟩

/-- Supply only the middle spin test in addition to the signed endpoint identity. -/
theorem tests {i j : Fin 10} (hw : SignedWard T U (1 / 15) M D)
    (ht : T.IsUnitary) (hu : U.IsUnitary)
    (hv : T.HighestWeight (weight i) v) (hb : U.HighestWeight (weight j) u)
    (hn : M u v ≠ 0) (hs : SpinCheck i j) : Tests i j := by
  obtain ⟨hl, hr⟩ := hw.endpoints ht hu hv hb hn
  exact ⟨hs, hl, hr⟩

end SignedWard

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Three-point Ward inputs at zero, one and infinity for a common trilinear coefficient
`F` (spin, bra, ket). The derivative of the primary insertion is its translation descendant.
At the middle insertion the last two terms of `contour` are the action at zero of the field
`(w - 1)^(1-n)` and its derivative. The primary at infinity contributes nothing there. -/
structure ThreePointWard (T : Virasoro K (4 / 5)) (U : Virasoro B (4 / 5))
    (R : Virasoro S (4 / 5)) (v : K) (u : B) (s : S)
    (F : S →ₗ[ℂ] B →ₗ[ℂ] K →ₗ[ℂ] ℂ) : Prop where
  signed : SignedWard T U (1 / 15) (F s) (fun y x ↦ F (R.mode (-1) s) y x)
  dilation : ∀ w, F w (U.mode 0 u) v - F w u (T.mode 0 v) =
    F (R.mode (-1) w) u v + F (R.mode 0 w) u v
  contour : ∀ n : ℕ, 0 < n → n ≤ 6 → ∀ w, F (R.mode (-(n : ℤ)) w) u v +
    (-1 : ℂ) ^ n * (-F w u (T.mode (-1) v) + (1 - (n : ℂ)) * F w u (T.mode 0 v)) = 0

namespace ThreePointWard

variable {T : Virasoro K (4 / 5)} {U : Virasoro B (4 / 5)} {R : Virasoro S (4 / 5)}
  {v : K} {u : B} {s : S} {F : S →ₗ[ℂ] B →ₗ[ℂ] K →ₗ[ℂ] ℂ} {a b : ℂ}

/-- The constant vector field is exactly simultaneous translation. -/
theorem translation (hw : ThreePointWard T U R v u s F) (w : S) :
    F (R.mode (-1) w) u v + F w u (T.mode (-1) v) = 0 := by
  simpa using hw.contour 1 (by decide) (by decide) w

/-- Dilation on the three slots gives the precise exponent for each spin descendant. -/
theorem exponent (hw : ThreePointWard T U R v u s F) (hv : T.HighestWeight a v)
    (hu : U.HighestWeight b u) (hs : R.HighestWeight (1 / 15) s) (l : List ℕ) :
    F (R.mode (-1) (R.word l s)) u v =
      (b - a - 1 / 15 - l.sum) * F (R.word l s) u v := by
  have e := hw.dilation (R.word l s)
  rw [hu.energy, hv.energy, Virasoro.word_energy hs.energy, map_smul, LinearMap.smul_apply,
    map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at e
  simp only [smul_eq_mul] at e
  linear_combination -e

/-- The spin recursion of §7.2 follows by eliminating the two translations. -/
theorem reduced (hw : ThreePointWard T U R v u s F) (hv : T.HighestWeight a v)
    (hu : U.HighestWeight b u) (hs : R.HighestWeight (1 / 15) s) :
    ReducedWard a b (fun l ↦ F (R.word l s) u v) := by
  intro n l hn _ hl
  have e := hw.contour n hn (by omega) (R.word l s)
  rw [hv.energy, map_smul, smul_eq_mul] at e
  simp only [Virasoro.word_cons, wardFactor]
  linear_combination e + (-1 : ℂ) ^ n * (hw.translation (R.word l s) - hw.exponent hv hu hs l)

/-- The middle functional is a restriction of the original coefficient at both primaries. -/
theorem spinCheck {i j : Fin 10} (hw : ThreePointWard T U R v u s F)
    (hr : R.IsUnitary) (hv : T.HighestWeight (weight i) v) (hu : U.HighestWeight (weight j) u)
    (hs : R.HighestWeight (1 / 15) s) (hn : F s u v ≠ 0) : SpinCheck i j :=
  ⟨S, _, _, R, s, (F.flip u).flip v, hr, hs, hn, hw.reduced hv hu hs⟩

/-- Obtain all three selection tests without independent witnesses for the three slots. -/
theorem tests {i j : Fin 10} (hw : ThreePointWard T U R v u s F)
    (ht : T.IsUnitary) (hb : U.IsUnitary) (hr : R.IsUnitary)
    (hv : T.HighestWeight (weight i) v) (hu : U.HighestWeight (weight j) u)
    (hs : R.HighestWeight (1 / 15) s) (hn : F s u v ≠ 0) : Tests i j :=
  hw.signed.tests ht hb hv hu hn (hw.spinCheck hr hv hu hs hn)

end ThreePointWard

/-- A primary matrix element `m` realized by a single three-point coefficient in one
chirality. The three algebraic domains may depend on the physical pair of primaries. -/
def PrimaryCoefficient (i j : Fin 10) (m : ℂ) : Prop :=
  ∃ (K B S : Type)
    (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
    (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S)
    (T : Virasoro K (4 / 5)) (U : Virasoro B (4 / 5)) (R : Virasoro S (4 / 5))
    (v : K) (u : B) (s : S) (F : S →ₗ[ℂ] B →ₗ[ℂ] K →ₗ[ℂ] ℂ),
    T.IsUnitary ∧ U.IsUnitary ∧ R.IsUnitary ∧
    T.HighestWeight (weight i) v ∧ U.HighestWeight (weight j) u ∧
    R.HighestWeight (1 / 15) s ∧ ThreePointWard T U R v u s F ∧ F s u v = m

/-- A detected nonzero primary matrix element passes all three chiral tests. -/
theorem PrimaryCoefficient.tests {i j : Fin 10} {m : ℂ} (h : PrimaryCoefficient i j m)
    (hn : m ≠ 0) : Tests i j := by
  obtain ⟨K, B, S, _, _, _, _, _, _, T, U, R, v, u, s, F, ht, hb, hr, hv, hu, hs, hw, rfl⟩ := h
  exact hw.tests ht hb hr hv hu hs hn

end StatMech.ThreeState.Kac
