module

public import StatMech.CFT.ConcreteBraid

/-!
# Rigidity of the three charge pairings

Two spin-channel coefficients determine the full triple of equivariant
pairings. Neither Hermitian symmetry nor positivity is assumed. In particular
the joint commutant of exchange and crossing consists of scalars.
-/
@[expose] public section
noncomputable section
open scoped Matrix

namespace StatMech.ThreeState.Concrete

/-- Crossing in the exchange eigenbasis. -/
def crossing : Pairing := LinearMap.toMatrix' H

theorem crossing_apply (x : Paths) : crossing *ᵥ x = H x := LinearMap.toMatrix'_mulVec _ _

theorem crossing_unitary : crossing ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.ext_iff_mulVec]
  intro y
  funext i
  have he := H_isometry (star (Pi.single i 1)) y
  rw [← crossing_apply, ← crossing_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mulVec_mulVec] at he
  simpa only [star_star, single_dotProduct, one_mul, Matrix.one_mulVec] using he

theorem conjugation_iff {P A B : Pairing} (hp : P ∈ Matrix.unitaryGroup (Fin 6) ℂ) :
    star P * A * P = B ↔ ∀ x, A *ᵥ (P *ᵥ x) = P *ᵥ (B *ᵥ x) := by
  simp only [Matrix.mulVec_mulVec, ← Matrix.ext_iff_mulVec]
  constructor
  · intro h
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hp,
      Matrix.one_mul]
  · intro h
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hp,
      Matrix.one_mul]

theorem crossing_iff {A B : Pairing} :
    star crossing * A * crossing = B ↔ ∀ x, A *ᵥ H x = H (B *ᵥ x) := by
  simp only [conjugation_iff crossing_unitary, crossing_apply]

/-- First exchange interchanges the two neutral pairings, and crossing
exchanges the charged pairing with the last neutral one. -/
structure Covariant (A B C : Pairing) : Prop where
  fixed : star exchange * A * exchange = A
  swap : star exchange * B * exchange = C
  back : star exchange * C * exchange = B
  flip : star crossing * A * crossing = C
  keep : star crossing * B * crossing = B

theorem standard : Covariant S U V where
  fixed := orbit.fixed
  swap := orbit.swap
  back := orbit.back
  flip := crossing_iff.mpr fun x ↦ coords.injective (by simp [coords_S, coords_V, coords_H])
  keep := crossing_iff.mpr fun x ↦ coords.injective (by simp [coords_U, coords_H])

namespace Covariant
variable {A B C : Pairing}

private theorem twice {M N : Pairing}
    (hm : star exchange * M * exchange = N) (hn : star exchange * N * exchange = M) :
    star (exchange ^ 2) * M * exchange ^ 2 = M := by
  rw [sq, star_mul, Matrix.mul_assoc (star exchange) (star exchange) M, ← Matrix.mul_assoc,
    Matrix.mul_assoc (star exchange) (star exchange * M), hm, hn]

private theorem at_seed {M : Pairing}
    (hm : star (exchange ^ 2) * M * exchange ^ 2 = M) : M *ᵥ seed = M 4 4 • seed := by
  funext i
  by_cases hi : i = 4
  · subst i
    simp [seed]
  · have hz : M i 4 = 0 := by
      by_contra hn
      rcases (exchange_sq_conj_iff M).mp hm i 4 hn with h | h
      · exact hi h
      · simp [Opposite] at h
    simp [seed, hi, hz]

/-- Normalizing just two spin entries recovers the three concrete projectors. -/
theorem normalized (p : Covariant A B C) (hA : A 4 4 = 1) (hB : B 4 4 = 0) :
    A = S ∧ B = U ∧ C = V := by
  have ra : ∀ x, A *ᵥ first x = first (A *ᵥ x) := (conjugation_iff exchange_unitary).mp p.fixed
  have rb : ∀ x, B *ᵥ first x = first (C *ᵥ x) := (conjugation_iff exchange_unitary).mp p.swap
  have rc : ∀ x, C *ᵥ first x = first (B *ᵥ x) := (conjugation_iff exchange_unitary).mp p.back
  have ha := crossing_iff.mp p.flip
  have hb := crossing_iff.mp p.keep
  have hc (x : Paths) : C *ᵥ H x = H (A *ᵥ x) := by
    simpa only [H_involutive] using (congrArg H (ha (H x))).symm
  have va : A *ᵥ seed = seed := by rw [at_seed (twice p.fixed p.fixed), hA, one_smul]
  have vb : B *ᵥ seed = 0 := by rw [at_seed (twice p.swap p.back), hB, zero_smul]
  have vc : C *ᵥ seed = 0 := by
    have h := rc seed
    rw [first_seed, Matrix.mulVec_smul, vb, first, Matrix.mulVec_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (phase_ne_zero _)
  let O : Orbit := {
    toBraid := orbit.toBraid
    S := A
    U := B
    V := C
    fixed := p.fixed
    swap := p.swap
    back := p.back
    ts x := by change A *ᵥ T x = T (B *ᵥ x); rw [T_apply, ha, rc, hb, T_apply]
    tu x := by change B *ᵥ T x = T (A *ᵥ x); rw [T_apply, hb, rb, hc, T_apply]
    tv x := by change C *ᵥ T x = T (C *ᵥ x); rw [T_apply, hc, ra, ha, T_apply]
    charged := va
    neutral := vb
    other := vc }
  have ea : A = S := O.projectors.1.trans orbit.projectors.1.symm
  have ec : C = V := by rw [← p.flip, ea, standard.flip]
  exact ⟨ea, by rw [← p.back, ec, standard.back], ec⟩

theorem one : Covariant 1 1 1 := by
  constructor <;> rw [Matrix.mul_one] <;>
    first | exact Matrix.mem_unitaryGroup_iff'.mp exchange_unitary
          | exact Matrix.mem_unitaryGroup_iff'.mp crossing_unitary

theorem smul (p : Covariant A B C) (z : ℂ) : Covariant (z • A) (z • B) (z • C) := by
  constructor <;>
    simp only [Matrix.mul_smul, Matrix.smul_mul, p.fixed, p.swap, p.back, p.flip, p.keep]

variable {A' B' C' : Pairing}

theorem add (p : Covariant A B C) (q : Covariant A' B' C') :
    Covariant (A + A') (B + B') (C + C') := by
  constructor <;> simp only [Matrix.mul_add, Matrix.add_mul, p.fixed, p.swap, p.back, p.flip,
    p.keep, q.fixed, q.swap, q.back, q.flip, q.keep]

theorem sub (p : Covariant A B C) (q : Covariant A' B' C') :
    Covariant (A - A') (B - B') (C - C') := by
  simpa only [sub_eq_add_neg, neg_one_smul] using p.add (q.smul (-1))

private theorem standard_seed : S 4 4 = 1 ∧ U 4 4 = 0 := by
  have hs : S *ᵥ seed = seed := orbit.charged
  have hu : U *ᵥ seed = 0 := orbit.neutral
  constructor
  · simpa [seed] using congrFun hs 4
  · simpa [seed] using congrFun hu 4

/-- Two scalar entries suffice even with no normalization and no positivity. -/
theorem ext (p : Covariant A B C) (q : Covariant A' B' C')
    (hA : A 4 4 = A' 4 4) (hB : B 4 4 = B' 4 4) : A = A' ∧ B = B' ∧ C = C' := by
  have h := (standard.add (p.sub q)).normalized (by simp [hA, standard_seed.1])
    (by simp [hB, standard_seed.2])
  simpa only [add_eq_left, sub_eq_zero] using h

/-- The trivial triple and the three charge projectors span all solutions. -/
theorem classification (p : Covariant A B C) :
    A = B 4 4 • (1 : Pairing) + (A 4 4 - B 4 4) • S ∧
    B = B 4 4 • (1 : Pairing) + (A 4 4 - B 4 4) • U ∧
    C = B 4 4 • (1 : Pairing) + (A 4 4 - B 4 4) • V := by
  apply p.ext ((one.smul _).add (standard.smul _))
  · simp [standard_seed.1]
  · simp [standard_seed.2]

/-- Read the coefficients of the two independent triples from the vacuum. -/
theorem vacuum_coefficients (p : Covariant A B C) :
    B 4 4 = A 0 0 ∧ A 4 4 - B 4 4 = 2 * (B 0 0 - A 0 0) := by
  have hs : S 0 0 = 0 := (orbit.on_neutral 0 (by decide)).1
  have hu : U 0 0 = 1 / 2 := (orbit.doublet 0 (by decide)).1
  have ha := congrFun₂ p.classification.1 0 0
  have hb := congrFun₂ p.classification.2.1 0 0
  simp [hs, hu] at ha hb
  exact ⟨ha.symm, by linear_combination 2 * ha - 2 * hb⟩

/-- Equal leading vacuum coefficients force equality at every channel. -/
theorem vacuum_ext (p : Covariant A B C) (q : Covariant A' B' C')
    (hA : A 0 0 = A' 0 0) (hB : B 0 0 = B' 0 0) : A = A' ∧ B = B' ∧ C = C' := by
  obtain ⟨hp, hp'⟩ := p.vacuum_coefficients
  obtain ⟨hq, hq'⟩ := q.vacuum_coefficients
  rw [hA] at hp
  rw [hA, hB] at hp'
  exact p.ext q (by linear_combination hp' - hq' + hp - hq) (hp.trans hq.symm)

end Covariant

/-- A pairing invariant under exchange and crossing is scalar. -/
theorem invariant_scalar (M : Pairing) (hR : star exchange * M * exchange = M)
    (hH : star crossing * M * crossing = M) : M = M 4 4 • (1 : Pairing) := by
  have p : Covariant M M M := ⟨hR, hR, hR, hH, hH⟩
  simpa only [sub_self, zero_smul, add_zero] using p.classification.1

end StatMech.ThreeState.Concrete
