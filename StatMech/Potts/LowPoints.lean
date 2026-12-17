module

public import StatMech.Potts.Charges
public import Mathlib.Data.Fin.VecNotation

/-! Low-point connectivities for cyclic and Klein-four colors. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech

abbrev Klein := ZMod 2 × ZMod 2

/-- The additive character whose multiplicative shifts by (1,0), (0,1), (1,1) give X,Y,Z. -/
def kleinSign : AddChar Klein ℂ where
  toFun x := ZMod.stdAddChar x.1 * ZMod.stdAddChar x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

theorem kleinSign_primitive : kleinSign.IsPrimitive := by
  intro a ha he
  apply ha
  apply Prod.ext
  · by_contra hn
    apply ZMod.isPrimitive_stdAddChar 2 hn
    ext t
    have h := DFunLike.congr_fun he (t, 0)
    simpa [AddChar.mulShift_apply, kleinSign] using h
  · by_contra hn
    apply ZMod.isPrimitive_stdAddChar 2 hn
    ext t
    have h := DFunLike.congr_fun he (0, t)
    simpa [AddChar.mulShift_apply, kleinSign] using h

namespace Network
variable {V E C : Type*} (G : Network V E)

theorem neutral_three [CommRing C] (A : Finset E) (x y z : V) (a b c : C)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : a + b + c = 0) :
    G.Neutral A ![x,y,z] ![a,b,c] ↔ G.Linked A x y ∧ G.Linked A x z := by
  simp only [Neutral, fiberCharge, sum_filter, Fin.sum_univ_succ, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, sum_empty, add_zero,
    Linked]
  constructor
  · intro h
    have h₁ := h (G.block A x)
    have h₂ := h (G.block A y)
    have h₃ := h (G.block A z)
    by_cases hxy : G.block A x = G.block A y
    · refine ⟨hxy, ?_⟩
      by_contra hxz
      simp [← hxy, hxz, hc] at h₃
    by_cases hxz : G.block A x = G.block A z
    · simp [← hxz, hxy, hb] at h₂
    simp [Ne.symm hxy, Ne.symm hxz, ha] at h₁
  rintro ⟨hxy,hxz⟩ j
  by_cases h : G.block A x = j <;> simp [← hxy, ← hxz, h, ← add_assoc, hs]

theorem neutral_four_three_state (A : Finset E) (x y z w : V) :
    G.Neutral A ![x,y,z,w] ![(1 : ZMod 3),1,-1,-1] ↔
      (G.Linked A x z ∧ G.Linked A y w) ∨ (G.Linked A x w ∧ G.Linked A y z) := by
  simp only [Neutral, fiberCharge, sum_filter, Fin.sum_univ_succ, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, sum_empty, add_zero,
    Linked]
  constructor
  · intro h
    have h₁ := h (G.block A x)
    have h₂ := h (G.block A y)
    have h₃ := h (G.block A z)
    have h₄ := h (G.block A w)
    have hu : (1 : ZMod 3) + 1 ≠ 0 := by decide
    have hd : (-1 : ZMod 3) + -1 ≠ 0 := by decide
    grind
  rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) j <;>
    by_cases hu : G.block A x = j <;> by_cases hv : G.block A y = j <;>
      simp [← hx, ← hy, hu, hv]

variable [Fintype V] [Fintype E] (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)

theorem potts3_four (x y z w : V) :
    (G.potts v hv (ZMod 3)).expect
      (spinWord ZMod.stdAddChar ![x,y,z,w] ![1,1,-1,-1]) =
    (G.fk v hv 3 (by norm_num)).expect (fun A =>
      if (G.Linked A x z ∧ G.Linked A y w) ∨ (G.Linked A x w ∧ G.Linked A y z)
      then (1 : ℂ) else 0) := by
  rw [G.multipoint v hv (ZMod.isPrimitive_stdAddChar 3)]
  simp [ZMod.card, G.neutral_four_three_state]

theorem potts4_xyz (x y z : V) :
    (G.potts v hv Klein).expect
      (spinWord kleinSign ![x,y,z] ![(1,0),(0,1),(1,1)]) =
    (G.fk v hv 4 (by norm_num)).expect (fun A =>
      if G.Linked A x y ∧ G.Linked A x z then (1 : ℂ) else 0) := by
  have h (A : Finset E) := G.neutral_three A x y z ((1,0) : Klein) (0,1) (1,1)
    (by decide) (by decide) (by decide) (by decide)
  rw [G.multipoint v hv kleinSign_primitive]
  simp [Klein, Fintype.card_prod, ZMod.card, h]

end Network
end StatMech
