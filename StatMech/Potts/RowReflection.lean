module

public import StatMech.Potts.SquareBox
public import StatMech.Potts.ReflectionSum

/-!
# Reflection positivity across a row of a free Potts square

Reflection reverses the orientation of vertical bonds. Giving each half the square root
of the weight of every bond along the middle row makes the two half weights identical
after reflection. The remaining unweighted sum is a sum of squares over row colours.
-/
@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexOrder ComplexConjugate
namespace StatMech.ThreeState.SquareBox

/-- Reflection in the horizontal row through the origin. -/
def flip (r : ℕ) (x : Vertex r) : Vertex r :=
  ⟨(x.val.1, -x.val.2), by
    have hx := x.property
    simp only [box, mem_product, mem_Icc] at hx ⊢
    omega⟩

@[simp] theorem flip_val (r : ℕ) (x : Vertex r) :
    (flip r x).val = (x.val.1, -x.val.2) := rfl

theorem flip_involutive (r : ℕ) : Function.Involutive (flip r) := by
  intro x
  exact Subtype.ext (by simp)

@[simp] theorem flip_flip (r : ℕ) (x : Vertex r) : flip r (flip r x) = x :=
  flip_involutive r x

variable {r : ℕ}

private def mirror (e : Edge r) : Edge r :=
  ⟨if e.val.1.val.2 = e.val.2.val.2 then (flip r e.val.1, flip r e.val.2)
    else (flip r e.val.2, flip r e.val.1), by
    have he := e.property
    split <;> simp only [flip_val, Forward] at he ⊢ <;> omega⟩

private theorem mirror_involutive : Function.Involutive (mirror (r := r)) := by
  intro e
  apply Subtype.ext
  by_cases h : e.val.1.val.2 = e.val.2.val.2
  · simp [mirror, h]
  · simp [mirror, h, Ne.symm h]

private def level (e : Edge r) : ℤ := e.val.1.val.2 + e.val.2.val.2

private theorem level_mirror (e : Edge r) : level (mirror e) = -level e := by
  unfold level mirror
  split <;> simp only [flip_val] <;> omega

variable {C : Type*}

private def factor (v : ℝ) (σ : Vertex r → C) (e : Edge r) : ℝ :=
  (if σ e.val.1 = σ e.val.2 then v else 0) + 1

private theorem factor_mirror (v : ℝ) (σ : Vertex r → C) (e : Edge r) :
    factor v (σ ∘ flip r) (mirror e) = factor v σ e := by
  unfold factor mirror
  split <;> simp [eq_comm]

private def half (v : ℝ) (σ : Vertex r → C) (e : Edge r) : ℝ :=
  if level e < 0 then 1 else if level e = 0 then √(factor v σ e) else factor v σ e

private theorem half_congr (v : ℝ) (σ τ : Vertex r → C)
    (h : ∀ x : Vertex r, 0 ≤ x.val.2 → σ x = τ x) (e : Edge r) : half v σ e = half v τ e := by
  by_cases he : level e < 0
  · simp [half, he]
  have h' := e.property
  simp only [level, Forward] at he h'
  simp only [half, factor, h e.val.1 (by omega), h e.val.2 (by omega)]

private theorem half_mul (v : ℝ) (hv : 0 ≤ v) (σ : Vertex r → C) (e : Edge r) :
    half v (σ ∘ flip r) (mirror e) * half v σ e = factor v σ e := by
  have h : 0 ≤ factor v σ e := by unfold factor; split <;> positivity
  simp only [half, level_mirror, factor_mirror]
  rcases lt_trichotomy (level e) 0 with hl | hl | hl
  · simp [hl, hl.ne, not_lt.mpr hl.le]
  · simp [hl, Real.mul_self_sqrt h]
  · simp [hl.ne', not_lt.mpr hl.le, hl]

private theorem mass_split (v : ℝ) (hv : 0 ≤ v) (σ : Vertex r → C) :
    (net r).spinMass (fun _ ↦ v) σ = (∏ e, half v (σ ∘ flip r) e) * (∏ e, half v σ e) := by
  rw [← Equiv.prod_comp mirror_involutive.toPerm (half v (σ ∘ flip r)), ← prod_mul_distrib]
  exact prod_congr rfl fun e _ ↦ (half_mul v hv σ e).symm

-- Network.potts indexes its spin sum using classical decidable equality on the vertices.
local instance : DecidableEq (Vertex r) := fun _ _ ↦ Classical.propDecidable _

/-- Row reflection positivity for any finite colour set and constant nonnegative activity. -/
theorem row_positive_of_nonneg [Fintype C] [Nonempty C] (r : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (f : (Vertex r → C) → ℂ)
    (hf : ∀ σ τ, (∀ x : Vertex r, 0 ≤ x.val.2 → σ x = τ x) → f σ = f τ) :
    0 ≤ ((net r).potts (fun _ ↦ v) (fun _ ↦ hv) C).expect
      (fun σ ↦ conj (f (σ ∘ flip r)) * f σ) := by
  let g (σ : Vertex r → C) : ℂ := (↑(∏ e, half v σ e) : ℂ) * f σ
  have hg (σ τ : Vertex r → C) (h : ∀ x : Vertex r, 0 ≤ x.val.2 → σ x = τ x) :
      g σ = g τ := by
    simp only [g, half_congr v σ τ h, hf σ τ h]
  have hfix (x : Vertex r) (hx : x.val.2 = 0) : flip r x = x :=
    Subtype.ext (Prod.ext rfl (by simp [hx]))
  have hpos := reflection_sum_sq_nonneg (flip r) (fun x ↦ x.val.2) (flip_involutive r)
    (fun _ ↦ rfl) hfix g hg
  unfold Weight.expect
  apply smul_nonneg (inv_nonneg.mpr (Weight.total_pos _).le)
  refine hpos.trans_eq (sum_congr rfl fun σ _ ↦ ?_)
  change _ = (net r).spinMass (fun _ ↦ v) σ • (conj (f (σ ∘ flip r)) * f σ)
  rw [mass_split v hv, Complex.real_smul, Complex.ofReal_mul]
  simp only [g, map_mul, Complex.conj_ofReal]
  ring

/-- The critical three-state model with free boundary satisfies row reflection positivity. -/
theorem row_positive (r : ℕ) (f : (Vertex r → ZMod 3) → ℂ)
    (hf : ∀ σ τ, (∀ x : Vertex r, 0 ≤ x.val.2 → σ x = τ x) → f σ = f τ) :
    0 ≤ ((net r).potts (fun _ ↦ √3) (fun _ ↦ Real.sqrt_nonneg _) (ZMod 3)).expect
      (fun σ ↦ conj (f (σ ∘ flip r)) * f σ) :=
  row_positive_of_nonneg r _ (Real.sqrt_nonneg _) f hf

end StatMech.ThreeState.SquareBox
