module

public import StatMech.CFT.Reflection.CayleyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A contraction bound for radial words by half-plane factorization

Conjugating a disk dilation by the Cayley chart gives two inversions, two
vertical shifts and a positive rescaling. Multiplying their Jacobian factors
gives the bound for every individual word, including the vacuum.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.OS

variable {n : ℕ}

private def flipped (x : UpperSites n) : UpperSites n :=
  ⟨flipUp ∘ x.val, fun _ _ h ↦ x.property.1 (inv_injective (neg_injective h)), fun i ↦ by
    have hn : x.val i ≠ 0 := fun h ↦ by simpa [h] using x.property.2 i
    simp only [Function.comp_apply, flipUp, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos (x.property.2 i) (Complex.normSq_pos.mpr hn)⟩

private def lifted (x : UpperSites n) {t : ℝ} (ht : 0 < t) : UpperSites n :=
  ⟨liftUp t ∘ x.val, fun _ _ h ↦ x.property.1 (add_right_cancel h), fun i ↦ by
    simpa [liftUp] using add_pos (x.property.2 i) ht⟩

private def rescaled (x : UpperSites n) {b : ℝ} (hb : 0 < b) : UpperSites n :=
  ⟨fun i ↦ b * x.val i, fun _ _ h ↦ x.property.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne') h), fun i ↦ by
      simpa [Complex.mul_im] using mul_pos hb (x.property.2 i)⟩

private def flipWeight (x : UpperSites n) : ℝ :=
  ∏ i, (1 / ‖x.val i‖ ^ 2) ^ ((2 : ℝ) / 15)

private theorem flipWeight_nonneg (x : UpperSites n) : 0 ≤ flipWeight x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

variable (A : SquareBox.ArmInput) (G : GramSpace (gram A.F))
  (hl : ∀ t : ℝ, 0 < t → WordBound A G (liftUp t) (fun _ ↦ 1))
  (hi : WordBound A G flipUp (fun z ↦ 1 / ‖z‖ ^ 2))
  (hs : ∀ b : ℝ, 0 < b → WordBound A G (fun z ↦ b * z) (fun _ ↦ b))

include hl hi hs

private theorem upper_chain (s : Fin n → Bool) (x y : UpperSites n) {t b : ℝ}
    (ht : 0 < t) (hb : 0 < b)
    (hy : ∀ i, y.val i = liftUp t (b * flipUp (liftUp t (flipUp (x.val i))))) :
    flipWeight x * flipWeight (lifted (flipped x) ht) * (b ^ ((2 : ℝ) / 15)) ^ n *
      ‖G.vec (upperWord s y)‖ ≤ ‖G.vec (upperWord s x)‖ := by
  let u := lifted (flipped x) ht
  let v := rescaled (flipped u) hb
  have h₁ : ‖G.vec (upperWord s u)‖ ≤ ‖G.vec (upperWord s (flipped x))‖ := by
    simpa using hl t ht s (flipped x) u (fun _ ↦ rfl)
  have h₂ : ‖G.vec (upperWord s y)‖ ≤ ‖G.vec (upperWord s v)‖ := by
    simpa using hl t ht s v y hy
  have h₃ := hs b hb s (flipped u) v (fun _ ↦ rfl)
  rw [Fin.prod_const] at h₃
  rw [mul_assoc, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (flipWeight_nonneg x)) (hi s x (flipped x)
    (fun _ ↦ rfl))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (flipWeight_nonneg u))
    ((hi s u (flipped u) (fun _ ↦ rfl)).trans h₁)
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃

/-- A disk dilation contracts each spin word by the half-plane bounds alone. -/
theorem word_factor {n : ℕ} (s : Fin n → Bool) (x : DiskSites n) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1) :
    ‖radVec A G s x r‖ ≤ ‖diskVec A G s x‖ := by
  let t := (1 - r) / (1 + r)
  have ht : 0 < t := div_pos (sub_pos.mpr hr') (by positivity)
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < 1 + r)).mpr (by linarith)
  let b := 1 - t ^ 2
  have hb : 0 < b := sub_pos.mpr (pow_lt_one₀ ht.le ht' (by decide))
  let y := dilSites x r hr hr'
  let u := lifted (flipped (chart x)) ht
  have hchain := upper_chain A G hl hi hs s (chart x) (chart y) ht hb
    (fun i ↦ (cayley_scaled (x.val i) (x.property.2 i) r hr hr').1)
  have hweight : (r ^ ((2 : ℝ) / 15)) ^ n * multiplier y =
      multiplier x * (flipWeight (chart x) * flipWeight u * (b ^ ((2 : ℝ) / 15)) ^ n) := by
    rw [← Fin.prod_const n (r ^ ((2 : ℝ) / 15)), ← Fin.prod_const n (b ^ ((2 : ℝ) / 15))]
    simp only [multiplier, flipWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hj := cayley.jac_pos (cayley_denom (x.property.2 i))
    have hj' := cayley.jac_pos (cayley_denom (y.property.2 i))
    rw [← Real.mul_rpow hr.le hj'.le, ← mul_assoc, ← mul_assoc,
      ← Real.mul_rpow hj.le (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) hb.le]
    exact congrArg (fun d : ℝ ↦ d ^ ((2 : ℝ) / 15))
      (cayley_scaled (x.val i) (x.property.2 i) r hr hr').2
  rw [radVec_eq A G s x hr hr', diskVec, diskVec, norm_smul, norm_smul, norm_smul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ (r ^ ((2 : ℝ) / 15)) ^ n),
    Complex.norm_of_nonneg (multiplier_pos y).le, Complex.norm_of_nonneg (multiplier_pos x).le,
    ← mul_assoc, hweight, mul_assoc]
  exact mul_le_mul_of_nonneg_left hchain (multiplier_pos x).le

end StatMech.ThreeState.OS
