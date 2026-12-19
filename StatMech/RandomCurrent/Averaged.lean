module

public import StatMech.RandomCurrent.Center
public import StatMech.RandomCurrent.GoodBox
public import StatMech.RandomCurrent.LatticePlacement
public import StatMech.RandomCurrent.LatticeWalk
public import StatMech.RandomCurrent.Criterion

/-!
# The averaged free criterion in cubic boxes

The double-current two-arm estimate makes the probability of a split arbitrarily
small in some translate of any fixed finite window. A strict discrepancy at one
displacement, transported in a window of fixed size, would force a uniform positive
ghost probability in every such translate. The second moment then contradicts
vanishing averages. This argument uses no limiting law of the currents.
-/
@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.RandomCurrent.Box

abbrev Site := Fin 3 → ℤ

/-- All placements of a displacement in a finite cube. -/
structure Placement (x y : Site) where
  size : ℕ
  a : Vertex size
  b : Vertex size
  displacement : ∀ i, ((a i).val : ℤ) - ((b i).val : ℤ) = x i - y i

instance (x y : Site) : Nonempty (Placement x y) := by
  obtain ⟨n, a, b, h⟩ := exists_lattice_pair x y
  exact ⟨⟨n, a, b, h⟩⟩

/-- The free two-point envelope over all finite cubes and translates. -/
def envelope (β : ℝ) (x y : Site) : ℝ :=
  ⨆ p : Placement x y, free β p.a p.b

variable {β : ℝ}

theorem free_le_envelope {n : ℕ} (a b : Vertex n) {x y : Site}
    (h : ∀ i, ((a i).val : ℤ) - ((b i).val : ℤ) = x i - y i) :
    free β a b ≤ envelope β x y := by
  exact le_ciSup (f := fun p : Placement x y => free β p.a p.b)
    ⟨1, by
      rintro _ ⟨p, rfl⟩
      exact le_trans (le_abs_self _) (abs_corr_le_one _ _ _)⟩ ⟨n, a, b, h⟩

private theorem lower_ghost (hβ : 0 < β) {x y : Site}
    (p : Placement x y)
    {n : ℕ} (u : Vertex p.size → Vertex n) {v : Fin 3 → ℕ}
    (hu : ∀ z i, (u z i).val = v i + (z i).val) :
    Real.tanh β ^ (3 * p.size) * (spontaneous β ^ 2 - envelope β x y) ≤
      ghostProb (fullGraph n) (fullCoupling n β) (interior n) none (some (u p.a)) := by
  have hfree : free β (u p.a) (u p.b) ≤ envelope β x y := by
    apply free_le_envelope
    intro i
    rw [hu, hu, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
    exact p.displacement i
  have hplus : spontaneous β ^ 2 ≤ plus β (u p.a) (u p.b) := by
    rw [sq]
    exact (mul_le_mul (spontaneous_le hβ.le _) (spontaneous_le hβ.le _)
      (spontaneous_nonneg hβ.le) (magnetization_nonneg hβ.le _)).trans
        (magnetization_mul_le hβ.le _ _)
  have ht : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hplus hfree)
    (pow_nonneg ht.le _)).trans (gap_on_shift_le hβ hu p.a p.b)

/-- Arbitrarily small split terms can be achieved simultaneously at every pair of
sites of a translated copy of a fixed finite set. -/
private theorem small_splits (hβ : 0 < β) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (v : Fin 3 → ℕ) (hv : ∀ i, v i + k ≤ n), ∀ a b : Vertex k,
      splitProb (fullGraph n) (fullCoupling n β) (interior n) none
        (some (translate v hv a)) (some (translate v hv b)) ≤ ε := by
  let C := (1 + 1 / Real.tanh β ^ 2) ^ (3 * k + 1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨n, _, v, hv, W, _, hW, he⟩ :=
    (eventually_good_box hβ k (div_pos hε hC)).exists
  refine ⟨n, v, hv, fun a b => ?_⟩
  exact (split_on_shift_le hβ (translate_val v hv) (fun i x => he x i) a b).trans
    ((lt_div_iff₀' hC).mp hW).le

theorem spontaneous_eq_zero_of_vanishing (hβ : 0 < β) (hv : Vanishing (envelope β)) :
    spontaneous β = 0 := by
  apply hv.eq_zero_of_lower_bound
  intro x y
  by_contra! hxy
  let p := Classical.choice (inferInstance : Nonempty (Placement x y))
  let t := Real.tanh β ^ (3 * p.size) * (spontaneous β ^ 2 - envelope β x y)
  have ht : 0 < t := by
    apply mul_pos _ (sub_pos.mpr hxy)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact pow_pos (div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)) _
  have ht0 := hv.eq_zero (a := t) (by
    intro B
    obtain ⟨k, _, U, hU, hdist⟩ := exists_lattice_placement B p.a
    apply le_of_forall_pos_le_add
    intro ε hε
    let d := ε / ((B.card : ℝ) ^ 2 + 1)
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨n, v, hv, hs⟩ := small_splits hβ k hd
    let u (z : Site) := translate v hv (U z p.a)
    let γ (z : Site) :=
      ghostProb (fullGraph n) (fullCoupling n β) (interior n) none (some (u z))
    have hl : (B.card : ℝ) * t ≤ ∑ z ∈ B, γ z := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨w, hw⟩ := hU z hz
      refine lower_ghost hβ p (fun a => translate v hv (U z a)) (v := v + w) ?_
      intro a i
      rw [translate_val, hw, Pi.add_apply, add_assoc]
    have hcorr (z) (hz : z ∈ B) (w) (hw : w ∈ B) :
        corr (fullGraph n) (mask (interior n) (fullCoupling n β))
          (pair (some (u z)) (some (u w))) ≤ envelope β z w := by
      rw [corr_mask_eq_free]
      apply free_le_envelope
      intro i
      simp only [u, translate_val, Nat.cast_add, add_sub_add_left_eq_sub]
      exact hdist z hz w hw i
    refine (pow_le_pow_left₀ (by positivity) hl 2).trans ?_
    refine (sum_ghostProb_sq_le_map (fullGraph n) (fullCoupling_nonneg hβ.le)
      (interior n) none B (fun z => some (u z))).trans ?_
    refine le_trans (b := ∑ z ∈ B, ∑ w ∈ B, (envelope β z w + d)) ?_ ?_
    · exact sum_le_sum fun z hz => sum_le_sum fun w hw =>
        add_le_add (hcorr z hz w hw) (hs (U z p.a) (U w p.a))
    · simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      apply add_le_add_right
      rw [← mul_assoc, ← sq]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ ε (by positivity)))
  exact ht.ne' ht0

end StatMech.RandomCurrent.Box
