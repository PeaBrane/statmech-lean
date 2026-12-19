module

public import StatMech.RandomCurrent.Correlation

/-! A high-temperature bound from parity currents. Whenever a cut separates an odd
number of sources, some crossing edge has odd parity. Removing its parity bit costs
exactly the hyperbolic tangent of that edge coupling. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype E] [DecidableEq E] {J : E → ℝ}

/-- The ratio of odd to even edge weights, with the remaining factors left intact. -/
theorem mass_eq_tanh_mul_flip (J : E → ℝ) {p : E → Bit} {e : E} (hp : p e = 1) :
    mass J p = Real.tanh (J e) * mass J (p + Pi.single e 1) := by
  have factor (q : E → Bit) : mass J q = single (J e) (q e) *
      ∏ f ∈ univ.erase e, single (J f) (q f) :=
    (mul_prod_erase univ _ (mem_univ e)).symm
  rw [factor p, factor, ← mul_assoc]
  congr 1
  · simp [single, hp, bit_add_self, Real.tanh_eq_sinh_div_cosh, (Real.cosh_pos _).ne']
  · refine prod_congr rfl fun f hf ↦ ?_
    simp [(mem_erase.mp hf).1]

variable (G : Network V E)

private theorem Z_cut_le (hJ : ∀ e, 0 ≤ J e) (a : (V → Bit) → Bit)
    (σ : V → Bit) (hσ : a σ ≠ 0) (B : Finset E)
    (hB : ∀ e, σ (G.src e) ≠ σ (G.dst e) → e ∈ B) :
    Z G J a ≤ ∑ e ∈ B, Real.tanh (J e) * Z G J (a + pair (G.src e) (G.dst e)) := by
  have shift (e : E) :
      Real.tanh (J e) * Z G J (a + pair (G.src e) (G.dst e)) =
        ∑ p : E → Bit, if flux G p = a then Real.tanh (J e) * mass J (p + Pi.single e 1)
          else 0 := by
    rw [Z, mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single e 1)) _ _ fun p ↦ ?_
    simp only [Equiv.coe_addRight, flux_add, flux_single, add_left_inj, mul_ite, mul_zero]
  simp_rw [shift]
  rw [Z, sum_comm (s := B)]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hp : flux G p = a
  · simp only [hp, ite_true]
    have hne : ∑ e, p e * (σ (G.src e) + σ (G.dst e)) ≠ 0 :=
      show flux G p σ ≠ 0 by rw [hp]; exact hσ
    obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero hne
    have heB : e ∈ B := hB e fun h ↦ he (by rw [h, bit_add_self, mul_zero])
    have he1 : p e = 1 := by
      have bits : ∀ r : Bit, r = 0 ∨ r = 1 := by decide
      exact (bits (p e)).resolve_left fun h ↦ he (by rw [h, zero_mul])
    rw [mass_eq_tanh_mul_flip J he1]
    refine single_le_sum (f := fun f ↦ Real.tanh (J f) * mass J (p + Pi.single f 1))
      (fun f _ ↦ mul_nonneg ?_ (mass_nonneg hJ _)) heB
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ f)) (Real.cosh_pos _).le
  · simp [hp]

/-- A cut bound for a source character. The edge set may be any superset of the cut. -/
theorem corr_cut_le (hJ : ∀ e, 0 ≤ J e) (a : (V → Bit) → Bit)
    (σ : V → Bit) (hσ : a σ ≠ 0) (B : Finset E)
    (hB : ∀ e, σ (G.src e) ≠ σ (G.dst e) → e ∈ B) :
    corr G J a ≤ ∑ e ∈ B, Real.tanh (J e) * corr G J (a + pair (G.src e) (G.dst e)) := by
  simpa only [corr, div_eq_mul_inv, sum_mul, mul_assoc] using
    div_le_div_of_nonneg_right (Z_cut_le G hJ a σ hσ B hB) (Z_zero_pos G hJ).le

variable [DecidableEq V]

def incident (x : V) : Finset E := univ.filter fun e ↦ G.src e = x ∨ G.dst e = x

def other (x : V) (e : E) : V := if G.src e = x then G.dst e else G.src e

omit [DecidableEq E] in
@[simp] theorem mem_incident {x : V} {e : E} :
    e ∈ incident G x ↔ G.src e = x ∨ G.dst e = x := by simp [incident]

/-- Simon's first-step estimate, valid for arbitrary boundary fields encoded by a ghost
vertex. Parallel edges contribute separately. -/
theorem corr_first_step_le (hJ : ∀ e, 0 ≤ J e) {x δ : V} (hx : x ≠ δ) :
    corr G J (pair x δ) ≤
      ∑ e ∈ incident G x, Real.tanh (J e) * corr G J (pair (other G x e) δ) := by
  let σ : V → Bit := fun y ↦ if y = x then 1 else 0
  have hσ : pair x δ σ ≠ 0 := by simp [pair, σ, hx.symm]
  have hB : ∀ e, σ (G.src e) ≠ σ (G.dst e) → e ∈ incident G x := by
    intro e he
    rw [mem_incident]
    by_contra! h
    exact he (by simp [σ, h.1, h.2])
  refine (corr_cut_le G hJ _ σ hσ _ hB).trans_eq (sum_congr rfl fun e he ↦ ?_)
  have hp : pair (G.src e) (G.dst e) = pair (other G x e) x := by
    by_cases hs : G.src e = x
    · simp only [other, hs, ite_true]
      exact pair_comm x _
    · simp only [other, ite_eq_right hs, ((mem_incident G).mp he).resolve_left hs]
  rw [hp, add_comm, pair_add_pair]

end StatMech.RandomCurrent
