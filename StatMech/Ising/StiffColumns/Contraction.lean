module

public import StatMech.Ising.StiffColumns.Defs

/-! Flipping all columns to the right of a pair of neighboring columns. The correlation of two sites
is at most the Gibbs average of a product of factors `|tanh u|`, one for each selected pair of
neighboring columns between them. -/
@[expose] public section
noncomputable section
open Real Finset
namespace StatMech.StiffColumns

variable {N m : ℕ}

theorem sign_not (b : Bool) : Tilt.sign (!b) = -Tilt.sign b := by
  cases b <;> simp [Tilt.sign]

theorem sign_mul_self (b : Bool) : Tilt.sign b * Tilt.sign b = 1 := by
  cases b <;> simp [Tilt.sign]

theorem abs_sign (b : Bool) : |Tilt.sign b| = 1 := by
  cases b <;> simp [Tilt.sign]

/-- The energy `β ∑ J^h σ σ` of the horizontal bonds between the columns `x` and `x + 1`. -/
def link (β : ℝ) (H : Fin N → Fin m → ℝ) (x : Fin N) (σ : Site N m → Bool) : ℝ :=
  β * ∑ y, if h : (x : ℕ) + 1 < N then
    H x y * (Tilt.sign (σ (x, y)) * Tilt.sign (σ (⟨x + 1, h⟩, y))) else 0

/-- The score `∑ J^v φ φ` of the vertical bonds of a column. -/
def columnScore (closed : Bool) (v : Fin m → ℝ) (φ : Fin m → Bool) : ℝ :=
  ∑ y ∈ bonds closed m, v y * (Tilt.sign (φ y) * Tilt.sign (φ (next y)))

theorem mul_score (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (σ : Site N m → Bool) :
    β * score closed V H σ =
      β * ∑ x, columnScore closed (V x) (fun y ↦ σ (x, y)) + ∑ x, link β H x σ := by
  simp only [score, columnScore, link, mul_add, ← mul_sum]

/-- Flip all spins in the columns to the right of `x`. -/
def flipRight (x : Fin N) (σ : Site N m → Bool) : Site N m → Bool :=
  fun p ↦ if x < p.1 then !σ p else σ p

theorem flipRight_flipRight (x : Fin N) (σ : Site N m → Bool) :
    flipRight x (flipRight x σ) = σ := by
  funext p
  by_cases h : x < p.1 <;> simp [flipRight, h]

theorem columnScore_flipRight (closed : Bool) (v : Fin m → ℝ) (x x' : Fin N)
    (σ : Site N m → Bool) :
    columnScore closed v (fun y ↦ flipRight x σ (x', y)) =
      columnScore closed v (fun y ↦ σ (x', y)) := by
  by_cases h : x < x' <;> simp [columnScore, flipRight, h, sign_not]

theorem link_flipRight_self (β : ℝ) (H : Fin N → Fin m → ℝ) (x : Fin N) (σ : Site N m → Bool) :
    link β H x (flipRight x σ) = -link β H x σ := by
  unfold link
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs with h
  · have h' : x < (⟨x + 1, h⟩ : Fin N) := Fin.lt_def.2 (Nat.lt_succ_self _)
    simp [flipRight, h', sign_not]
  · simp

theorem link_flipRight_of_ne (β : ℝ) (H : Fin N → Fin m → ℝ) {x x' : Fin N} (hx : x' ≠ x)
    (σ : Site N m → Bool) : link β H x' (flipRight x σ) = link β H x' σ := by
  unfold link
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs with h
  · by_cases hlt : x < x'
    · have h' : x < (⟨x' + 1, h⟩ : Fin N) := Fin.lt_def.2 (by have := Fin.lt_def.1 hlt; simp; omega)
      simp [flipRight, h', hlt, sign_not]
    · have h' : ¬ x < (⟨x' + 1, h⟩ : Fin N) := by
        rw [Fin.lt_def] at hlt ⊢
        have := Fin.val_ne_of_ne hx
        simp only
        omega
      simp [flipRight, h', hlt]
  · rfl

/-- If a bijection `T` changes the sign of `f` and of `u`, and the weight changes by the factor
`exp (-2 u)`, then `f` may be multiplied by `tanh u` without changing its mean. -/
theorem sum_mul_tanh {S : Type*} [Fintype S] (T : S → S) (hT : Function.Involutive T)
    {w f u : S → ℝ} (hw : ∀ σ, w (T σ) = w σ * exp (-2 * u σ)) (hf : ∀ σ, f (T σ) = -f σ)
    (hu : ∀ σ, u (T σ) = -u σ) : ∑ σ, w σ * f σ * tanh (u σ) = ∑ σ, w σ * f σ := by
  have key (r : ℝ) : exp (-2 * r) * (1 + tanh r) = 1 - tanh r := by
    have hc : exp r + exp (-r) ≠ 0 := by positivity
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    have : exp (-2 * r) = exp (-r) * exp (-r) := by rw [← exp_add]; congr 1; ring
    have h1 : exp (-r) * exp r = 1 := by rw [← exp_add]; simp
    rw [this]
    field_simp
    linear_combination 2 * exp (-r) * h1
  have h : ∑ σ, w σ * f σ * (1 - tanh (u σ)) = -∑ σ, w σ * f σ * (1 - tanh (u σ)) := by
    rw [← sum_neg_distrib]
    refine (Equiv.sum_comp hT.toPerm _).symm.trans (sum_congr rfl fun σ _ ↦ ?_)
    change w (T σ) * f (T σ) * (1 - tanh (u (T σ))) = _
    rw [hw, hf, hu, tanh_neg, ← key]
    ring
  have h0 : ∑ σ, w σ * f σ * (1 - tanh (u σ)) = 0 := by linarith
  simp only [mul_sub, mul_one, sum_sub_distrib] at h0
  linarith

/-- The Gibbs weight without its normalization. -/
def mass (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (σ : Site N m → Bool) : ℝ :=
  exp (β * score closed V H σ)

theorem mass_pos (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (σ : Site N m → Bool) :
    0 < mass β closed V H σ := exp_pos _

theorem mass_flipRight (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (x : Fin N)
    (σ : Site N m → Bool) :
    mass β closed V H (flipRight x σ) = mass β closed V H σ * exp (-2 * link β H x σ) := by
  rw [mass, mass, ← exp_add, mul_score, mul_score]
  simp_rw [columnScore_flipRight]
  have h : ∑ x', link β H x' (flipRight x σ) = ∑ x', link β H x' σ - 2 * link β H x σ := by
    rw [← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase univ (fun x' ↦ link β H x' σ) (mem_univ x),
      link_flipRight_self, sum_congr rfl fun x' hx' ↦
        link_flipRight_of_ne β H (ne_of_mem_erase hx') σ]
    ring
  rw [h]
  congr 1
  ring

/-- For columns `x ∈ P` between two sites, the product of the two spins may be multiplied by the
factors `tanh (link x)`. -/
theorem sum_mass_prod_tanh (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (a b : Site N m)
    (P : Finset (Fin N)) (hP : ∀ x ∈ P, a.1 ≤ x ∧ x < b.1) :
    ∑ σ, mass β closed V H σ * (Tilt.sign (σ a) * Tilt.sign (σ b) * ∏ x ∈ P, tanh (link β H x σ)) =
      ∑ σ, mass β closed V H σ * (Tilt.sign (σ a) * Tilt.sign (σ b)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert x P hx ih =>
    rw [← ih fun x' hx' ↦ hP x' (mem_insert_of_mem hx')]
    obtain ⟨ha, hb⟩ := hP x (mem_insert_self _ _)
    have hP' (σ : Site N m → Bool) : ∏ x' ∈ P, tanh (link β H x' (flipRight x σ)) =
        ∏ x' ∈ P, tanh (link β H x' σ) := prod_congr rfl fun x' hx' ↦ by
      rw [link_flipRight_of_ne β H (fun h ↦ hx (h ▸ hx') : x' ≠ x)]
    have h := sum_mul_tanh (flipRight x) (flipRight_flipRight x) (mass_flipRight β closed V H x)
      (f := fun σ ↦ Tilt.sign (σ a) * Tilt.sign (σ b) * ∏ x' ∈ P, tanh (link β H x' σ))
      (u := link β H x) (fun σ ↦ ?_) (link_flipRight_self β H x)
    · rw [← h]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [prod_insert hx]
      ring
    · rw [hP']
      simp [flipRight, hb, not_lt.2 ha, sign_not]

theorem corr_eq (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (a b : Site N m) :
    corr β closed V H a b = (∑ σ, mass β closed V H σ)⁻¹ *
      ∑ σ, mass β closed V H σ * (Tilt.sign (σ a) * Tilt.sign (σ b)) := rfl

theorem sum_mass_pos (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) :
    0 < ∑ σ, mass β closed V H σ :=
  sum_pos (fun σ _ ↦ mass_pos β closed V H σ) univ_nonempty

/-- The correlation is at most the mean of the product of the factors `|tanh (link x)|`. -/
theorem abs_corr_le_prod_tanh (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (a b : Site N m)
    (P : Finset (Fin N)) (hP : ∀ x ∈ P, a.1 ≤ x ∧ x < b.1) :
    |corr β closed V H a b| ≤ (∑ σ, mass β closed V H σ)⁻¹ *
      ∑ σ, mass β closed V H σ * ∏ x ∈ P, |tanh (link β H x σ)| := by
  rw [corr_eq, ← sum_mass_prod_tanh β closed V H a b P hP, abs_mul,
    abs_of_pos (inv_pos.2 (sum_mass_pos β closed V H))]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_))
    (inv_pos.2 (sum_mass_pos β closed V H)).le
  rw [abs_mul, abs_mul, abs_mul, abs_sign, abs_sign, abs_of_pos (mass_pos β closed V H σ),
    abs_prod, one_mul, one_mul]

theorem abs_corr_le_one (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (a b : Site N m) :
    |corr β closed V H a b| ≤ 1 := by
  refine (abs_corr_le_prod_tanh β closed V H a b ∅ (by simp)).trans_eq ?_
  simp [inv_mul_cancel₀ (sum_mass_pos β closed V H).ne']

theorem corr_comm (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (a b : Site N m) :
    corr β closed V H a b = corr β closed V H b a := by
  simp only [corr, mul_comm]

end StatMech.StiffColumns
