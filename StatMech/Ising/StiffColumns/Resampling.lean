module

public import StatMech.Ising.StiffColumns.Contraction

/-! Resampling one column at fixed values of all other spins, and the contraction factor of a pair
of neighboring columns that take few shapes. -/
@[expose] public section
noncomputable section
open Real Finset
namespace StatMech.StiffColumns

variable {N m : ℕ}

/-- Give column `x` the spins `φ`. -/
def replaceColumn (x : Fin N) (φ : Fin m → Bool) (σ : Site N m → Bool) : Site N m → Bool :=
  fun p ↦ if p.1 = x then φ p.2 else σ p

theorem replaceColumn_self (x : Fin N) (φ : Fin m → Bool) (σ : Site N m → Bool) :
    (fun y ↦ replaceColumn x φ σ (x, y)) = φ := by
  funext y
  simp [replaceColumn]

theorem replaceColumn_of_ne {x x' : Fin N} (h : x' ≠ x) (φ : Fin m → Bool) (σ : Site N m → Bool) :
    (fun y ↦ replaceColumn x φ σ (x', y)) = fun y ↦ σ (x', y) := by
  funext y
  simp [replaceColumn, h]

theorem link_replaceColumn (β : ℝ) (H : Fin N → Fin m → ℝ) {x x' : Fin N} (h : x' ≠ x)
    (h' : (x' : ℕ) + 1 ≠ x) (φ : Fin m → Bool) (σ : Site N m → Bool) :
    link β H x' (replaceColumn x φ σ) = link β H x' σ := by
  unfold link
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs with hN
  · have h1 : (⟨x' + 1, hN⟩ : Fin N) ≠ x := fun e ↦ h' (congrArg Fin.val e)
    simp [replaceColumn, h, h1]
  · rfl

theorem abs_link_le {β : ℝ} (hβ : 0 ≤ β) (H : Fin N → Fin m → ℝ) (x : Fin N)
    (σ : Site N m → Bool) : |link β H x σ| ≤ β * ∑ y, |H x y| := by
  rw [link, abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)) hβ
  split_ifs
  · rw [abs_mul, abs_mul, abs_sign, abs_sign, one_mul, mul_one]
  · simp

/-- Replacing a column by one with a larger score costs at most `4 β B` in the horizontal bonds. -/
theorem mass_le_replaceColumn {β B c : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (closed : Bool)
    (V H : Fin N → Fin m → ℝ) (x : Fin N)
    (hH : ∀ x' : Fin N, x' = x ∨ (x' : ℕ) + 1 = x → ∑ y, |H x' y| ≤ B) (τ : Fin m → Bool)
    (σ : Site N m → Bool)
    (hτ : columnScore closed (V x) (fun y ↦ σ (x, y)) + c ≤ columnScore closed (V x) τ) :
    mass β closed V H σ ≤ exp (4 * β * B - β * c) * mass β closed V H (replaceColumn x τ σ) := by
  classical
  have hlink : ∑ x', link β H x' σ - ∑ x', link β H x' (replaceColumn x τ σ) ≤ 4 * β * B := by
    rw [← sum_sub_distrib]
    calc ∑ x', (link β H x' σ - link β H x' (replaceColumn x τ σ))
        ≤ ∑ x' : Fin N, ((if x' = x then 2 * β * B else 0) +
            if (x' : ℕ) + 1 = x then 2 * β * B else 0) := by
          refine sum_le_sum fun x' _ ↦ ?_
          by_cases h : x' = x ∨ (x' : ℕ) + 1 = x
          · have h1 := (abs_link_le hβ H x' σ).trans (mul_le_mul_of_nonneg_left (hH x' h) hβ)
            have h2 := (abs_link_le hβ H x' (replaceColumn x τ σ)).trans
              (mul_le_mul_of_nonneg_left (hH x' h) hβ)
            have h3 : 2 * β * B ≤ (if x' = x then 2 * β * B else 0) +
                if (x' : ℕ) + 1 = x then 2 * β * B else 0 := by
              have : 0 ≤ 2 * β * B := by positivity
              rcases h with h | h
              · rw [ite_eq_left h]
                split_ifs <;> linarith
              · rw [ite_eq_left h]
                split_ifs <;> linarith
            linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
          · push Not at h
            rw [link_replaceColumn β H h.1 h.2, ite_eq_right h.1, ite_eq_right h.2]
            simp
      _ ≤ 4 * β * B := by
          have h0 : 0 ≤ 2 * β * B := by positivity
          have h1 : ∑ x' : Fin N, (if (x' : ℕ) + 1 = x then 2 * β * B else 0) ≤ 2 * β * B := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have hc : #{x' : Fin N | (x' : ℕ) + 1 = x} ≤ 1 := by
              refine card_le_one.2 fun p hp q hq ↦ Fin.ext ?_
              rw [mem_filter] at hp hq
              omega
            calc _ ≤ ((1 : ℕ) : ℝ) * (2 * β * B) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) h0
              _ = _ := by simp
          rw [sum_add_distrib, sum_ite_eq' univ x, ite_eq_left (mem_univ x)]
          linarith
  have hcol : ∑ x', columnScore closed (V x') (fun y ↦ σ (x', y)) + c ≤
      ∑ x', columnScore closed (V x') (fun y ↦ replaceColumn x τ σ (x', y)) := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ (fun x' ↦ columnScore closed (V x')
      (fun y ↦ replaceColumn x τ σ (x', y))) (mem_univ x), replaceColumn_self,
      sum_congr rfl fun x' hx' ↦ by rw [← replaceColumn_of_ne (ne_of_mem_erase hx') τ σ]]
    linarith
  rw [mass, mass, ← exp_add, exp_le_exp, mul_score, mul_score]
  nlinarith [mul_le_mul_of_nonneg_left hcol hβ]

/-- Every configuration arises from at most `2 ^ m` others by replacing a column. -/
theorem sum_replaceColumn_le (x : Fin N) (τ : Fin m → Bool) {f : (Site N m → Bool) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) : ∑ σ, f (replaceColumn x τ σ) ≤ 2 ^ m * ∑ σ, f σ := by
  classical
  have h (σ : Site N m → Bool) : f (replaceColumn x τ σ) =
      ∑ ρ, if replaceColumn x τ σ = ρ then f ρ else 0 := by simp
  rw [sum_congr rfl fun σ _ ↦ h σ, sum_comm, mul_sum]
  refine sum_le_sum fun ρ _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf ρ)
  have hc : #{σ | replaceColumn x τ σ = ρ} ≤ #(univ : Finset (Fin m → Bool)) := by
    refine card_le_card_of_injOn (fun σ y ↦ σ (x, y)) (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_
    intro σ hσ σ' hσ' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ hσ'
    funext ⟨x', y⟩
    by_cases hx : x' = x
    · subst hx
      exact congrFun e y
    · have := congrFun (hσ.trans hσ'.symm) (x', y)
      simpa [replaceColumn, hx] using this
  calc ((#{σ | replaceColumn x τ σ = ρ} : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        refine Nat.cast_le.2 (hc.trans_eq ?_)
        simp
    _ = 2 ^ m := by simp

/-- Given the spins in all other columns, column `x` has a shape outside `W` with probability at
most `q`. This is stated with an arbitrary nonnegative function of the other columns. -/
def Typical (w : (Site N m → Bool) → ℝ) (x : Fin N) (W : Set (Fin m → Bool)) (q : ℝ) : Prop :=
  ∀ G : (Site N m → Bool) → ℝ, (∀ σ, 0 ≤ G σ) → (∀ φ σ, G (replaceColumn x φ σ) = G σ) →
    ∑ σ, w σ * (G σ * Wᶜ.indicator 1 fun y ↦ σ (x, y)) ≤ q * ∑ σ, w σ * G σ

theorem typical_of_columnScore {β B c : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (closed : Bool)
    (V H : Fin N → Fin m → ℝ) (x : Fin N)
    (hH : ∀ x' : Fin N, x' = x ∨ (x' : ℕ) + 1 = x → ∑ y, |H x' y| ≤ B) (τ : Fin m → Bool)
    (W : Set (Fin m → Bool))
    (hW : ∀ φ ∉ W, columnScore closed (V x) φ + c ≤ columnScore closed (V x) τ) :
    Typical (mass β closed V H) x W (2 ^ m * exp (4 * β * B - β * c)) := by
  intro G hG hGx
  calc ∑ σ, mass β closed V H σ * (G σ * Wᶜ.indicator 1 fun y ↦ σ (x, y))
      ≤ ∑ σ, exp (4 * β * B - β * c) *
          (mass β closed V H (replaceColumn x τ σ) * G (replaceColumn x τ σ)) := by
        refine sum_le_sum fun σ _ ↦ ?_
        rw [hGx, ← mul_assoc, ← mul_assoc]
        by_cases h : (fun y ↦ σ (x, y)) ∈ W
        · rw [Set.indicator_of_notMem (by simpa using h), mul_zero]
          have := mass_pos β closed V H (replaceColumn x τ σ)
          have := hG σ
          positivity
        · rw [Set.indicator_of_mem (by simpa using h), Pi.one_apply, mul_one]
          exact mul_le_mul_of_nonneg_right
            (mass_le_replaceColumn hβ hB closed V H x hH τ σ (hW _ h)) (hG σ)
    _ ≤ exp (4 * β * B - β * c) * (2 ^ m * ∑ σ, mass β closed V H σ * G σ) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_replaceColumn_le x τ
          (f := fun σ ↦ mass β closed V H σ * G σ) fun σ ↦
            mul_nonneg (mass_pos β closed V H σ).le (hG σ)) (exp_pos _).le
    _ = _ := by ring

theorem abs_tanh_le {u v : ℝ} (h : |u| ≤ v) : |tanh u| ≤ 1 - exp (-2 * v) := by
  have key {t : ℝ} (ht : |t| ≤ v) : tanh t ≤ 1 - exp (-2 * v) := by
    have h1 : exp (-2 * v) * exp t ≤ exp (-t) := by
      rw [← exp_add, exp_le_exp]
      linarith [(abs_le.1 ht).2]
    have h2 : exp (-2 * v) * exp (-t) ≤ exp (-t) :=
      mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.2 (by linarith [abs_nonneg t]))
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, div_le_iff₀ (by positivity)]
    linarith
  rw [abs_le]
  have h1 := key h
  have h2 := key ((abs_neg u).trans_le h)
  rw [tanh_neg] at h2
  exact ⟨by linarith, h1⟩

/-- The energy of two shapes of neighboring columns with the couplings `h` between them. -/
def pairScore (h : Fin m → ℝ) (φ φ' : Fin m → Bool) : ℝ :=
  ∑ y, h y * (Tilt.sign (φ y) * Tilt.sign (φ' y))

theorem link_eq (β : ℝ) (H : Fin N → Fin m → ℝ) {x x' : Fin N} (h : (x' : ℕ) = x + 1)
    (σ : Site N m → Bool) : link β H x σ =
      β * pairScore (H x) (fun y ↦ σ (x, y)) (fun y ↦ σ (x', y)) := by
  have hx : (x : ℕ) + 1 < N := h ▸ x'.2
  have e : (⟨x + 1, hx⟩ : Fin N) = x' := Fin.ext h.symm
  simp [link, pairScore, hx, e]

/-- The columns `x` and `x'` are neighbors, take shapes in `W` and `W'` except with conditional
probability `q`, and the energy between two such shapes is at most `v`. -/
structure GoodPair (β : ℝ) (closed : Bool) (V H : Fin N → Fin m → ℝ) (q v : ℝ) (x x' : Fin N) :
    Prop where
  next : (x' : ℕ) = x + 1
  exists_shapes : ∃ W W' : Set (Fin m → Bool), Typical (mass β closed V H) x W q ∧
    Typical (mass β closed V H) x' W' q ∧ ∀ φ ∈ W, ∀ φ' ∈ W', |β * pairScore (H x) φ φ'| ≤ v

/-- One good pair gives a contraction factor for the mean of functions of the other columns. -/
theorem GoodPair.sum_le {β : ℝ} {closed : Bool} {V H : Fin N → Fin m → ℝ} {q v : ℝ}
    {x x' : Fin N} (h : GoodPair β closed V H q v x x') {G : (Site N m → Bool) → ℝ}
    (hG : ∀ σ, 0 ≤ G σ) (hGx : ∀ φ σ, G (replaceColumn x φ σ) = G σ)
    (hGx' : ∀ φ σ, G (replaceColumn x' φ σ) = G σ) :
    ∑ σ, mass β closed V H σ * (|tanh (link β H x σ)| * G σ) ≤
      (1 - exp (-2 * v) * (1 - 2 * q)) * ∑ σ, mass β closed V H σ * G σ := by
  obtain ⟨W, W', hW, hW', hv⟩ := h.exists_shapes
  have h1 := hW G hG hGx
  have h2 := hW' G hG hGx'
  have hp (σ : Site N m → Bool) : |tanh (link β H x σ)| ≤ 1 - exp (-2 * v) + exp (-2 * v) *
      ((Wᶜ.indicator 1 fun y ↦ σ (x, y)) + W'ᶜ.indicator 1 fun y ↦ σ (x', y)) := by
    have h0 := exp_pos (-2 * v)
    have hi (U : Set (Fin m → Bool)) (φ : Fin m → Bool) : (0 : ℝ) ≤ Uᶜ.indicator 1 φ :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h3 := hi W fun y ↦ σ (x, y)
    have h4 := hi W' fun y ↦ σ (x', y)
    by_cases hs : (fun y ↦ σ (x, y)) ∈ W
    · by_cases hs' : (fun y ↦ σ (x', y)) ∈ W'
      · have := abs_tanh_le (link_eq β H h.next σ ▸ hv _ hs _ hs')
        nlinarith
      · rw [Set.indicator_of_mem (s := W'ᶜ) (by simpa using hs'), Pi.one_apply]
        nlinarith [abs_le.2 ⟨(neg_one_lt_tanh (link β H x σ)).le, (tanh_lt_one (link β H x σ)).le⟩]
    · rw [Set.indicator_of_mem (s := Wᶜ) (by simpa using hs), Pi.one_apply]
      nlinarith [abs_le.2 ⟨(neg_one_lt_tanh (link β H x σ)).le, (tanh_lt_one (link β H x σ)).le⟩]
  calc ∑ σ, mass β closed V H σ * (|tanh (link β H x σ)| * G σ)
      ≤ ∑ σ, mass β closed V H σ * ((1 - exp (-2 * v) + exp (-2 * v) *
          ((Wᶜ.indicator 1 fun y ↦ σ (x, y)) + W'ᶜ.indicator 1 fun y ↦ σ (x', y))) * G σ) :=
        sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hp σ) (hG σ)) (mass_pos β closed V H σ).le
    _ = (1 - exp (-2 * v)) * ∑ σ, mass β closed V H σ * G σ + exp (-2 * v) *
          (∑ σ, mass β closed V H σ * (G σ * Wᶜ.indicator 1 fun y ↦ σ (x, y)) +
            ∑ σ, mass β closed V H σ * (G σ * W'ᶜ.indicator 1 fun y ↦ σ (x', y))) := by
        rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun σ _ ↦ by ring
    _ ≤ _ := by nlinarith [exp_pos (-2 * v)]

/-- Disjoint good pairs between two sites each give a contraction factor for their correlation. -/
theorem abs_corr_le_pow {β : ℝ} {closed : Bool} {V H : Fin N → Fin m → ℝ} {q v : ℝ} (hq : 0 ≤ q)
    (hv : 0 ≤ v) (a b : Site N m) (P : Finset (Fin N))
    (hab : ∀ x ∈ P, a.1 ≤ x ∧ x < b.1) (hP : ∀ x ∈ P, ∃ x', GoodPair β closed V H q v x x')
    (hd : ∀ x ∈ P, ∀ x' ∈ P, (x' : ℕ) ≠ x + 1) :
    |corr β closed V H a b| ≤ (1 - exp (-2 * v) * (1 - 2 * q)) ^ #P := by
  classical
  have hr : 0 ≤ 1 - exp (-2 * v) * (1 - 2 * q) := by
    have h1 : exp (-2 * v) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith [exp_pos (-2 * v)]
  suffices h : ∑ σ, mass β closed V H σ * ∏ x ∈ P, |tanh (link β H x σ)| ≤
      (1 - exp (-2 * v) * (1 - 2 * q)) ^ #P * ∑ σ, mass β closed V H σ by
    refine (abs_corr_le_prod_tanh β closed V H a b P hab).trans ?_
    rw [inv_mul_le_iff₀ (sum_mass_pos β closed V H), mul_comm]
    exact h
  clear hab
  induction P using Finset.induction_on with
  | empty => simp
  | insert x P hx ih =>
    obtain ⟨x', hx'⟩ := hP x (mem_insert_self _ _)
    have ih := ih (fun z hz ↦ hP z (mem_insert_of_mem hz)) fun z hz z' hz' ↦
      hd z (mem_insert_of_mem hz) z' (mem_insert_of_mem hz')
    have hne {z : Fin N} (hz : z ∈ P) : z ≠ x := fun h ↦ hx (h ▸ hz)
    have h1 {z : Fin N} (hz : z ∈ P) : (z : ℕ) + 1 ≠ x := fun h ↦
      hd z (mem_insert_of_mem hz) x (mem_insert_self _ _) h.symm
    have h2 {z : Fin N} (hz : z ∈ P) : z ≠ x' := fun h ↦
      hd x (mem_insert_self _ _) z (mem_insert_of_mem hz) (h ▸ hx'.next)
    have h3 {z : Fin N} (hz : z ∈ P) : (z : ℕ) + 1 ≠ x' := fun h ↦
      hne hz (Fin.ext (by have := hx'.next; omega))
    simp_rw [prod_insert hx]
    refine (hx'.sum_le (fun σ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) (fun φ σ ↦ ?_)
      fun φ σ ↦ ?_).trans ?_
    · exact prod_congr rfl fun z hz ↦ by rw [link_replaceColumn β H (hne hz) (h1 hz)]
    · exact prod_congr rfl fun z hz ↦ by rw [link_replaceColumn β H (h2 hz) (h3 hz)]
    · rw [card_insert_of_notMem hx, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hr

end StatMech.StiffColumns
