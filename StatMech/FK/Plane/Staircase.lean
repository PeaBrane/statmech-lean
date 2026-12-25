module

public import StatMech.FK.Plane.Growth

/-!
# An infinite staircase

At the scales `m ^ j U` for `j = 0, 1, 2, …` there are long crossings, alternately along the two
axes, that fail with summable probabilities. They form an infinite staircase, so a fixed finite set
is joined to points at any distance with probability at least one half (`exists_far_meet`).
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R : ℕ} {hq : 1 ≤ q} {χ κ : ℝ}

/-- The leg of the staircase along the axis `k` at the scale with the units `p` and `r`. -/
def stair (m : ℕ) (k : Fin 2) (T : Fin 2 → ℕ) : Leg :=
  leg k 0 (40 * (m * T k : ℕ)) (23 * T (k + 1)) (39 * T (k + 1))

/-- The region of the staircase up to this leg. -/
def upto (m R : ℕ) (k : Fin 2) (T : Fin 2 → ℕ) : Set Pt :=
  {z | -R ≤ z k ∧ -R ≤ z (k + 1) ∧ (z k ≤ 5 * T k ∧ z (k + 1) ≤ 41 * T (k + 1) ∨
    z k ≤ 40 * (m * T k : ℕ) + R ∧ 23 * T (k + 1) - R ≤ z (k + 1) ∧
      z (k + 1) ≤ 39 * T (k + 1) + R)}

/-- The crossing of a leg. -/
theorem Fine.stair_le {T : Fin 2 → ℕ} (h : Fine J hq L T χ) (hJ : Model J a b c L R) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hglue : Glues J hq κ (8 * L : ℕ) R) (hχ : χ ≤ 1)
    (hT : ∀ k, 20 * L + 4 * R < T k) {m : ℕ} (hm : 1 ≤ m) (k : Fin 2) {D : Finset Pt}
    (hD : ∀ z : Pt, (∀ i, |z i| ≤ 60 * (m * T i : ℕ)) → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ (stair m k T).Cr L ω) ≤ (56 * m + 1) * χ ^ κ := by
  have hp := hT k
  have hr := hT (k + 1)
  have h₁ : T k ≤ m * T k := Nat.le_mul_of_pos_left _ hm
  have h₂ : T (k + 1) ≤ m * T (k + 1) := Nat.le_mul_of_pos_left _ hm
  have h₃ : (T k : ℤ) * (7 * m : ℕ) = 7 * (m * T k : ℕ) := by push_cast; ring
  refine (h.long hJ hκ hκ₁ hglue hχ hT k (-T k) (24 * T (k + 1)) (7 * m) (fun z h₄ h₅ h₆ h₇ ↦ ?_)
    ?_ ?_ ?_ ?_ ?_).trans_eq (by push_cast; ring)
  · rw [h₃] at h₅
    refine hD z fun i ↦ ?_
    obtain rfl | rfl : i = k ∨ i = k + 1 := by
      fin_cases i <;> fin_cases k <;> decide
    · rw [abs_le]
      omega
    · rw [abs_le]
      omega
  · omega
  · omega
  · rw [h₃]
    omega
  · omega
  · omega

/-- **One more leg.** -/
theorem Model.stair_succ (hJ : Model J a b c L R) (hglue : Glues J hq κ (8 * L : ℕ) R)
    {T T' : Fin 2 → ℕ} (hT : ∀ k, 20 * L + 4 * R < T k) {m : ℕ} (hm : 12 ≤ m)
    (hT' : ∀ k, T' k = m * T k) (k : Fin 2) {D : Finset Pt}
    (hD : ∀ z : Pt, (∀ i, |z i| ≤ 60 * (m * T' i : ℕ)) → z ∈ D) {B₁ : Set Pt}
    (hB : ∀ z ∈ B₁, ∀ i, 0 ≤ z i ∧ z i ≤ 39 * T i) (hBE : B₁ ⊆ upto m R k T) :
    pr J hq D (fun ω ↦ ¬ Meet (upto m R (k + 1) T') B₁ ((stair m (k + 1) T').en L) ω) ≤
      pr J hq D (fun ω ↦ ¬ Meet (upto m R k T) B₁ ((stair m k T).en L) ω) +
        4 * pr J hq D (fun ω ↦ ¬ (stair m (k + 1) T').Cr L ω) ^ κ := by
  have hL := hJ.one_le
  have hp := hT k
  have hr := hT (k + 1)
  have hp' := hT' k
  have hr' := hT' (k + 1)
  have h₁ : 12 * T k ≤ m * T k := Nat.mul_le_mul_right _ hm
  have h₂ : 12 * T (k + 1) ≤ m * T (k + 1) := Nat.mul_le_mul_right _ hm
  have h₃ : 12 * T' k ≤ m * T' k := Nat.mul_le_mul_right _ hm
  have h₄ : 12 * T' (k + 1) ≤ m * T' (k + 1) := Nat.mul_le_mul_right _ hm
  have hcoord (i : Fin 2) : i = k ∨ i = k + 1 := by
    fin_cases i <;> fin_cases k <;> decide
  refine hJ.glue_leg hglue (Q := stair m (k + 1) T') (g := 23 * T (k + 1) - R - 2 * L) (.inl rfl)
    (.inl rfl) ?_ (fun z hz ↦ ?_) (fun z hz y hy ↦ ?_) (fun z hz ↦ hD z fun i ↦ ?_) hBE
    (fun z hz ↦ .inl ?_) (fun z hz ↦ ?_) (fun z hz h ↦ .inr ?_) (fun z hz y hy ↦ ?_)
    (fun z hz y hy ↦ ?_)
  · simp only [stair, leg]
    omega
  · obtain ⟨h₅, h₆, h₇⟩ := hz
    simp only [upto, Set.mem_ofPred_eq, fin_add_two]
    omega
  · obtain ⟨h₅, h₆, h₇, h₈⟩ := hz
    have h₉ := abs_le.mp (hy k)
    have h₀ := abs_le.mp (hy (k + 1))
    simp only [stair, leg, fin_add_two, one_mul] at h₅ h₆ h₇ h₈
    simp only [upto, Set.mem_ofPred_eq, fin_add_two]
    omega
  · obtain ⟨h₅, h₆, h₇⟩ := hz
    simp only [fin_add_two] at h₅ h₆ h₇
    rw [abs_le]
    rcases hcoord i with rfl | rfl <;> omega
  · have h₅ := hB z hz k
    simp only [stair, leg, fin_add_two, one_mul]
    omega
  · obtain ⟨⟨h₅, h₆, h₇, h₈⟩, h₉⟩ := hz
    simp only [stair, leg, one_mul] at h₅ h₆ h₇ h₈ h₉
    simp only [stair, leg, fin_add_two, one_mul]
    omega
  · obtain ⟨h₅, h₆, h₇⟩ := hz
    simp only [stair, leg, fin_add_two, one_mul] at h ⊢
    omega
  · obtain ⟨⟨h₅, h₆, h₇, h₈⟩, h₉⟩ := hz
    obtain ⟨h₀, h₁', h₂'⟩ := hy
    simp only [stair, leg, fin_add_two, one_mul] at h₅ h₆ h₇ h₈ h₉
    refine ⟨k + 1, ?_⟩
    rw [abs_of_pos (by omega)]
    push_cast
    omega
  · obtain ⟨h₅, h₆, h₇, h₈⟩ := hz
    have h₉ := hB y hy k
    simp only [stair, leg, fin_add_two, one_mul] at h₅ h₆ h₇ h₈
    refine ⟨k, ?_⟩
    rw [abs_of_pos (by omega)]
    omega

/-- The axis of the leg `j`. -/
def axis : ℕ → Fin 2
  | 0 => 0
  | j + 1 => axis j + 1

/-- The unit at the scale `j`. -/
def unit (m : ℕ) (U : Fin 2 → ℕ) (j : ℕ) (k : Fin 2) : ℕ := m ^ j * U k

/-- **The staircase.** -/
theorem Model.staircase (hJ : Model J a b c L R) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hglue : Glues J hq κ (8 * L : ℕ) R) {U : Fin 2 → ℕ} (hU : ∀ k, 20 * L + 4 * R < U k) {m : ℕ}
    (hm : 12 ≤ m) {p : ℕ → ℝ} (hp : ∀ j, p j ≤ 1) (h : ∀ j, Fine J hq L (unit m U j) (p j))
    (n : ℕ) {D : Finset Pt} (hD : ∀ z : Pt, (∀ i, |z i| ≤ 60 * (m * unit m U n i : ℕ)) → z ∈ D) :
    pr J hq D (fun ω ↦ ¬ Meet (upto m R (axis n) (unit m U n)) ((stair m 0 U).st L)
      ((stair m (axis n) (unit m U n)).en L) ω) ≤
        (56 * m + 1) * p 0 ^ κ + ∑ j ∈ Finset.range n, 4 * ((56 * m + 1) * p (j + 1) ^ κ) ^ κ := by
  have hunit (j : ℕ) (k : Fin 2) : U k ≤ unit m U j k :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hsucc (j : ℕ) (k : Fin 2) : unit m U (j + 1) k = m * unit m U j k := by
    simp only [unit, pow_succ]
    ring
  have hbig (j : ℕ) (k : Fin 2) : 20 * L + 4 * R < unit m U j k := (hU k).trans_le (hunit j k)
  have h₀ : unit m U 0 = U := funext fun k ↦ by simp [unit]
  have hB : ∀ z ∈ (stair m 0 U).st L, ∀ i, 0 ≤ z i ∧ z i ≤ 39 * U i := by
    rintro z ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ i
    have h₆ := hU 0
    simp only [stair, leg, one_mul, zero_add] at h₁ h₂ h₃ h₄ h₅
    fin_cases i
    · change 0 ≤ z 0 ∧ z 0 ≤ 39 * U 0
      omega
    · change 0 ≤ z 1 ∧ z 1 ≤ 39 * U 1
      omega
  have hBE : ∀ j : ℕ, (stair m 0 U).st L ⊆ upto m R (axis j) (unit m U j) := by
    intro j z hz
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hz
      have h₆ := hU 0
      simp only [stair, leg, one_mul] at h₁ h₂ h₃ h₄ h₅
      rw [h₀]
      simp only [zero_add] at h₃ h₄
      refine ⟨?_, ?_, .inl ⟨?_, ?_⟩⟩ <;> simp only [axis, zero_add] <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h₁ (i) := hB z hz i
      have h₂ (i) : 12 * U i ≤ unit m U (j + 1) i := by
        rw [hsucc]
        exact Nat.mul_le_mul hm (hunit j i)
      have h₃ := h₁ (axis (j + 1))
      have h₄ := h₁ (axis (j + 1) + 1)
      have h₅ := h₂ (axis (j + 1))
      have h₆ := h₂ (axis (j + 1) + 1)
      exact ⟨by omega, by omega, .inl ⟨by omega, by omega⟩⟩
  have hmono {j n : ℕ} (hj : j ≤ n) (i : Fin 2) : unit m U j i ≤ unit m U n i :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)
  have key : ∀ j ≤ n, pr J hq D (fun ω ↦ ¬ Meet (upto m R (axis j) (unit m U j))
      ((stair m 0 U).st L) ((stair m (axis j) (unit m U j)).en L) ω) ≤
        (56 * m + 1) * p 0 ^ κ + ∑ i ∈ Finset.range j, 4 * ((56 * m + 1) * p (i + 1) ^ κ) ^ κ := by
    intro j hj
    have hDj {j : ℕ} (hj : j ≤ n) (z : Pt) (hz : ∀ i, |z i| ≤ 60 * (m * unit m U j i : ℕ)) :
        z ∈ D := hD z fun i ↦ (hz i).trans (by
      exact_mod_cast Nat.mul_le_mul_left 60 (Nat.mul_le_mul_left m (hmono hj i)))
    induction j with
    | zero =>
      rw [sum_range_zero, add_zero]
      have h₁ := (h 0).stair_le hJ hκ hκ₁ hglue (hp 0) (hbig 0) (by omega) 0 (hDj hj)
      refine le_trans (pr_mono fun ω _ h₂ (h₃ : (stair m 0 (unit m U 0)).Cr L ω) ↦ h₂ ?_) h₁
      rw [h₀] at h₃ ⊢
      obtain ⟨x, hx, y, hy, hxy⟩ := h₃
      refine ⟨x, hx, y, hy, hxy.mono (fun z hz ↦ ?_) subset_rfl⟩
      obtain ⟨h₄, h₅, h₆, h₇⟩ := hz
      simp only [stair, leg, one_mul] at h₄ h₅ h₆ h₇
      refine ⟨?_, ?_, .inr ⟨?_, ?_, ?_⟩⟩ <;> simp only [axis] <;> omega
    | succ j ih =>
      have h₁ := hJ.stair_succ (hq := hq) hglue (hbig j) hm (hsucc j) (axis j) (hDj hj)
        (fun z hz i ↦ ⟨(hB z hz i).1, (hB z hz i).2.trans (by
          exact_mod_cast Nat.mul_le_mul_left 39 (hunit j i))⟩) (hBE j)
      have h₂ := (h (j + 1)).stair_le hJ hκ hκ₁ hglue (hp (j + 1)) (hbig (j + 1)) (by omega)
        (axis (j + 1)) (hDj hj)
      rw [sum_range_succ, ← add_assoc]
      exact h₁.trans (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow pr_nonneg h₂ hκ.le) (by norm_num)))
  exact key n le_rfl

theorem le_unit {m : ℕ} (hm : 0 < m) (U : Fin 2 → ℕ) (j : ℕ) (k : Fin 2) : U k ≤ unit m U j k :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos hm)

/-- The failure probabilities decrease geometrically along the scales. -/
theorem Fine.scales (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (hm₂ : 2 ≤ κ * m) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hη₂ : (96 * m + 1) ^ m * η ≤ 1 / 2) (hJ : Model J a b c L R)
    (hglue : Glues J hq κ (8 * L : ℕ) R) {U : Fin 2 → ℕ} (hU : ∀ k, 20 * L + 4 * R < U k)
    (h : Fine J hq L U η) (j : ℕ) : Fine J hq L (unit (6 * m) U j) (η * (1 / 2) ^ j) := by
  induction j with
  | zero =>
    have h₄ : unit (6 * m) U 0 = U := funext fun k ↦ by simp [unit]
    rw [h₄]
    exact h.mono (by simp)
  | succ j ih =>
    have h₄ : unit (6 * m) U (j + 1) = fun k ↦ 6 * m * unit (6 * m) U j k := funext fun k ↦ by
      simp only [unit, pow_succ]
      ring
    rw [h₄]
    set p : ℝ := η * (1 / 2) ^ j with hp
    have hp₀ : 0 < p := by positivity
    have hp₁ : p ≤ η := mul_le_of_le_one_right hη.le (pow_le_one₀ (by norm_num) (by norm_num))
    refine (ih.next hJ hκ hκ₁ hglue (hp₁.trans hη₁)
      (fun k ↦ (hU k).trans_le (le_unit (by omega) U j k)) hm).mono ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hp₀.le]
    have h₅ : p ^ (κ * m) ≤ p ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hp₀ (hp₁.trans hη₁) hm₂
    have hC₀ : (0 : ℝ) ≤ (96 * m + 1) ^ m := by positivity
    have h₆ : (96 * m + 1) ^ m * p ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hp₁ hC₀).trans hη₂
    calc (96 * m + 1) ^ m * p ^ (κ * m) ≤ (96 * m + 1) ^ m * p ^ 2 :=
          mul_le_mul_of_nonneg_left h₅ hC₀
      _ = (96 * m + 1) ^ m * p * p := by ring
      _ ≤ 1 / 2 * p := mul_le_mul_of_nonneg_right h₆ hp₀.le
      _ = η * (1 / 2) ^ (j + 1) := by rw [hp, pow_succ]; ring

/-- The sum of the failure probabilities along the staircase. -/
theorem sum_stair_le (hκ : 0 < κ) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (n : ℕ) :
    C * (η * (1 / 2) ^ 0) ^ κ +
      ∑ j ∈ Finset.range n, 4 * (C * (η * (1 / 2) ^ (j + 1)) ^ κ) ^ κ ≤
    C * η ^ κ + 4 * (C ^ κ * η ^ (κ * κ)) * (1 - (1 / 2) ^ (κ * κ))⁻¹ := by
  set ρ : ℝ := (1 / 2) ^ (κ * κ) with hρ
  have hρ₀ : 0 ≤ ρ := by positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos hκ hκ)
  have h₄ (j : ℕ) : 4 * (C * (η * (1 / 2) ^ (j + 1)) ^ κ) ^ κ ≤
      4 * (C ^ κ * η ^ (κ * κ)) * ρ ^ j := by
    have h₅ : η * (1 / 2 : ℝ) ^ (j + 1) ≤ η * (1 / 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ) hη.le
    have h₆ : (C * (η * (1 / 2) ^ j) ^ κ) ^ κ = C ^ κ * η ^ (κ * κ) * ρ ^ j := by
      have h₈ : ((1 / 2 : ℝ) ^ j) ^ (κ * κ) = ρ ^ j := by
        rw [hρ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity),
        Real.mul_rpow hη.le (by positivity), h₈, mul_assoc]
    have h₇ : (C * (η * (1 / 2) ^ (j + 1)) ^ κ) ^ κ ≤ (C * (η * (1 / 2) ^ j) ^ κ) ^ κ :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h₅ hκ.le) hC.le) hκ.le
    rw [h₆] at h₇
    linarith
  refine add_le_add (by simp) ((sum_le_sum fun j _ ↦ h₄ j).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hρ₀ hρ₁]
  exact (summable_geometric_of_lt_one hρ₀ hρ₁).sum_le_tsum _ fun j _ ↦ pow_nonneg hρ₀ j

/-- A small `η` for the sum. -/
theorem exists_small (hκ : 0 < κ) (C B : ℝ) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    B * η ≤ 1 / 2 ∧
      C * η ^ κ + 4 * (C ^ κ * η ^ (κ * κ)) * (1 - (1 / 2) ^ (κ * κ))⁻¹ ≤ 1 / 2 := by
  have h₁ : ContinuousAt (fun η : ℝ ↦
      C * η ^ κ + 4 * (C ^ κ * η ^ (κ * κ)) * (1 - (1 / 2) ^ (κ * κ))⁻¹) 0 :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (.inr hκ.le))).add
      ((continuousAt_const.mul (continuousAt_const.mul
        (continuousAt_id.rpow_const (.inr (mul_pos hκ hκ).le)))).mul continuousAt_const)
  have hlim := h₁.tendsto
  simp only [Real.zero_rpow hκ.ne', Real.zero_rpow (mul_pos hκ hκ).ne', mul_zero, zero_mul,
    add_zero] at hlim
  have hlim' : Tendsto (fun η : ℝ ↦ B * η) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun η : ℝ ↦ B * η).tendsto' 0 0 (mul_zero B)
  obtain ⟨η, ⟨h₂, h₃, h₄⟩, hη⟩ := ((((hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((eventually_le_nhds (one_pos : (0 : ℝ) < 1)).and
      (hlim'.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨η, hη, h₃, h₄, h₂⟩

theorem upto_bound {m : ℕ} (hm : 1 ≤ m) {k : Fin 2} {T : Fin 2 → ℕ} (hT : ∀ i, R < T i) {z : Pt}
    (hz : z ∈ upto m R k T) (i : Fin 2) : |z i| ≤ 60 * (m * T i : ℕ) := by
  obtain ⟨g₁, g₂, g₃⟩ := hz
  have hk := hT k
  have hk' := hT (k + 1)
  have h₁ : T k ≤ m * T k := Nat.le_mul_of_pos_left _ hm
  have h₂ : T (k + 1) ≤ m * T (k + 1) := Nat.le_mul_of_pos_left _ hm
  obtain rfl | rfl : i = k ∨ i = k + 1 := by
    fin_cases i <;> fin_cases k <;> decide
  · rw [abs_le]
    omega
  · rw [abs_le]
    omega

theorem stair_far {m : ℕ} (hm : 2 ≤ m) {U : Fin 2 → ℕ} (hU : ∀ i, L < U i) {K : ℕ} {k : Fin 2}
    {z : Pt} (hz : z ∈ (stair m k (unit m U K)).en L) : K < |z k| := by
  have h₈ := hz.2
  simp only [stair, leg, one_mul] at h₈
  have hk := (hU k).trans_le (le_unit (m := m) (by omega) U K k)
  have hmk : unit m U K k ≤ m * unit m U K k := Nat.le_mul_of_pos_left _ (by omega)
  have hK : K ≤ unit m U K k :=
    (Nat.lt_pow_self (by omega)).le.trans (Nat.le_mul_of_pos_right _ (by have := hU k; omega))
  have h₉ := le_abs_self (z k)
  omega

/-- **Percolation.** If the two crossings at some large scale fail with probability at most `η`,
then a fixed finite set is joined to points at any distance with probability at least one half. -/
theorem exists_far_meet {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) : ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R : ℕ} {hq : 1 ≤ q}, Model J a b c L R →
      Glues J hq κ (8 * L : ℕ) R → ∀ {U : Fin 2 → ℕ}, (∀ k, 20 * L + 4 * R < U k) →
      Fine J hq L U η → ∀ K : ℕ, ∃ D : Finset Pt,
        1 / 2 ≤ pr J hq D (Meet D ((stair m 0 U).st L) {z | ∃ i, K < |z i|}) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 / κ ≤ m := exists_nat_ge _
  have hm₂ : 2 ≤ κ * m := by rwa [div_le_iff₀' hκ] at hm
  have hm₃ : 2 ≤ m := by
    have h₁ : (2 : ℝ) ≤ m := hm₂.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hκ₁)
    exact_mod_cast h₁
  obtain ⟨η, hη, hη₁, hη₂, h₁⟩ := exists_small hκ (56 * (6 * m : ℕ) + 1) ((96 * m + 1) ^ m)
  refine ⟨6 * m, η, hη, ?_⟩
  intro J a b q c L R hq hJ hglue U hU hfine K
  let u : Fin 2 → ℤ := fun i ↦ 60 * (6 * m * unit (6 * m) U K i : ℕ)
  let D : Finset Pt := rect (-u 0) (u 0) (-u 1) (u 1)
  have hD (z : Pt) (hz : ∀ i, |z i| ≤ 60 * (6 * m * unit (6 * m) U K i : ℕ)) : z ∈ D := by
    have h₄ := abs_le.mp (hz 0)
    have h₅ := abs_le.mp (hz 1)
    exact mem_rect.mpr ⟨h₄.1, h₄.2, h₅.1, h₅.2⟩
  have hp (j : ℕ) : η * (1 / 2) ^ j ≤ 1 :=
    (mul_le_of_le_one_right hη.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hη₁
  have h₄ := ((hJ.staircase (hq := hq) hκ hκ₁ hglue hU (by omega) hp
    (hfine.scales hκ hκ₁ (by omega) hm₂ hη hη₁ hη₂ hJ hglue hU) K hD).trans
      (sum_stair_le hκ (by positivity) hη K)).trans h₁
  refine ⟨D, ?_⟩
  have hsub : upto (6 * m) R (axis K) (unit (6 * m) U K) ⊆ D := fun z hz ↦
    hD z (upto_bound (by omega) (fun i ↦ by
      have h₂ := hU i
      have h₃ := le_unit (m := 6 * m) (by omega) U K i
      omega) hz)
  have hfar : (stair (6 * m) (axis K) (unit (6 * m) U K)).en L ⊆ {z | ∃ i, K < |z i|} := fun z hz ↦
    ⟨axis K, stair_far (by omega) (fun i ↦ by have := hU i; omega) hz⟩
  have h₅ : pr J hq D (fun ω ↦ ¬ Meet D ((stair (6 * m) 0 U).st L) {z | ∃ i, K < |z i|} ω) ≤
      1 / 2 := by
    refine le_trans (pr_mono fun ω _ h₆ (h₇ : Meet _ _ _ ω) ↦ h₆ ?_) h₄
    exact h₇.mono hsub subset_rfl hfar subset_rfl
  rw [pr_not] at h₅
  linarith

end StatMech.FKDomain
