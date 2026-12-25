module

public import StatMech.FK.Plane.Amplify
public import StatMech.FK.Plane.Potential
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Vertical connections in rectangles

The assumptions `Arms` say that the clusters near a box are unique, and that a box is joined to the
left or to the right side of the rectangles `Om n`. Under these assumptions, there are infinitely
many `n` such that all boxes at vertical distance at most `n ^ 3` are joined in `Om n` with high
probability (`Arms.exists_vertical`).
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
namespace StatMech.FKDomain

/-- Uniqueness of the clusters near a box, and exits through the left or right side. -/
structure Arms (J : Sym2 Pt → ℝ≥0) {q : ℝ} (hq : 1 ≤ q) (L : ℕ) (M M' : ℕ → ℕ) (ε : ℕ → ℝ) :
    Prop where
  tendsto : Tendsto ε atTop (𝓝 0)
  le : ∀ u, u ≤ M u
  le' : ∀ u, M u ≤ M' u
  uniq : ∀ᶠ u in atTop, ∀ (z : Pt) (D : Finset Pt), box z (M' u) ⊆ D →
    pr J hq D (fun ω ↦ ¬ Uniq L z u (M u) ω) ≤ ε u
  side : ∀ᶠ u in atTop, ∀ᶠ n in atTop, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n Set.univ ω) ≤ ε u

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R M M' u n : ℕ} {hq : 1 ≤ q}

/-- An exit gives a connection between two boxes that contain the smaller box. -/
theorem Model.not_big_one_le (hJ : Model J a b c L R) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hn : 2 * M + u + L < n) {y : ℕ} (hy : y ≤ 1) :
    pr J hq (Om n) (fun ω ↦ ¬ Big M (u + 8 * L) (Om n) 0 (up y) ω) ≤
      pr J hq (Om n) fun ω ↦ ¬ Exit L u σ n Set.univ ω := by
  have hL := hJ.one_le
  refine pr_mono fun ω _ h h' ↦ h ?_
  obtain ⟨x, hx, w, ⟨hw, -⟩, hxw⟩ := h'
  have h₀ := abs_le.mp (mem_box.mp hx 0)
  have h₁ := abs_le.mp (mem_box.mp hx 1)
  simp only [Pi.zero_apply] at h₀ h₁
  refine ⟨x, box_mono (by omega) hx, x, mem_box.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), .refl,
    x, w, .refl, hxw, 0, ?_⟩
  · change |x 0 - 0| ≤ _
    rw [abs_le]
    omega
  · change |x 1 - (y : ℤ)| ≤ _
    rw [abs_le]
    omega
  · rcases abs_cases (x 0 - w 0) with h₂ | h₂ <;> rcases hσ with rfl | rfl <;> omega

theorem not_big_mono (hJ : ∀ z x y, J s(x + z, y + z) = J s(x, y)) {m : ℕ} (hmn : m ≤ n) (z : Pt) :
    pr J hq (Om n) (fun ω ↦ ¬ Big M u (Om n) 0 z ω) ≤
      pr J hq (Om m) fun ω ↦ ¬ Big M u (Om m) 0 z ω := by
  have h := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ 0 (z := 0) (z' := z) (D₀ := Om m)
    (D := Om n) fun x hx ↦ by
      have h₁ := mem_Om.mp hx
      have h₂ := hgt_mono hmn
      rw [add_zero, mem_Om]
      omega
  rwa [add_zero, add_zero] at h

/-- The scales at which the amplification does not fail. All constants are fixed here. -/
theorem Model.exists_scale (hJ : Model J a b c L R) {κ : ℝ} (hκ : 0 ≤ κ)
    (hglue : Glues J hq κ (8 * L : ℕ) R) {ν A n₀ : ℕ} {μ μ₁ ε η : ℝ} (hν : 1 ≤ ν)
    (hA : 2 * ((8 * ν) ^ 3) ^ 3 ≤ A) (huM : u + 8 * L ≤ M) (hMM : M ≤ M')
    (hn₀ : 2 * M + M' + 4 * u + 32 * L + R < n₀) (hμ : 0 < μ) (hμ' : μ ≤ 1 / 2)
    (hμc : μ * (1 + closeConst b c L) < 1) (hμ₀ : 0 ≤ μ₁) (hμ₁ : μ₁ < 1)
    (hμμ : μ ≤ μ₁ ^ (4 * A))
    (hU : ∀ (z : Pt) (D : Finset Pt), box z M' ⊆ D →
      pr J hq D (fun ω ↦ ¬ Uniq L z (u + 8 * L) M ω) ≤ ε)
    (hside : ∀ n, n₀ ≤ n → ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      pr J hq (Om n) (fun ω ↦ ¬ Exit L u σ n Set.univ ω) ≤ μ ^ 4)
    (hη : A * ((1 / 2) ^ ν + 10 * ν * (μ₁ + 4 * (2 * μ) ^ κ + ε) + ε) ≤ η) (hη' : η ≤ 1 / 2) :
    ∃ n, n₀ ≤ n ∧ ∀ y : ℕ, y ≤ n ^ 3 →
      pr J hq (Om n) (fun ω ↦ ¬ Big M (u + 8 * L) (Om n) 0 (up y) ω) ≤ η := by
  by_contra! hno
  have hL := hJ.one_le
  let N (i : ℕ) : ℕ := (8 * ν) ^ i * n₀
  have hN₁ (i) : 1 ≤ (8 * ν) ^ i := Nat.pow_pos (by omega)
  have hN₀ (i) : n₀ ≤ N i := Nat.le_mul_of_pos_left _ (hN₁ i)
  have hN₂ (i) : N (i + 1) = 8 * (ν * N i) := by
    simp only [N, pow_succ]
    ring
  have hN₃ {j i : ℕ} (hji : j < i) : 4 * N j ≤ N i := by
    have h₁ : (8 * ν) ^ (j + 1) ≤ (8 * ν) ^ i := Nat.pow_le_pow_right (by omega) hji
    calc 4 * N j ≤ 8 * (ν * N j) := by
          have := Nat.le_mul_of_pos_left (N j) hν
          omega
      _ = N (j + 1) := (hN₂ j).symm
      _ ≤ N i := Nat.mul_le_mul_right n₀ h₁
  have hN₄ (i) : N i ^ 3 = n₀ ^ 3 * ((8 * ν) ^ 3) ^ i := by
    simp only [N]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 3, mul_comm]
  choose sg hsg hexit using fun i ↦ hside (N i) (hN₀ i)
  have hwin (i) := hJ.exists_window (hq := hq) (hsg i) (by have := hN₀ i; omega) hμ
    (by linarith) hμc (hexit i)
  choose s t hs ht hst hE₁ hE₂ hE₃ using hwin
  let w (i : ℕ) : ℕ := (t i - s i).toNat
  have hw (i) : (w i : ℤ) = t i - s i := Int.toNat_of_nonneg (by have := hst i; omega)
  let F (i y : ℕ) : ℝ := pr J hq (Om (N i)) fun ω ↦ ¬ Big M (u + 8 * L) (Om (N i)) 0 (up y) ω
  let Good (i y : ℕ) : Prop := ∀ y' ≤ y, F i y' ≤ 1 / 2
  let lam (i : ℕ) : ℕ := Nat.findGreatest (Good i) (N i ^ 3)
  have hgood₁ (i) : Good i 1 := fun y hy ↦ by
    refine (hJ.not_big_one_le (hsg i) (by have := hN₀ i; omega) hy).trans ((hexit i).trans ?_)
    have h₁ : μ ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hμ.le hμ' 4
    norm_num at h₁ ⊢
    linarith
  have hN₅ (i) : 1 ≤ N i ^ 3 := Nat.pow_pos (by have := hN₀ i; omega)
  have hlam₁ (i) : 1 ≤ lam i := Nat.le_findGreatest (hN₅ i) (hgood₁ i)
  have hlam₂ (i) : Good i (lam i) := Nat.findGreatest_spec (hN₅ i) (hgood₁ i)
  have hlam₃ (i) : lam i ≤ N i ^ 3 := Nat.findGreatest_le _
  have hNmono (i) : N i ≤ N (i + 1) := by
    have : 4 * N i ≤ N (i + 1) := hN₃ (Nat.lt_succ_self i)
    omega
  have hmono (i) : lam i ≤ lam (i + 1) := Nat.le_findGreatest
    ((hlam₃ i).trans (Nat.pow_le_pow_left (hNmono i) 3)) fun y hy ↦
      (not_big_mono hJ.inv (hNmono i) _).trans (hlam₂ i y hy)
  have hA₁ : 1 ≤ A := by
    have : 1 ≤ ((8 * ν) ^ 3) ^ 3 := Nat.pow_pos (Nat.pow_pos (by omega))
    omega
  refine growth_false (A := A) (w := w) (lam := lam) (sg := sg) (C := 108 * n₀ ^ 3)
    (B := (8 * ν) ^ 3) ?_ (Nat.pow_pos (by omega)) hA hsg hlam₁ hmono (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_) fun i j hji hjs hwij ↦ ?_
  · have : 1 ≤ n₀ ^ 3 := Nat.pow_pos (by omega)
    omega
  · have h₁ := hw i
    have h₂ := hst i
    omega
  · have h₁ := hw i
    have h₂ := hs i
    have h₃ := ht i
    have h₄ : hgt (N i) = 54 * (N i ^ 3 : ℕ) := by rw [hgt]; push_cast; ring
    rw [mul_assoc, ← hN₄]
    omega
  · rw [mul_assoc, ← hN₄]
    have := hlam₃ i
    omega
  · have hNj := hN₀ j
    have hNi := hN₀ i
    obtain ⟨v, hv, hv₀, hv₁, hψ⟩ := hJ.exists_direction (hq := hq) hκ hglue (M := M) (u := u)
      (N := A) (hsg i) (m := N j) (n := N i) (s := s j) (t := t j) (s' := s i) (t' := t i)
      (μ := μ) (μ₁ := μ₁) (by omega) (hN₃ hji) hA₁ hμ₀ hμ₁ (hst j) (hs j) (ht j) (hs i)
      (by rw [← hw, ← hw]; exact_mod_cast hwij) (hjs ▸ hE₁ j) (hjs ▸ hE₃ j) ((hE₂ i).trans hμμ)
    have hamp {y : ℕ} (hy : y ≤ A * lam i) (hy' : y ≤ N (i + 1) ^ 3) : F (i + 1) y ≤ η :=
      (hJ.amplify_sum (hq := hq) (n := N i) (n₁ := N (i + 1)) huM hMM (by omega) hν (by omega) hv
        hv₀ hv₁ hψ hU (hlam₂ i) (hN₂ i).ge hA₁ hy hy').trans hη
    obtain ⟨y, hy, hy'⟩ := hno (N (i + 1)) (hN₀ _)
    have h₁ : A * lam i ≤ N (i + 1) ^ 3 := by
      by_contra! h₂
      exact (hamp (hy.trans h₂.le) hy).not_gt hy'
    exact Nat.le_findGreatest h₁ fun y hy ↦ (hamp hy (hy.trans h₁)).trans hη'

/-- **Vertical connections.** -/
theorem Arms.exists_vertical {M M' : ℕ → ℕ} {ε : ℕ → ℝ} (h : Arms J hq L M M' ε)
    (hJ : Model J a b c L R) {κ : ℝ} (hκ : 0 < κ) (hglue : Glues J hq κ (8 * L : ℕ) R) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ u in atTop, ∃ᶠ n in atTop, ∀ y : ℕ, y ≤ n ^ 3 →
      pr J hq (Om n) (fun ω ↦ ¬ Big (M u) u (Om n) 0 (up y) ω) ≤ η := by
  wlog hη' : η ≤ 1 / 2 generalizing η
  · exact (this one_half_pos le_rfl).mono fun u hu ↦ hu.mono fun n hn y hy ↦
      (hn y hy).trans (not_le.mp hη').le
  obtain ⟨ν, hν, hν'⟩ : ∃ ν : ℕ, 1 ≤ ν ∧
      ((2 * ((8 * ν) ^ 3) ^ 3 : ℕ) : ℝ) * (1 / 2) ^ ν < η / 4 := by
    have h₁ : Tendsto (fun ν : ℕ ↦ (2 * 8 ^ 9 : ℝ) * ((ν : ℝ) ^ 9 * (1 / 2) ^ ν)) atTop (𝓝 0) := by
      rw [← mul_zero (2 * 8 ^ 9 : ℝ)]
      exact (tendsto_pow_const_mul_const_pow_of_abs_lt_one 9
        (by rw [abs_of_pos] <;> norm_num)).const_mul _
    obtain ⟨ν, h₂, h₃⟩ := ((h₁.eventually_lt_const (by positivity : 0 < η / 4)).and
      (eventually_ge_atTop 1)).exists
    refine ⟨ν, h₃, lt_of_eq_of_lt ?_ h₂⟩
    push_cast
    ring
  set A : ℕ := 2 * ((8 * ν) ^ 3) ^ 3 with hA
  have hA₁ : 1 ≤ A := by
    have : 1 ≤ ((8 * ν) ^ 3) ^ 3 := Nat.pow_pos (Nat.pow_pos (by omega))
    omega
  have hA₀ : (0 : ℝ) < A := by exact_mod_cast hA₁
  have hν₀ : (0 : ℝ) < ν := by exact_mod_cast hν
  have hC : (0 : ℝ) ≤ closeConst b c L := by
    rw [closeConst]
    positivity
  set μ₁ : ℝ := min (1 / 2) (η / (80 * A * ν)) with hμ₁
  have hμ₁₀ : 0 < μ₁ := lt_min (by norm_num) (by positivity)
  have hlim : Tendsto (fun μ : ℝ ↦ 4 * (2 * μ) ^ κ) (𝓝 0) (𝓝 0) := by
    have h₁ : ContinuousAt (fun μ : ℝ ↦ 4 * (2 * μ) ^ κ) 0 :=
      continuousAt_const.mul (ContinuousAt.rpow_const (f := fun μ : ℝ ↦ 2 * μ) (by fun_prop)
        (.inr hκ.le))
    have h₂ := h₁.tendsto
    rwa [mul_zero, Real.zero_rpow hκ.ne', mul_zero] at h₂
  obtain ⟨μ, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩ : ∃ μ : ℝ, (4 * (2 * μ) ^ κ < η / (80 * A * ν) ∧ μ ≤ 1 / 2 ∧
      μ * (1 + closeConst b c L) < 1 ∧ μ ≤ μ₁ ^ (4 * A)) ∧ 0 < μ := by
    have h₁ : ∀ᶠ μ : ℝ in 𝓝 0, 4 * (2 * μ) ^ κ < η / (80 * A * ν) ∧ μ ≤ 1 / 2 ∧
        μ * (1 + closeConst b c L) < 1 ∧ μ ≤ μ₁ ^ (4 * A) := by
      refine (hlim.eventually_lt_const (by positivity)).and ((eventually_le_nhds (by norm_num)).and
        (Eventually.and ?_ (eventually_le_nhds (by positivity))))
      have h₂ : Tendsto (fun μ : ℝ ↦ μ * (1 + closeConst b c L)) (𝓝 0) (𝓝 0) := by
        have h₃ : Continuous fun μ : ℝ ↦ μ * (1 + closeConst b c L) := by fun_prop
        simpa using h₃.tendsto 0
      exact h₂.eventually_lt_const one_pos
    exact ((h₁.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hsub : Tendsto (fun u ↦ u - 8 * L) atTop atTop := tendsto_sub_atTop_nat _
  filter_upwards [h.uniq, hsub.eventually h.side, eventually_ge_atTop (8 * L),
    h.tendsto.eventually_le_const (by positivity : 0 < η / (80 * A * ν)),
    hsub.eventually (h.tendsto.eventually_le_const (by positivity : 0 < μ ^ 4))]
    with u hU hside hu hε hε'
  rw [frequently_atTop]
  intro K
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hside
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 8 * L := ⟨u - 8 * L, by omega⟩
  rw [Nat.add_sub_cancel] at hn₁ hε'
  set n₀ := max (max K n₁) (2 * M (u' + 8 * L) + M' (u' + 8 * L) + 4 * u' + 32 * L + R + 1) with hn₀
  have hsmall : A * ((1 / 2) ^ ν + 10 * ν * (μ₁ + 4 * (2 * μ) ^ κ + ε (u' + 8 * L)) +
      ε (u' + 8 * L)) ≤ η := by
    have h₆ : μ₁ ≤ η / (80 * A * ν) := min_le_right _ _
    set θ := η / (80 * A * ν) with hθ
    have h₇ : A * ν * θ = η / 80 := by
      rw [hθ]
      field_simp
    have h₈ : A * θ ≤ η / 80 := by
      rw [← h₇, mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ?_) hA₀.le
      exact_mod_cast hν
    calc _ ≤ A * ((1 / 2) ^ ν + 10 * ν * (θ + θ + θ) + θ) := by gcongr
      _ = A * (1 / 2) ^ ν + 30 * (A * ν * θ) + A * θ := by ring
      _ ≤ η := by
        rw [h₇]
        linarith
  obtain ⟨n, hn, hy⟩ := hJ.exists_scale (hq := hq) hκ.le hglue (n₀ := n₀) (μ := μ) (μ₁ := μ₁)
    (η := η) hν hA.ge (h.le _) (h.le' _) (by omega) h₅ h₂ h₃ hμ₁₀.le
    ((min_le_left _ _).trans_lt (by norm_num)) h₄ hU (fun n hn ↦ by
      obtain ⟨σ, hσ, h₆⟩ := hn₁ n (by omega)
      exact ⟨σ, hσ, h₆.trans hε'⟩) hsmall hη'
  exact ⟨n, by omega, hy⟩

end StatMech.FKDomain
