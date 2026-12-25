module

public import StatMech.FK.Plane.Direction

/-!
# One direction improves the other

Suppose that boxes at a distance of order `n` in a direction `v` are joined with high probability,
and that boxes at the vertical distance `y` are joined in `Om n` with probability at least one half.
Many translates of `Om n` along the direction `v` are disjoint, so in one of them there is a
vertical connection, and the connections in the direction `v` lead back to the origin. So the
vertical connection has high probability in a larger rectangle (`Model.amplify`), and also for
larger vertical distances (`Model.amplify_sum`).
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R M M' u n : ℕ} {hq : 1 ≤ q}

theorem pr_not_big_shift (hJ : ∀ z x y, J s(x + z, y + z) = J s(x, y)) (w : Pt) {z z' : Pt}
    {D₀ D : Finset Pt} (hD : ∀ x ∈ D₀, x + w ∈ D) :
    pr J hq D (fun ω ↦ ¬ Big M u D (z + w) (z' + w) ω) ≤
      pr J hq D₀ fun ω ↦ ¬ Big M u D₀ z z' ω := by
  rw [pr_not, pr_not]
  exact sub_le_sub_left (pr_shift_le hJ w hD monotone_big fun ω h ↦ h.shift hD) 1

theorem Big.chain_down {D : Set Pt} {ω : Finset (Sym2 Pt)} (hω : Short L ω) (huM : u ≤ M)
    {z : ℕ → Pt} {w : Pt} {j : ℕ} (hM : ∀ i ≤ j, (box (z i) M : Set Pt) ⊆ D)
    (hU : ∀ i ≤ j, Uniq L (z i) u M ω) (h : ∀ i < j, Big M u D (z i) (z (i + 1)) ω)
    (h₀ : Big M u D w (z j) ω) : Big M u D w (z 0) ω := by
  induction j with
  | zero => exact h₀
  | succ j ih =>
    exact ih (fun i hi ↦ hM i (by omega)) (fun i hi ↦ hU i (by omega)) (fun i hi ↦ h i (by omega))
      (h₀.trans hω le_rfl huM (hM _ le_rfl) (hU _ le_rfl) (h j (by omega)).symm)

/-- A chain of connections, in terms of probabilities. -/
theorem Model.not_big_chain_le (hJ : Model J a b c L R) (huM : u ≤ M) {D : Finset Pt}
    {z : ℕ → Pt} {η ε : ℝ} {Q : ℕ} (hM : ∀ i ≤ Q, box (z i) M ⊆ D)
    (h : ∀ i < Q, pr J hq D (fun ω ↦ ¬ Big M u D (z i) (z (i + 1)) ω) ≤ η)
    (hU : ∀ i ≤ Q, pr J hq D (fun ω ↦ ¬ Uniq L (z i) u M ω) ≤ ε) (hQ : 1 ≤ Q) :
    pr J hq D (fun ω ↦ ¬ Big M u D (z 0) (z Q) ω) ≤ Q * (η + ε) := by
  have hε : 0 ≤ ε := pr_nonneg.trans (hU 0 (zero_le))
  induction Q, hQ using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, one_mul]
    exact (h 0 one_pos).trans (le_add_of_nonneg_right hε)
  | succ Q hQ ih =>
    refine (pr_mono fun ω hω h' ↦ ?_).trans (pr_or_le.trans (add_le_add
      (ih (fun i hi ↦ hM i (by omega)) (fun i hi ↦ h i (by omega)) fun i hi ↦ hU i (by omega))
        (pr_or_le.trans (add_le_add (h Q (by omega)) (hU Q (by omega)))))) |>.trans_eq
          (by push_cast; ring)
    by_contra! h''
    exact h' (h''.1.trans (hJ.short hω) le_rfl huM (hM Q (by omega)) h''.2.2 h''.2.1)

/-- The point at the height `y` above the origin. -/
def up (y : ℕ) : Pt := ![0, y]

/-- **One direction improves the other.** -/
theorem Model.amplify (hJ : Model J a b c L R) {ν y : ℕ} {v : Pt} {ψ ε : ℝ} (huM : u ≤ M)
    (hMM : M ≤ M') (hMn : M' ≤ n) (hν : 1 ≤ ν) (hn : 1 ≤ n) (hv : n ≤ 2 * |v 0|) (hv₀ : |v 0| ≤ n)
    (hv₁ : |v 1| ≤ 2 * hgt n)
    (hψ : pr J hq (Dom n) (fun ω ↦ ¬ Big M u (Dom n) 0 v ω) ≤ ψ)
    (hU : ∀ (z : Pt) (D : Finset Pt), box z M' ⊆ D → pr J hq D (fun ω ↦ ¬ Uniq L z u M ω) ≤ ε)
    (hy : pr J hq (Om n) (fun ω ↦ ¬ Big M u (Om n) 0 (up y) ω) ≤ 1 / 2) {D : Finset Pt}
    (hD : ∀ x : Pt, |x 0| ≤ 8 * (ν * n) → -(10 * (ν * hgt n) + 4 * hgt n) ≤ x 1 →
      x 1 ≤ 10 * (ν * hgt n) + 4 * hgt n + y → x ∈ D) :
    pr J hq D (fun ω ↦ ¬ Big M u D 0 (up y) ω) ≤ (1 / 2) ^ ν + 10 * ν * (ψ + ε) := by
  have hh := le_hgt n
  have hνn : (n : ℤ) ≤ ν * n := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hν)
  let z (i : ℕ) : Pt := i • v
  let z' (i : ℕ) : Pt := i • v + up y
  have hz (i k) : z i k = i * v k := by simp [z]
  have hz₀ (i) : z' i 0 = i * v 0 := (add_zero _).trans (hz i 0)
  have hz₁ (i) : z' i 1 = i * v 1 + y := congrArg (· + (y : ℤ)) (hz i 1)
  have hi₀ {i : ℕ} (hi : i < 5 * ν) : |(i : ℤ) * v 0| ≤ 5 * (ν * n) := by
    rw [abs_mul, Nat.abs_cast, ← mul_assoc]
    exact mul_le_mul (by exact_mod_cast hi.le) hv₀ (abs_nonneg _) (by positivity)
  have hi₁ {i : ℕ} (hi : i < 5 * ν) : |(i : ℤ) * v 1| ≤ 10 * (ν * hgt n) := by
    rw [abs_mul, Nat.abs_cast]
    calc (i : ℤ) * |v 1| ≤ (5 * ν) * (2 * hgt n) :=
          mul_le_mul (by exact_mod_cast hi.le) hv₁ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hdom {i : ℕ} (hi : i < 5 * ν) {x : Pt} (hx : x ∈ Dom n) : x + z i ∈ D ∧ x + z' i ∈ D := by
    have h₀ := abs_le.mp (hi₀ hi)
    have h₁ := abs_le.mp (hi₁ hi)
    have h₂ := mem_rect.mp hx
    constructor
    · refine hD _ ?_ ?_ ?_ <;> rw [Pi.add_apply, hz]
      · rw [abs_le]
        omega
      · omega
      · omega
    · refine hD _ ?_ ?_ ?_ <;> rw [Pi.add_apply]
      · rw [hz₀, abs_le]
        omega
      · rw [hz₁]
        omega
      · rw [hz₁]
        omega
  have hOm : ∀ x ∈ Om n, x ∈ Dom n := fun x hx ↦ by
    have h₂ := mem_rect.mp hx
    rw [Dom, mem_rect]
    omega
  have hbox {i : ℕ} (hi : i < 5 * ν) : box (z i) M' ⊆ D ∧ box (z' i) M' ⊆ D := by
    have h₃ {w x : Pt} (hx : x ∈ box w M') : x + -w ∈ Dom n := by
      have h₀ := abs_le.mp (mem_box.mp hx 0)
      have h₁ := abs_le.mp (mem_box.mp hx 1)
      rw [Dom, mem_rect, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply]
      omega
    constructor <;> intro x hx
    · have := (hdom hi (h₃ hx)).1
      rwa [neg_add_cancel_right] at this
    · have := (hdom hi (h₃ hx)).2
      rwa [neg_add_cancel_right] at this
  let D' (i : ℕ) : Finset Pt := if i < ν then (Om n).map (shift (z (5 * i))) else ∅
  have hD' {i : ℕ} (hi : i < ν) : D' i = (Om n).map (shift (z (5 * i))) := ite_eq_left hi
  have hsub (i : ℕ) : D' i ⊆ D := by
    by_cases hi : i < ν
    · rw [hD' hi]
      intro x hx
      obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
      exact (hdom (by omega) (hOm x hx')).1
    · rw [show D' i = ∅ from ite_eq_right hi]
      exact empty_subset _
  have hdisj : ∀ i ∈ Finset.range ν, ∀ j ∈ Finset.range ν, i ≠ j → Disjoint (D' i) (D' j) := by
    intro i hi j hj hij
    rw [hD' (mem_range.mp hi), hD' (mem_range.mp hj), Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨x₁, h₁, rfl⟩ := mem_map.mp hx
    obtain ⟨x₂, h₂, h₃⟩ := mem_map.mp hx'
    have h₄ : x₂ 0 + z (5 * j) 0 = x₁ 0 + z (5 * i) 0 := congrFun h₃ 0
    rw [hz, hz] at h₄
    have h₅ := mem_Om.mp h₁
    have h₆ := mem_Om.mp h₂
    have h₇ : 5 * (((i : ℤ) - j) * v 0) = x₂ 0 - x₁ 0 := by
      push_cast at h₄
      linarith
    have h₈ : |v 0| ≤ |((i : ℤ) - j) * v 0| := by
      rw [abs_mul]
      refine le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs ?_)
      omega
    rcases abs_cases (((i : ℤ) - j) * v 0) with h₉ | h₉ <;> omega
  have hF : pr J hq D (fun ω ↦ ∀ i ∈ Finset.range ν, ¬ Big M u (D' i) (z (5 * i)) (z' (5 * i)) ω) ≤
      (1 / 2) ^ ν := by
    refine (pr_forall_not_le _ hsub hdisj fun i ↦ monotone_big).trans ?_
    refine (prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr pr_le_one) (g := fun _ ↦ 1 / 2)
      fun i hi ↦ ?_).trans_eq (by rw [prod_const, card_range])
    rw [← pr_not]
    refine le_trans ?_ hy
    have h := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ.inv (z (5 * i)) (z := 0)
      (z' := up y) (D₀ := Om n) (D := D' i) fun x hx ↦ by
        rw [hD' (mem_range.mp hi)]
        exact mem_map_of_mem _ hx
    rwa [zero_add, add_comm (up y)] at h
  have hstep {i : ℕ} (hi : i < 5 * ν) : pr J hq D (fun ω ↦
      (¬ Big M u D (z i) (z (i + 1)) ω ∨ ¬ Uniq L (z i) u M ω) ∨
        (¬ Big M u D (z' i) (z' (i + 1)) ω ∨ ¬ Uniq L (z' i) u M ω)) ≤ (ψ + ε) + (ψ + ε) := by
    refine pr_or_le.trans (add_le_add (pr_or_le.trans (add_le_add ?_ (hU _ _ (hbox hi).1)))
      (pr_or_le.trans (add_le_add ?_ (hU _ _ (hbox hi).2))))
    · refine le_trans ?_ hψ
      have h := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ.inv (z i) (z := 0) (z' := v)
        (D₀ := Dom n) (D := D) fun x hx ↦ (hdom hi hx).1
      rwa [zero_add, show v + z i = z (i + 1) from (succ_nsmul' v i).symm] at h
    · refine le_trans ?_ hψ
      have h := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ.inv (z' i) (z := 0) (z' := v)
        (D₀ := Dom n) (D := D) fun x hx ↦ (hdom hi hx).2
      rwa [zero_add, show v + z' i = z' (i + 1) by
        change v + (i • v + up y) = (i + 1) • v + up y
        rw [succ_nsmul', add_assoc]] at h
  refine (pr_mono fun ω hω h ↦ ?_).trans (pr_or_le.trans (add_le_add hF
    ((pr_exists_le (Finset.range (5 * ν)) _).trans ((sum_le_card_nsmul _ _ _ fun i hi ↦
      hstep (mem_range.mp hi)).trans_eq (by
        rw [card_range, nsmul_eq_mul]
        push_cast
        ring)))))
  by_contra! h'
  obtain ⟨⟨i, hi, hB⟩, h₁⟩ := h'
  have hi := mem_range.mp hi
  have h₂ := hB.mono (D' := D) (by exact_mod_cast hsub i) subset_rfl
  have hω' := hJ.short hω
  have h₃ : Big M u D (z' (5 * i)) (z 0) ω := h₂.symm.chain_down hω' huM
    (fun k hk ↦ by exact_mod_cast (box_mono hMM).trans (hbox (by omega)).1)
    (fun k hk ↦ (h₁ k (mem_range.mpr (by omega))).1.2)
    fun k hk ↦ (h₁ k (mem_range.mpr (by omega))).1.1
  have h₄ : Big M u D (z 0) (z' 0) ω := h₃.symm.chain_down hω' huM
    (fun k hk ↦ by exact_mod_cast (box_mono hMM).trans (hbox (by omega)).2)
    (fun k hk ↦ (h₁ k (mem_range.mpr (by omega))).2.2)
    fun k hk ↦ (h₁ k (mem_range.mpr (by omega))).2.1
  refine h ?_
  rwa [show z 0 = 0 from zero_nsmul v, show z' 0 = up y by
    change 0 • v + up y = up y
    rw [zero_nsmul, zero_add]] at h₄

/-- The amplification for sums of vertical distances. -/
theorem Model.amplify_sum (hJ : Model J a b c L R) {ν n₁ lam Q y : ℕ} {v : Pt} {ψ ε : ℝ}
    (huM : u ≤ M) (hMM : M ≤ M') (hMn : M' ≤ n) (hν : 1 ≤ ν) (hn : 1 ≤ n) (hv : n ≤ 2 * |v 0|)
    (hv₀ : |v 0| ≤ n) (hv₁ : |v 1| ≤ 2 * hgt n)
    (hψ : pr J hq (Dom n) (fun ω ↦ ¬ Big M u (Dom n) 0 v ω) ≤ ψ)
    (hU : ∀ (z : Pt) (D : Finset Pt), box z M' ⊆ D → pr J hq D (fun ω ↦ ¬ Uniq L z u M ω) ≤ ε)
    (hlam : ∀ y ≤ lam, pr J hq (Om n) (fun ω ↦ ¬ Big M u (Om n) 0 (up y) ω) ≤ 1 / 2)
    (hn₁ : 8 * (ν * n) ≤ n₁) (hQ : 1 ≤ Q) (hy : y ≤ Q * lam) (hy' : y ≤ n₁ ^ 3) :
    pr J hq (Om n₁) (fun ω ↦ ¬ Big M u (Om n₁) 0 (up y) ω) ≤
      Q * ((1 / 2) ^ ν + 10 * ν * (ψ + ε) + ε) := by
  have hh := le_hgt n
  have hνn : n ≤ ν * n := Nat.le_mul_of_pos_left _ hν
  have h₁ : hgt n₁ = 54 * (n₁ ^ 3 : ℕ) := by rw [hgt]; push_cast; ring
  have h₂ : 512 * (ν * n) ^ 3 ≤ n₁ ^ 3 :=
    (by ring : 512 * (ν * n) ^ 3 = (8 * (ν * n)) ^ 3).trans_le (Nat.pow_le_pow_left hn₁ 3)
  have h₃ : hgt n ≤ 54 * ((ν * n) ^ 3 : ℕ) := by
    rw [hgt]
    exact_mod_cast Nat.mul_le_mul_left 54 (Nat.pow_le_pow_left hνn 3)
  have h₄ : ν * hgt n ≤ 54 * ((ν * n) ^ 3 : ℕ) := by
    have h₅ : ν * n ^ 3 ≤ (ν * n) ^ 3 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) ν)
    rw [hgt, mul_left_comm]
    exact_mod_cast Nat.mul_le_mul_left 54 h₅
  let p (i : ℕ) : ℕ := min (i * lam) y
  have hp (i) : p i ≤ y := min_le_right _ _
  have hp' (i) : p i ≤ p (i + 1) ∧ p (i + 1) - p i ≤ lam := by
    have : (i + 1) * lam = i * lam + lam := by ring
    simp only [p]
    omega
  have hup {i : ℕ} {x : Pt} (h₅ : |x 0| ≤ 8 * (ν * n)) (h₆ : -(10 * (ν * hgt n) + 4 * hgt n) ≤ x 1)
      (h₇ : x 1 ≤ 10 * (ν * hgt n) + 4 * hgt n + (y - p i)) : x + up (p i) ∈ Om n₁ := by
    have h₈ : (x + up (p i)) 0 = x 0 := add_zero _
    have h₉ : (x + up (p i)) 1 = x 1 + p i := rfl
    have h₀ := hp i
    have h₅' := abs_le.mp h₅
    rw [mem_Om, h₈, h₉, h₁]
    omega
  have hz₀ : up (p 0) = 0 := by
    have : p 0 = 0 := by simp [p]
    rw [this]
    ext i
    fin_cases i <;> rfl
  have hzQ : up (p Q) = up y := congrArg up (min_eq_right hy)
  have key := hJ.not_big_chain_le (hq := hq) (D := Om n₁) (z := fun i ↦ up (p i)) huM
    (η := (1 / 2) ^ ν + 10 * ν * (ψ + ε)) (ε := ε) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      (fun i _ ↦ hU _ _ ?_) hQ
  · simp only [hz₀, hzQ] at key
    exact key
  · refine (box_mono (hMM.trans hMn)).trans fun x hx ↦ ?_
    have h₅ := abs_le.mp (mem_box.mp hx 0)
    have h₆ := abs_le.mp (mem_box.mp hx 1)
    have h₇ := hp i
    have h₈ : up (p i) 0 = 0 := rfl
    have h₉ : up (p i) 1 = p i := rfl
    rw [mem_Om, h₁]
    omega
  · let D₀ : Finset Pt := rect (-(8 * (ν * n))) (8 * (ν * n)) (-(10 * (ν * hgt n) + 4 * hgt n))
      (10 * (ν * hgt n) + 4 * hgt n + (p (i + 1) - p i : ℕ))
    have h₅ := hJ.amplify (hq := hq) (D := D₀) huM hMM hMn hν hn hv hv₀ hv₁ hψ hU
      (hlam _ (hp' i).2) fun x h₅ h₆ h₇ ↦ mem_rect.mpr ⟨(abs_le.mp h₅).1, (abs_le.mp h₅).2, h₆, h₇⟩
    refine le_trans ?_ h₅
    have h₆ := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ.inv (up (p i)) (z := 0)
      (z' := up (p (i + 1) - p i)) (D₀ := D₀) (D := Om n₁) fun x hx ↦ by
        obtain ⟨h₇, h₈, h₉, h₁₀⟩ := mem_rect.mp hx
        refine hup (abs_le.mpr ⟨h₇, h₈⟩) h₉ (h₁₀.trans ?_)
        have h₁₁ := hp (i + 1)
        have h₁₂ := (hp' i).1
        omega
    rwa [zero_add, show up (p (i + 1) - p i) + up (p i) = up (p (i + 1)) by
      have h₁₂ := (hp' i).1
      ext k
      fin_cases k
      · rfl
      · change ((p (i + 1) - p i : ℕ) : ℤ) + p i = p (i + 1)
        omega] at h₆
  · refine (box_mono hMn).trans fun x hx ↦ ?_
    have h₅ := abs_le.mp (mem_box.mp hx 0)
    have h₆ := abs_le.mp (mem_box.mp hx 1)
    have h₇ := hp i
    have h₈ : up (p i) 0 = 0 := rfl
    have h₉ : up (p i) 1 = p i := rfl
    rw [mem_Om, h₁]
    omega

end StatMech.FKDomain
