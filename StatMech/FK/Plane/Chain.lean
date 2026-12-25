module

public import StatMech.FK.Continuity.Scales
public import StatMech.FK.Plane.Tiles
public import StatMech.FK.Plane.Two

/-!
# Connections in boxes of polynomial size

A box of radius `54 n ^ 3` contains a connection between two boxes of radius `u` around points at a
distance `K` with `2 n ≤ K ≤ 4 n`, with probability close to one for large `u` and then large `n`
(`exists_connect`). The bound for two different clusters near one point is propagated to the
distance `K` by halving, as in the preprint of Wu and Yang.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
open StatMech.Network
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {F D : Finset Pt} {q : ℝ} {hq : 1 ≤ q} {L m : ℕ}
  {ω : Finset (Sym2 Pt)}

/-- A cluster in `D` with at least `m` points meets `S`. -/
def Rich (m : ℕ) (D : Finset Pt) (S : Set Pt) (ω : Finset (Sym2 Pt)) : Prop :=
  ∃ x ∈ S, x ∈ D ∧ Wide m D x ω

theorem pr_rich (S : Set Pt) : pr J hq D (Rich m D S) =
    chance (freeBox J q (zero_lt_one.trans_le hq) D)
      ((boxNet D).SomeLarge m {x | x.val ∈ S}) := by
  change chance _ (fun A ↦ Rich m D S (toPairs A)) = _
  refine congrArg (chance _) (funext fun A ↦ propext ?_)
  constructor
  · rintro ⟨x, hx, hxD, h⟩
    exact ⟨⟨x, hxD⟩, hx, large_iff.mpr h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, x.property, large_iff.mp h⟩

/-- **Halving.** If a cluster with many points is likely to meet `S`, then two different clusters at
`P` and `Q` give two different clusters at `P` and `S` or at `S` and `Q`. -/
theorem pr_split_le (hq₂ : q < 2) (hm : 0 < m) {P Q S : Set Pt}
    (h : pr J hq D (fun ω ↦ ¬ Rich m D S ω) ^ (((2 - q) / 500) ^ 2) ≤ 1 / 5) :
    pr J hq D (Split m D P Q) ≤
      5 / 4 * (pr J hq D (Split m D P S) + pr J hq D (Split m D S Q)) := by
  have h₁ := chance_twoLarge_le (G := boxNet D) (v := fun e ↦ Real.exp (J e) - 1)
    (fun e ↦ act_nonneg J e) hq hq₂ hm {x | x.val ∈ P} {x | x.val ∈ Q} {x | x.val ∈ S}
  rw [pr_not, pr_rich] at h
  rw [pr_split, pr_split, pr_split]
  have h₂ := mul_le_mul_of_nonneg_left h (chance_nonneg
    (freeBox J q (zero_lt_one.trans_le hq) D)
      ((boxNet D).TwoLarge (fun _ ↦ 1) m {x | x.val ∈ P} {x | x.val ∈ Q}))
  have h₃ := h₁.trans (add_le_add_left h₂ _)
  change chance (freeBox J q (zero_lt_one.trans_le hq) D) _ ≤ _ +
    (chance (freeBox J q (zero_lt_one.trans_le hq) D) _ +
      chance (freeBox J q (zero_lt_one.trans_le hq) D) _) at h₃
  linarith

/-- **A chain of sets.** -/
theorem pr_split_chain (hq₂ : q < 2) (hm : 0 < m) {A : ℕ → Set Pt} {I : ℕ}
    (hA : ∀ i ≤ I, pr J hq D (fun ω ↦ ¬ Rich m D (A i) ω) ^ (((2 - q) / 500) ^ 2) ≤ 1 / 5)
    (j : ℕ) : ∀ s, s + 2 ^ j ≤ I → pr J hq D (Split m D (A s) (A (s + 2 ^ j))) ≤
      (5 / 4) ^ j * ∑ i ∈ range (2 ^ j), pr J hq D (Split m D (A (s + i)) (A (s + i + 1))) := by
  induction j with
  | zero =>
    intro s _
    simp
  | succ j ih =>
    intro s hs
    have h₀ : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    have hpos := Nat.two_pow_pos j
    rw [h₀] at hs ⊢
    have h₁ := ih s (by omega)
    have h₂ := ih (s + 2 ^ j) (by omega)
    have h₃ := pr_split_le (J := J) (hq := hq) (D := D) hq₂ hm (P := A s)
      (Q := A (s + (2 ^ j + 2 ^ j))) (hA (s + 2 ^ j) (by omega))
    rw [sum_range_add, pow_succ]
    rw [← add_assoc] at h₃ ⊢
    simp only [← add_assoc]
    refine h₃.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)).trans_eq ?_)
    ring

theorem across_add (z : Pt) (i j : ℕ) : z + across (i + j) = z + across i + across j := by
  rw [add_assoc]
  congr 1
  ext k
  fin_cases k
  · change ((i + j : ℕ) : ℤ) = (i : ℤ) + j
    push_cast
    rfl
  · rfl

theorem across_bounds (i : ℕ) (k : Fin 2) : 0 ≤ across i k ∧ across i k ≤ i := by
  fin_cases k
  · exact ⟨Int.natCast_nonneg i, le_rfl⟩
  · exact ⟨le_rfl, Int.natCast_nonneg i⟩

theorem across_one (k : Fin 2) : 0 ≤ across 1 k ∧ across 1 k ≤ 1 := across_bounds 1 k

theorem across_zero : across 0 = 0 := by
  ext k
  fin_cases k <;> rfl

theorem shift_mem_box {N : ℕ} {z a : Pt} (hz : z ∈ box 0 (18 * N)) (ha : a ∈ box 0 (2 * (18 * N))) :
    a + -z ∈ box 0 (54 * N) := mem_box.mpr fun i ↦ by
  have h₁ := abs_le.mp (mem_box.mp hz i)
  have h₂ := abs_le.mp (mem_box.mp ha i)
  rw [Pi.zero_apply] at h₁ h₂ ⊢
  rw [Pi.add_apply, Pi.neg_apply, abs_le]
  push_cast at h₁ h₂ ⊢
  omega

theorem split_num_le {j K m N L C n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hK : K = 2 ^ j) (hK₁ : K ≤ 4 * n)
    (hN : N = n ^ 3) (hm₂ : N ≤ 2 * L * m) (hm₀ : 0 < m)
    (hj : (25 / 32 : ℝ) ^ j * (2048 * L * C ^ 2) ≤ (δ / 3) ^ 2) :
    (5 / 2) ^ j * (4 * C) / √m ≤ δ / 3 := by
  have hm₃ : (0 : ℝ) < √m := Real.sqrt_pos.mpr (by exact_mod_cast hm₀)
  rw [div_le_iff₀ hm₃, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    mul_pow (δ / 3), Real.sq_sqrt (Nat.cast_nonneg m)]
  have h₁ : (8 : ℝ) ^ j ≤ 128 * L * m := by
    have h₂ : 8 ^ j ≤ 128 * L * m := by
      calc 8 ^ j = K ^ 3 := by rw [hK, ← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (4 * n) ^ 3 := Nat.pow_le_pow_left hK₁ 3
        _ = 64 * N := by rw [hN]; ring
        _ ≤ 64 * (2 * L * m) := Nat.mul_le_mul_left 64 hm₂
        _ = 128 * L * m := by ring
    exact_mod_cast h₂
  calc ((5 / 2 : ℝ) ^ j * (4 * (C : ℝ))) ^ 2
      = (25 / 32) ^ j * 8 ^ j * (16 * (C : ℝ) ^ 2) := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
        norm_num
        ring
    _ ≤ (25 / 32) ^ j * (128 * (L : ℝ) * m) * (16 * (C : ℝ) ^ 2) := by gcongr
    _ = (25 / 32) ^ j * (2048 * (L : ℝ) * (C : ℝ) ^ 2) * m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg m)

theorem add_across_mem {z : Pt} {A B i : ℕ} (hz : z ∈ box 0 A) (h : A + i ≤ B) :
    z + across i ∈ box 0 B := mem_box.mpr fun k ↦ by
  have h₂ := abs_le.mp (mem_box.mp hz k)
  have h₃ := across_bounds i k
  rw [Pi.zero_apply] at h₂ ⊢
  rw [Pi.add_apply, abs_le]
  omega

theorem box_subset {z : Pt} {A B : ℕ} (hz : z ∈ box 0 A) : box z B ⊆ box 0 (A + B) := fun a ha ↦
  mem_box.mpr fun k ↦ by
    have h₁ := abs_le.mp (mem_box.mp hz k)
    have h₂ := abs_le.mp (mem_box.mp ha k)
    rw [Pi.zero_apply] at h₁ ⊢
    rw [abs_le]
    push_cast
    omega

theorem box_across_subset (z : Pt) (i u : ℕ) :
    box (z + across (i + 1)) u ⊆ box (z + across i) (u + 1) := fun x hx ↦ mem_box.mpr fun k ↦ by
  have h₂ := abs_le.mp (mem_box.mp hx k)
  have h₃ := across_one k
  rw [across_add, Pi.add_apply] at h₂
  rw [abs_le]
  push_cast
  omega

/-- Two different clusters at the ends of a horizontal segment. -/
theorem pr_split_across_le (hq₂ : q < 2) {K u j : ℕ} (hm₀ : 0 < m) (hK : K = 2 ^ j) {z : Pt}
    (hA : ∀ i ≤ K, pr J hq D (fun ω ↦ ¬ Rich m D (box (z + across i) u) ω) ^
      (((2 - q) / 500) ^ 2) ≤ 1 / 5) :
    pr J hq D (Split m D (box z u) (box (z + across K) u)) ≤ (5 / 4) ^ j * ∑ i ∈ range K,
      pr J hq D (Split m D (box (z + across i) (u + 1)) (box (z + across i) (u + 1))) := by
  have h₁ := pr_split_chain (J := J) (hq := hq) (D := D) hq₂ hm₀
    (A := fun i ↦ box (z + across i) u) (I := K) hA j 0 (by omega)
  rw [zero_add, ← hK] at h₁
  simp only [zero_add, across_zero, add_zero] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ pr_mono fun ω _ h ↦
    h.mono (coe_subset.mpr (box_mono (by omega))) (coe_subset.mpr (box_across_subset z i u)))
      (by positivity))

/-- For some translate the two clusters are equal with high probability. -/
theorem exists_translate (hq₂ : q < 2) {T K C u j : ℕ} (hm₀ : 0 < m) (hK : K = 2 ^ j)
    (hKC : K + C ≤ T) (hC : ∀ Z : Finset Pt, (∀ z ∈ Z, box z C ⊆ box 0 (2 * T)) →
      ∑ z ∈ Z, pr J hq (box 0 (2 * T)) (Split m (box 0 (2 * T)) (box z (u + 1))
        (box z (u + 1))) ≤ C * #(box 0 (2 * T)) / √m)
    (hA : ∀ z ∈ box 0 (T + K), pr J hq (box 0 (2 * T))
      (fun ω ↦ ¬ Rich m (box 0 (2 * T)) (box z u) ω) ^ (((2 - q) / 500) ^ 2) ≤ 1 / 5) :
    ∃ z ∈ box 0 T, pr J hq (box 0 (2 * T)) (Split m (box 0 (2 * T)) (box z u)
      (box (z + across K) u)) ≤ (5 / 2) ^ j * (4 * C) / √m := by
  have hΛ : (#(box 0 (2 * T)) : ℝ) ≤ 4 * #(box 0 T) := by
    rw [card_box, card_box]
    have h₁ : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    push_cast
    nlinarith
  have hbox : ∀ z ∈ box 0 T, ∀ i < K, box (z + across i) C ⊆ box 0 (2 * T) := fun z hz i hi ↦
    (box_subset (add_across_mem hz le_rfl)).trans (box_mono (by omega))
  have hA' : ∀ z ∈ box 0 T, ∀ i ≤ K, pr J hq (box 0 (2 * T)) (fun ω ↦
      ¬ Rich m (box 0 (2 * T)) (box (z + across i) u) ω) ^ (((2 - q) / 500) ^ 2) ≤ 1 / 5 :=
    fun z hz i hi ↦ hA _ (add_across_mem hz (by omega))
  have h₀ : (box 0 T).Nonempty := ⟨0, mem_box.mpr fun i ↦ by simp⟩
  clear hA
  generalize box 0 (2 * T) = Λ at *
  generalize box 0 T = Z at *
  let g (z : Pt) : ℝ := pr J hq Λ (Split m Λ (box z (u + 1)) (box z (u + 1)))
  have hsum : ∀ i ∈ range K, ∑ z ∈ Z, g (z + across i) ≤ C * #Λ / √m := by
    intro i hi
    have h₁ := hC (Z.map (shift (across i))) fun z hz ↦ ?_
    · rwa [sum_map] at h₁
    · obtain ⟨z, hz', rfl⟩ := mem_map.mp hz
      exact hbox z hz' i (mem_range.mp hi)
  refine exists_le_of_sum_le h₀ ?_
  calc ∑ z ∈ Z, pr J hq Λ (Split m Λ (box z u) (box (z + across K) u))
      ≤ ∑ z ∈ Z, (5 / 4) ^ j * ∑ i ∈ range K, g (z + across i) :=
        sum_le_sum fun z hz ↦ pr_split_across_le hq₂ hm₀ hK (hA' z hz)
    _ = (5 / 4) ^ j * ∑ i ∈ range K, ∑ z ∈ Z, g (z + across i) := by rw [← mul_sum, sum_comm]
    _ ≤ (5 / 4) ^ j * ∑ _i ∈ range K, C * #Λ / √m :=
        mul_le_mul_of_nonneg_left (sum_le_sum hsum) (by positivity)
    _ = (5 / 4) ^ j * 2 ^ j * (C * #Λ / √m) := by
        rw [sum_const, card_range, nsmul_eq_mul, hK]
        push_cast
        ring
    _ ≤ (5 / 4) ^ j * 2 ^ j * (C * (4 * #Z) / √m) := by gcongr
    _ = #Z * ((5 / 2) ^ j * (4 * C) / √m) := by
        rw [← mul_pow]
        norm_num
        ring
    _ = ∑ _z ∈ Z, (5 / 2) ^ j * (4 * C) / √m := by rw [sum_const, nsmul_eq_mul]

/-- **Connections in boxes of polynomial size.** -/
theorem exists_connect (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hL₁ : 1 ≤ L)
    (hq₂ : q < 2) (h : 0 < wiredTheta J q (zero_lt_one.trans_le hq) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀, ∀ u ≥ u₀, ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, 2 * n ≤ K ∧
      pr J hq (box 0 (54 * n ^ 3)) (fun ω ↦ ¬ Meet (box 0 (54 * n ^ 3)) (box 0 u)
        (box (across K) u) ω) ≤ δ := by
  set κ := ((2 - q) / 500) ^ 2
  have hκ : 0 < κ := pow_pos (by linarith) 2
  set η := min (δ / 3) ((1 / 5) ^ κ⁻¹) with hη
  have hη₀ : 0 < η := by positivity
  have hη₁ : η ^ κ ≤ 1 / 5 := (Real.rpow_le_rpow hη₀.le (min_le_right _ _) hκ.le).trans_eq
    (Real.rpow_inv_rpow (by norm_num) hκ.ne')
  obtain ⟨u₀, r, harm⟩ := exists_free_arm hF hL hq hq₂ h hη₀
  refine ⟨u₀, fun u hu ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_sum_split_le hF hconn hq (u + 1)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, (25 / 32 : ℝ) ^ j * (2048 * L * C ^ 2) ≤ (δ / 3) ^ 2 := by
    have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 25 / 32)
      (by norm_num)).mul_const (2048 * L * C ^ 2 : ℝ)
    rw [zero_mul] at h₁
    exact eventually_atTop.mp (h₁.eventually_le_const (by positivity))
  filter_upwards [eventually_ge_atTop (C + u + r + 2 * L + 2 ^ j₀ + 1)] with n hn
  have hpos := Nat.two_pow_pos j₀
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 3 := ⟨_, rfl⟩
  have hnN : n ≤ N := hN ▸ Nat.le_self_pow (by norm_num) n
  set j := Nat.log 2 (4 * n)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ j := ⟨_, rfl⟩
  have hK₁ : K ≤ 4 * n := hK ▸ Nat.pow_log_le_self 2 (by omega)
  have hK₂ : 2 * n < K := by
    have h₁ : 4 * n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two (4 * n)
    rw [pow_succ, ← hK] at h₁
    omega
  have hj : j₀ ≤ j := (Nat.pow_le_pow_iff_right one_lt_two).mp (by omega)
  -- The number of points of a cluster that joins a small box to the boundary.
  set m := N / L
  have hm₁ : m * L ≤ N := Nat.div_mul_le_self N L
  have hm₂ : N ≤ 2 * L * m := by
    have h₁ : N < m * L + L := by
      have := Nat.lt_div_mul_add (a := N) (b := L) (by omega)
      exact this
    have h₂ : 2 * L * m = 2 * (m * L) := by ring
    omega
  have hm₀ : 0 < m := Nat.div_pos (by omega) (by omega)
  refine ⟨K, hK₂.le, ?_⟩
  rw [← hN]
  set Λ := box 0 (2 * (18 * N))
  have hrich {z : Pt} (hz : z ∈ box 0 (22 * N)) :
      pr J hq Λ (fun ω ↦ ¬ Rich m Λ (box z u) ω) ≤ η := by
    have hz₀ (i) : |z i| ≤ 22 * N := by
      have h₁ := mem_box.mp hz i
      rw [Pi.zero_apply, sub_zero] at h₁
      exact_mod_cast h₁
    have hzu : box z (u + r) ⊆ Λ := fun a ha ↦ mem_box.mpr fun i ↦ by
      have h₁ := abs_le.mp (hz₀ i)
      have h₂ := abs_le.mp (mem_box.mp ha i)
      rw [Pi.zero_apply, sub_zero, abs_le]
      push_cast at h₂ ⊢
      omega
    refine (pr_mono fun ω hω h₁ h₂ ↦ h₁ ?_).trans (harm u hu z Λ hzu)
    obtain ⟨x, hx, y, ⟨hy, hy'⟩, hxy⟩ := h₂
    have hxΛ : x ∈ Λ := hzu (box_mono (by omega) hx)
    refine ⟨x, hx, hxΛ, ?_⟩
    obtain ⟨a, ha, haΛ⟩ := not_subset.mp hy'
    obtain ⟨i, hi⟩ : ∃ i, ((2 * (18 * N) : ℕ) : ℤ) < |a i - (0 : Pt) i| := by
      by_contra! h₃
      exact haΛ (mem_box.mpr h₃)
    refine wide_of_conn (fun a b hab ↦ hL a b (hω _ hab).2) hL₁ hxy hxΛ (i := i) ?_
    have h₃ := mem_box.mp ha i
    have h₄ := mem_box.mp hx i
    have h₅ := hz₀ i
    have h₆ : (m * L : ℤ) ≤ N := by exact_mod_cast hm₁
    rw [Pi.zero_apply, sub_zero] at hi
    push_cast at hi
    rcases abs_cases (a i) with h₇ | h₇ <;> rcases abs_cases (y i - x i) with h₈ | h₈ <;>
      rw [abs_le] at h₃ h₄ h₅ <;> omega
  -- A translate for which the two clusters are equal with high probability.
  obtain ⟨z, hz, hsplit⟩ : ∃ z ∈ box 0 (18 * N),
      pr J hq Λ (Split m Λ (box z u) (box (z + across K) u)) ≤ δ / 3 := by
    obtain ⟨z, hz, h₁⟩ := exists_translate (J := J) (hq := hq) hq₂ hm₀ hK
      (by omega : K + C ≤ 18 * N) (fun Z hZ ↦ hC Λ Z hZ m hm₀) fun z hz ↦
        (Real.rpow_le_rpow pr_nonneg (hrich (box_mono (by omega) hz)) hκ.le).trans hη₁
    exact ⟨z, hz, h₁.trans (split_num_le hδ.le hK hK₁ hN hm₂ hm₀ (hj₀ j hj))⟩
  have h₁ : pr J hq Λ (fun ω ↦ ¬ Meet Λ (box z u) (box (z + across K) u) ω) ≤ δ := by
    have hz₁ : z ∈ box 0 (22 * N) := box_mono (by omega) hz
    have hz₂ : z + across K ∈ box 0 (22 * N) := mem_box.mpr fun k ↦ by
      have h₂ := abs_le.mp (mem_box.mp hz k)
      have h₃ := across_bounds K k
      rw [Pi.zero_apply] at h₂ ⊢
      rw [Pi.add_apply, abs_le]
      push_cast at h₂ ⊢
      omega
    have h₂ : η ≤ δ / 3 := min_le_left _ _
    refine (pr_mono fun ω _ h₃ ↦ ?_).trans (pr_or_le.trans (add_le_add (hrich hz₁)
      (pr_or_le.trans (add_le_add (hrich hz₂) hsplit)))) |>.trans (by linarith)
    by_contra! h₄
    obtain ⟨⟨x, hx, hxΛ, hx'⟩, ⟨y, hy, hyΛ, hy'⟩, h₅⟩ := h₄
    refine h₅ ⟨x, hx, y, hy, hxΛ, hyΛ, hx', hy', fun h₆ ↦ h₃ ⟨x, hx, y, hy, h₆⟩⟩
  refine le_trans ?_ h₁
  rw [pr_not, pr_not]
  refine sub_le_sub_left (pr_shift_le hF.inv (-z) (fun a ha ↦ ?_) monotone_meet fun ω h ↦
    h.shift (fun a ha ↦ ?_) (fun a ha ↦ ?_) fun a ha ↦ ?_) 1
  · exact shift_mem_box hz ha
  · exact mem_coe.mpr (shift_mem_box hz ha)
  · have h₂ := add_mem_box (w := -z) (mem_coe.mp ha)
    rwa [add_neg_cancel] at h₂
  · have h₂ := add_mem_box (w := -z) (mem_coe.mp ha)
    rwa [add_right_comm, add_neg_cancel, zero_add] at h₂

end StatMech.FKDomain
