module

public import StatMech.Potts.Cubic.Sparse.Defs
public import StatMech.Potts.Cubic.Sparse.Row
public import StatMech.Potts.Cubic.Main

/-!
# From sparse families to the discontinuity

A layout of radii and gaps gives a union bound over families of separated leaves on large
periodic cubes. If the number of families per site is beaten by the pinning bound, free
connections decay wherever the order parameter is at most `1 / 1000`, at every coupling. The jump
and the corner of the pressure then follow as in `StatMech.Potts.Cubic.Main`.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic.Sparse

variable {d n q : ℕ} [NeZero q] {β : ℝ} {R D : ℕ → ℕ}

/-- All sites of a family are linked to the origin. -/
def Meets {N : ℕ} [NeZero N] {k : ℕ} (s : Fin (2 ^ k) → Fin n → Torus d N)
    (A : Finset (Fin d × Torus d N)) : Prop :=
  ∀ a i, (torusNet d N).Linked A 0 (s a i)

/-- A crossing contains one of the counted families, all of whose sites are linked to the
origin. -/
theorem torusArm_le_sum {N : ℕ} [NeZero N] (h0 : n ≤ R 0) (hR : ∀ j, 2 * R j + D j ≤ R (j + 1))
    (k : ℕ) : torusArm d N q β (R k) ≤
      ∑ s ∈ families n R k (0 : Torus d N) with
        (∀ a, Function.Injective (s a)) ∧ Apart D s, q * pinned q β (sites s) := by
  set S := (families n R k (0 : Torus d N)).filter fun s ↦
    (∀ a, Function.Injective (s a)) ∧ Apart D s
  have hunion : torusArm d N q β (R k) ≤
      ∑ s ∈ S, (torusLaw d N q β).expect (fun A ↦ if Meets s A then (1 : ℝ) else 0) := by
    unfold torusArm
    simp_rw [Weight.expect_prob]
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left ?_ (Weight.prob_nonneg _ A)
    have hnn (s) (_ : s ∈ S) : 0 ≤ if Meets s A then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    split_ifs with hA
    · obtain ⟨s, hs, hinj, hsep, hlink⟩ := exists_family h0 hR hA
      have hsS : s ∈ S := mem_filter.mpr ⟨hs, hinj, hsep⟩
      exact (ite_eq_left (c := Meets s A) hlink).symm.le.trans (single_le_sum hnn hsS)
    · exact sum_nonneg hnn
  refine hunion.trans (sum_le_sum fun s _ ↦ ?_)
  refine linked_le_pin (torusNet d N) (sites s) (fun _ ↦ act_nonneg β)
    (Nat.cast_pos.mpr (NeZero.pos q)) 0 (Meets s) fun A hA x hx ↦ ?_
  obtain ⟨⟨a, i⟩, -, rfl⟩ := mem_image.mp hx
  exact hA a i

/-- **Crossing estimate.** At every positive coupling with small order, crossings of suitable
large periodic cubes are rare as soon as the count per site is below the pinning rate. -/
theorem torusArm_frequently_le (hd : 0 < d) (hn : 2 ≤ n) (h0 : n ≤ R 0)
    (hR : ∀ j, 2 * R j + D j ≤ R (j + 1)) (hD : ∀ j, 0 < D j) {g H : ℝ} (hg : 1 ≤ g)
    (hgreen : ∀ (N : ℕ) [NeZero N] (K k : ℕ) (s : Fin (2 ^ k) → Fin n → Torus d N), 2 ∣ N →
      3 ≤ N → 2 * K < N → (∀ a, Function.Injective (s a)) → Apart D s →
        green K (Energy.ind (sites s)) ≤ g * #(sites s))
    (hcount : ∀ k, (familyCount d (2 * d * (2 * d - 1) ^ (n - 2)) R k : ℝ) ≤
      Real.exp (H * (n * 2 ^ k)))
    (hrate : H + 0.01 ≤ 0.9979 / g * Real.log q) (hβ : 0 < β) (ho : order d q β ≤ 1 / 1000)
    (k : ℕ) : ∃ᶠ N : ℕ in atTop, ∃ h : NeZero N,
      @torusArm d N h q _ β (R k) ≤ q * Real.exp (-(0.005 * n) * 2 ^ k) := by
  have hJ0 : 0 < 2 * d * β := by positivity
  obtain ⟨l, hl⟩ : ∃ l, wiredArm d q β l < 0.001005 :=
    exists_lt_of_ciInf_lt (lt_of_le_of_lt ho (by norm_num))
  have hl0 : 0 < l := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [h, Main.wiredArm_zero hd] at hl
    norm_num at hl
  set θ := wiredArm d q β l
  have hθ0 : 0 ≤ θ := Main.wiredArm_nonneg l
  set κ : ℝ := min 1 (0.005 / (4 * (2 * d * β))) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκJ : 4 * κ * (2 * d * β) ≤ 0.005 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (0.005 / (4 * (2 * d * β))))
      (show 0 ≤ 4 * (2 * d * β) by positivity)
    rw [div_mul_cancel₀ _ (by positivity), ← hκdef] at this
    linarith
  obtain ⟨m, hm1, hm2⟩ : ∃ m, ret d m * (n * 2 ^ k) ≤ κ ∧
      (2 * l : ℝ) ^ d * ((1 + κ) / κ * (2 * d * β * (ret d m * (n * 2 ^ k)))) ≤ κ := by
    have h := (ret_tendsto hd).mul_const ((n : ℝ) * 2 ^ k)
    have h' := ((h.const_mul (2 * d * β)).const_mul ((1 + κ) / κ)).const_mul ((2 * l : ℝ) ^ d)
    simp only [zero_mul, mul_zero] at h h'
    exact ((h.eventually_le_const hκ0).and (h'.eventually_le_const hκ0)).exists
  rw [frequently_atTop]
  intro N₀
  set N := 2 * l * (N₀ + 4 * m + 60) with hNdef
  have hNle : N₀ + 4 * m + 60 ≤ N := Nat.le_mul_of_pos_left _ (by omega)
  have hN4 : 4 * l ≤ N := by rw [hNdef]; nlinarith
  have : NeZero N := ⟨by omega⟩
  have hdvd : 2 * l ∣ N := Dvd.intro _ rfl
  refine ⟨N, by omega, inferInstance, (torusArm_le_sum h0 hR k).trans ?_⟩
  set B := Real.exp (-(H + 0.005) * (n * 2 ^ k)) with hB
  have hterm (s : Fin (2 ^ k) → Fin n → Torus d N) (hs : ∀ a, Function.Injective (s a))
      (hsep : Apart D s) : pinned q β (sites s) ≤ B := by
    have hcard : (#(sites s) : ℝ) = n * 2 ^ k := by rw [card_sites hs hD hsep]; push_cast; rfl
    have hspread (x : Torus d N) : avg^[2 * m + 1] (Energy.ind (sites s)) x ≤
        ret d m * (n * 2 ^ k) := by
      have h := Main.iterate_le hd (show 2 * (2 * m + 1) < N by omega)
        (ind_nonneg (sites s)) x
      rwa [show (2 * m + 1) / 2 = m by omega, sum_ind, hcard] at h
    refine (pinned_le (sites s) hl0 hdvd hN4 hd hβ hκ0 hκ1 hm1 hg (2 * m)
      (hgreen N (2 * m) k s ((dvd_mul_right 2 l).trans hdvd) (by omega) (by omega) hs hsep)
      hspread hm2 hθ0 (Main.wiredArm_le_one l)).trans (Real.exp_le_exp.mpr ?_)
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hsq : 0.9979 / g * Real.log q ≤ (1 - θ) ^ 2 / g * Real.log q := by
      have : (0.9979 : ℝ) ≤ (1 - θ) ^ 2 := by nlinarith
      gcongr
    linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc _ ≤ ∑ s ∈ families n R k (0 : Torus d N) with
        (∀ a, Function.Injective (s a)) ∧ Apart D s, q * B := sum_le_sum fun s hs ↦
          mul_le_mul_of_nonneg_left (hterm s (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2) hq0
    _ ≤ Real.exp (H * (n * 2 ^ k)) * (q * B) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans (Nat.cast_le.mpr ((card_filter_le _ _).trans ?_)) (hcount k)
        have hc := card_families (N := N) hd R (n - 2) k 0
        rwa [Nat.sub_add_cancel hn] at hc
    _ = _ := by
        rw [mul_left_comm, hB, ← Real.exp_add]
        congr 2
        ring

/-- The crossing estimate for free cubes. -/
theorem freeArm_le (hβ : 0 < β) {c : ℝ} {r : ℕ}
    (h : ∃ᶠ N : ℕ in atTop, ∃ h : NeZero N, @torusArm d N h q _ β r ≤ c) (l : ℕ) :
    freeArm d q β l r ≤ c := by
  obtain ⟨N, ⟨h, hN⟩, hl⟩ := (h.and_eventually (eventually_gt_atTop (2 * l + 2))).exists
  exact (@freeArm_le_torus d N h q _ β l _ hl hβ.le).trans hN

/-- Interpolate a bound at radii of order `(2 ^ k) ^ m` to every distance. -/
theorem decay_of_radii {m C₀ : ℕ} (hm : 0 < m) (hC₀ : 0 < C₀) (hR : ∀ k, R k ≤ C₀ * (2 ^ k) ^ m)
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ l k, freeArm d q β l (R k) ≤ q * Real.exp (-κ * 2 ^ k)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ l r : ℕ,
      freeArm d q β l r ≤ C * Real.exp (-c * (r : ℝ) ^ (1 / m : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  have hC : (0 : ℝ) < C₀ := by exact_mod_cast hC₀
  set b : ℝ := ((C₀ : ℝ) ^ (1 / m : ℝ))⁻¹ with hb
  have hb0 : 0 < b := inv_pos.mpr (Real.rpow_pos_of_pos hC _)
  refine ⟨q * Real.exp (κ / 2), κ * b / 2, by positivity, fun l r ↦ ?_⟩
  set X : ℝ := b * (r : ℝ) ^ (1 / m : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXm : X ^ m = r / C₀ := by
    rw [hX, hb, mul_pow, inv_pow, ← Real.rpow_mul_natCast hC.le,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg r), one_div_mul_cancel (by positivity),
      Real.rpow_one, Real.rpow_one]
    ring
  rw [mul_assoc, ← Real.exp_add,
    show κ / 2 + -(κ * b / 2) * (r : ℝ) ^ (1 / m : ℝ) = κ / 2 - κ * X / 2 by rw [hX]; ring]
  rcases lt_or_ge X 1 with h1 | h1
  · refine (Main.freeArm_le_one l r).trans ?_
    have h2 : 1 ≤ Real.exp (κ / 2 - κ * X / 2) := Real.one_le_exp (by nlinarith)
    nlinarith
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h1 (show (1 : ℝ) < 2 by norm_num)
    have hle : R k ≤ r := by
      refine (hR k).trans ?_
      have h2 : ((2 : ℝ) ^ k) ^ m ≤ r / C₀ := hXm ▸ pow_le_pow_left₀ (by positivity) hk1 m
      rw [le_div_iff₀' hC] at h2
      exact_mod_cast h2
    refine (Main.freeArm_antitone l hle).trans ((h l k).trans ?_)
    gcongr
    rw [pow_succ] at hk2
    nlinarith

theorem freeDecay_of_radii {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ l k, freeArm d q β l (R k) ≤ q * Real.exp (-κ * 2 ^ k)) : FreeDecay d q β := by
  intro ε hε
  have h1 : Tendsto (fun k : ℕ ↦ (q : ℝ) * Real.exp (-κ * 2 ^ k)) atTop (𝓝 (q * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop_of_neg
      (neg_neg_of_pos hκ)
  rw [mul_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually_le_const hε).exists
  exact ⟨R k, fun l ↦ (h l k).trans hk⟩

/-- **From decay at small order to the discontinuity.** The argument of `discontinuous`, without
a restriction on the coupling. -/
theorem stretched_of_radii (hd : 2 ≤ d) {m C₀ : ℕ} (hm : 0 < m) (hC₀ : 0 < C₀)
    (hR : ∀ k, R k ≤ C₀ * (2 ^ k) ^ m) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ β, 0 < β → order d q β ≤ 1 / 1000 →
      ∀ l k, freeArm d q β l (R k) ≤ q * Real.exp (-κ * 2 ^ k)) :
    StretchedDiscontinuous d q (1 / m) := by
  have hT := threshold_pos hd q
  have hthr (l k) : freeArm d q (threshold d q) l (R k) ≤ q * Real.exp (-κ * 2 ^ k) := by
    refine le_of_tendsto (((freeArm_continuous d q l _).tendsto _).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (threshold d q)))) ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with β hβ
    refine h β hβ.1 ?_ l k
    rw [Main.order_eq_zero_of_lt hβ.1.le hβ.2]
    norm_num
  have hjump : 1 / 1000 ≤ order d q (threshold d q) := by
    by_contra! hlt
    obtain ⟨β₁, hβ₁, ho₁⟩ := order_right d q hlt
    obtain ⟨γ, ⟨hγ, hγ₁⟩, hzero⟩ := exists_order_eq_zero hd q hT hβ₁
    have hoγ : order d q γ ≤ 1 / 1000 := (order_mono d q hγ₁.le).trans ho₁.le
    exact (order_pos_of_threshold_lt hd hγ).ne'
      (hzero (freeDecay_of_radii hκ (h γ (hT.trans hγ) hoγ)))
  exact {
    onset := hT
    jump := hjump
    decay := decay_of_radii hm hC₀ hR hκ hthr
    volume := fun β hβ ↦ boxPressure_tendsto (by omega) hβ
    latent := latent_of_order hd hT (freeDecay_of_radii hκ hthr)
      (lt_of_lt_of_le (by norm_num) hjump) }

end StatMech.Cubic.Sparse
