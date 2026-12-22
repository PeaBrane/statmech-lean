module

public import StatMech.Potts.Cubic.Torus
public import StatMech.Finite.Probability
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
public import StatMech.Potts.Cubic.Walk
public import StatMech.Potts.Cubic.Tilt
public import StatMech.Potts.Cubic.Tree
public import StatMech.Potts.Cubic.Critical
public import StatMech.Potts.Cubic.Energy
public import StatMech.Potts.Cubic.Shortcut
public import StatMech.Potts.Cubic.Rate
public import StatMech.Potts.Cubic.Volume

/-!
# Discontinuity of the Potts transition in high dimension

For `d ≥ 100` and `q ≥ 3` colors the nearest-neighbour Potts model on the cubic lattice has a
discontinuous transition. The crossing estimate on the torus combines the leaf count, the leaf
probability, the tilted moment bound and the energy bound. The conclusion for the order
parameter, the free connections and the pressure follows by passing from the torus to cubes.
-/
@[expose] public section
noncomputable section
open Classical Filter Finset Topology
namespace StatMech.Cubic

variable {d N : ℕ} [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

namespace Main

/-! ### Sums over the torus -/

theorem sum_avg (hd : 0 < d) (f : Torus d N → ℝ) : ∑ x, avg f x = ∑ x, f x := by
  have h x : avg f x = ∑ y, kernel 1 x y * f y := avg_iterate hd 1 f x
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_mul, sum_congr rfl fun x _ ↦ kernel_symm 1 x y, kernel_sum hd, one_mul]

theorem sum_contacts_le (hd : 0 < d) (h4 : 4 ≤ N) {n k : ℕ} (hn : 0 < n) (Γ : Leaves d N n k) :
    ∑ w, (Γ.contacts w : ℝ) ≤ 2 * d * (n * 2 ^ k) := by
  have h (w : Torus d N) :
      (Γ.contacts w : ℝ) ≤ 2 * d * avg (fun y ↦ if y ∈ Γ.sites then 1 else 0) w := by
    rw [(charge_le (β := 0) hd h4 le_rfl Γ w).2.2]
    split_ifs
    · unfold avg
      positivity
    · exact le_rfl
  refine (sum_le_sum fun w _ ↦ h w).trans ?_
  rw [← mul_sum, sum_avg hd]
  have hc : ∑ y, (if y ∈ Γ.sites then (1 : ℝ) else 0) = #Γ.sites := by simp
  rw [hc, Γ.card_sites hn]
  push_cast
  exact le_rfl

theorem iterate_le (hd : 0 < d) {j : ℕ} (hj : 2 * j < N) {f : Torus d N → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Torus d N) : avg^[j] f x ≤ ret d (j / 2) * ∑ y, f y := by
  rw [avg_iterate hd, mul_sum]
  exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (kernel_le hj x y) (hf y)

theorem iterate_scale (hd : 0 < d) (c : ℝ) (f : Torus d N → ℝ) (j : ℕ) (x : Torus d N) :
    avg^[j] (fun y ↦ c * f y) x = c * avg^[j] f x := by
  simp_rw [avg_iterate hd, mul_sum]
  exact sum_congr rfl fun y _ ↦ by ring

theorem green_scale (hd : 0 < d) (c : ℝ) (f : Torus d N → ℝ) (K : ℕ) :
    green K (fun y ↦ c * f y) = c ^ 2 * green K f := by
  unfold green dot
  simp_rw [iterate_scale hd, mul_sum]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- The error per site left by the auxiliary parameters. -/
def slack (J δ η : ℝ) : ℝ := δ * J * 0.1 + η * J

omit [NeZero q] in
/-- The exponent for one leaf family, compared with the rate per site. -/
theorem exponent_le (hd : 100 ≤ d) (hq : 3 ≤ q) (hβ : 0 < β) {θ δ η B C F g : ℝ} (k : ℕ)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : 0 ≤ B) (hBC : B ≤ β * C)
    (hC : C ≤ 2 * d * (leafLength d * 2 ^ k)) (hF : 0 ≤ F)
    (hg : g ≤ 1.51 * F + 0.0050 * (leafLength d * 2 ^ k))
    (hF1 : F ≤ 0.12563 * (leafLength d * 2 ^ k))
    (hs : β < 0.028 → B - β * C ≤ 1.55 * β ^ 2 * C - (2 * d * β) ^ 2 * F / 2) :
    2 ^ k * (0.0075 * leafLength d + Real.log (2 * d) + (leafLength d - 2) * Real.log (2 * d - 1)) +
      (leafLength d - 1) * 2 ^ k * Real.log ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) -
      leafLength d * 2 ^ k * Real.log q - β / q * C +
      ((1 + δ) * (1 - 1 / q) * ((2 * d * β) ^ 2 * g) / (2 * (2 * d * β)) +
        (1 / q + (1 - 1 / q) * θ) * (1 + η) * B) ≤
      leafLength d * 2 ^ k * (rate d q (2 * d * β) θ + slack (2 * d * β) δ η) := by
  have hdr : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : (0 : ℝ) < 2 * d := by linarith
  have hM1 : (0 : ℝ) < 2 * d - 1 := by linarith
  have hn : (0 : ℝ) < leafLength d := by
    have : 0 < leafLength d := by unfold leafLength; positivity
    exact_mod_cast this
  have hJ : 0 < 2 * d * β := by positivity
  have hquot : 2 * d * β / (2 * d) = β := by field_simp
  have hquot' : -(2 * d * β) / (2 * d) = -β := by field_simp
  have hq0 : (0 : ℝ) < q := by linarith
  have ha0 : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one hq0]
    linarith
  have ha1 : 1 - 1 / (q : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  have hXpos : 0 < (1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β) :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (Real.exp_pos _)
  have hlogA : Real.log ((2 * d - 1) * (1 - Real.exp (-(2 * d * β) / (2 * d))) *
      Real.exp ((1 - 1 / q) * (2 * d * β) / (2 * d)) / q) =
      Real.log (2 * d - 1) + Real.log ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) -
        Real.log q := by
    rw [hquot', mul_div_assoc (1 - 1 / (q : ℝ)), hquot, mul_assoc,
      Real.log_div (mul_pos hM1 hXpos).ne' hq0.ne', Real.log_mul hM1.ne' hXpos.ne']
  have hlogB : Real.log (2 * d / ((2 * d - 1) * q)) =
      Real.log (2 * d) - Real.log (2 * d - 1) - Real.log q := by
    rw [Real.log_div hM.ne' (mul_pos hM1 hq0).ne', Real.log_mul hM1.ne' hq0.ne']
    ring
  unfold rate slack
  rw [hlogA, hlogB, hquot]
  generalize Real.log ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) = LX
  generalize Real.log (2 * d - 1 : ℝ) = L1
  generalize Real.log (2 * d : ℝ) = LM
  generalize Real.log (q : ℝ) = Lq
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  generalize (2 : ℝ) ^ k = P at *
  generalize (leafLength d : ℝ) = n at *
  have hS : 0 < n * P := mul_pos hn hP
  have hlogs : n * P * ((1 - 1 / n) * (L1 + LX - Lq) + 1 / n * (LM - L1 - Lq)) =
      P * ((n - 1) * (L1 + LX - Lq) + (LM - L1 - Lq)) := by
    field_simp
  have hBS : B ≤ 2 * d * β * (n * P) :=
    hBC.trans ((mul_le_mul_of_nonneg_left hC hβ.le).trans_eq (by ring))
  -- the Green energy, with its excess from the tilt
  have hgreen : (1 + δ) * (1 - 1 / q) * ((2 * d * β) ^ 2 * g) / (2 * (2 * d * β)) ≤
      (1 - 1 / q) * (2 * d * β) / 2 * g + n * P * (δ * (2 * d * β) * 0.1) := by
    have h1 : (1 + δ) * (1 - 1 / q) * ((2 * d * β) ^ 2 * g) / (2 * (2 * d * β)) =
        (1 - 1 / q) * (2 * d * β) / 2 * g + δ * ((1 - 1 / q) * (2 * d * β) / 2 * g) := by
      field_simp
    have h2 : g ≤ 0.2 * (n * P) := by linarith
    have h3 : (1 - 1 / q) * (2 * d * β) / 2 * g ≤ 2 * d * β / 2 * (0.2 * (n * P)) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    rw [h1]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ
    linarith
  -- the marked term, with its excess from the spreading bound
  have hmark : (1 / q + (1 - 1 / q) * θ) * (1 + η) * B ≤
      B / q + n * P * ((1 - 1 / q) * (2 * d * β) * θ) + n * P * (η * (2 * d * β)) := by
    have h1 : 1 / q + (1 - 1 / q) * θ ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hBS (mul_nonneg ha0 hθ)
    have h3 := mul_le_mul_of_nonneg_left hBS hη
    have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hη hB)
    have h5 : (1 / q + (1 - 1 / q) * θ) * (1 + η) * B = B / q + (1 - 1 / q) * θ * B +
        (1 / q + (1 - 1 / q) * θ) * (η * B) := by ring
    linarith
  have hmain : -(β / q * C) + B / q + (1 - 1 / q) * (2 * d * β) / 2 * g ≤ n * P *
      (if β < 0.028 then 1.55 * (2 * d * β) ^ 2 / (q * (2 * d)) + (1 - 1 / q) * (2 * d * β) / 2 *
        (0.0050 + max 0 (1.51 - 2 * d * β / (q - 1)) * 0.12563)
      else (1 - 1 / q) * (2 * d * β) / 2 * (0.0050 + 1.51 * 0.12563)) := by
    have hdiff : -(β / q * C) + B / q = (B - β * C) / q := by ring
    have hg' := mul_le_mul_of_nonneg_left hg
      (show 0 ≤ (1 - 1 / (q : ℝ)) * (2 * d * β) / 2 by positivity)
    rw [hdiff]
    split_ifs with hsmall
    · have h1 : (B - β * C) / q ≤
          (1.55 * β ^ 2 * (2 * d * (n * P)) - (2 * d * β) ^ 2 * F / 2) / q := by
        refine div_le_div_of_nonneg_right ((hs hsmall).trans ?_) hq0.le
        have := mul_le_mul_of_nonneg_left hC (show 0 ≤ 1.55 * β ^ 2 by positivity)
        linarith
      have hq1 : (0 : ℝ) < q - 1 := by linarith
      have h2 : F * (1.51 - 2 * d * β / (q - 1)) ≤
          max 0 (1.51 - 2 * d * β / (q - 1)) * (0.12563 * (n * P)) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hF).trans
          ((mul_le_mul_of_nonneg_right hF1 (le_max_left _ _)).trans_eq (mul_comm _ _))
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ (1 - 1 / (q : ℝ)) * (2 * d * β) / 2 by positivity)
      have h4 : (1 - 1 / (q : ℝ)) * (2 * d * β) / 2 * (F * (1.51 - 2 * d * β / (q - 1))) =
          (1 - 1 / q) * (2 * d * β) / 2 * (1.51 * F) - (2 * d * β) ^ 2 * F / 2 / q := by
        field_simp
      have h5 : (1.55 * β ^ 2 * (2 * d * (n * P)) - (2 * d * β) ^ 2 * F / 2) / q =
          n * P * (1.55 * (2 * d * β) ^ 2 / (q * (2 * d))) - (2 * d * β) ^ 2 * F / 2 / q := by
        field_simp
      linarith
    · have h1 : (B - β * C) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
      have h2 := mul_le_mul_of_nonneg_left hF1
        (show 0 ≤ (1 - 1 / (q : ℝ)) * (2 * d * β) / 2 by positivity)
      linarith
  linarith

/-- The probability that a crossing follows one leaf family, times the number of families. -/
theorem family_le (hd : 100 ≤ d) (hq : 3 ≤ q) (hβ : 0 < β) {l : ℕ} (hl : 0 < l) (hN : 2 * l ∣ N)
    (h4 : 4 * l ≤ N) (h60 : 60 ≤ N) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hη1 : η ≤ 1) {k K : ℕ}
    (hK : 2 * K + 8 < N)
    (hr : (2 * l : ℝ) ^ d * ((1 + δ) / δ *
      (ret d ((K + 1) / 2) * (2 * d * β * (leafLength d * 2 ^ k)))) ≤ η)
    (hθ : 0 ≤ wiredArm d q β l) (hθ1 : wiredArm d q β l ≤ 1)
    (Γ : Leaves d N (leafLength d) k) :
    (Real.exp (0.0075 * leafLength d) *
      (2 * d * (2 * d - 1 : ℝ) ^ (leafLength d - 2))) ^ 2 ^ k *
      (torusLaw d N q β).expect (fun A ↦ if Γ.Follows A then (1 : ℝ) else 0) ≤
      q * Real.exp (leafLength d * 2 ^ k *
        (rate d q (2 * d * β) (wiredArm d q β l) + slack (2 * d * β) δ η)) := by
  have hd0 : 0 < d := by omega
  have hN4 : 4 ≤ N := by omega
  have hNe : Even N := (even_two_mul l).trans_dvd hN
  have hn : 0 < leafLength d := by unfold leafLength; positivity
  have hn3 : 3 ≤ leafLength d := by unfold leafLength; nlinarith
  have hM : (0 : ℝ) < 2 * d := by positivity
  have hJ : 0 < 2 * d * β := by positivity
  set b := Γ.charge β with hb
  set S : ℝ := leafLength d * 2 ^ k with hS
  have hcard : (#Γ.sites : ℝ) = S := by rw [Γ.card_sites hn, hS]; push_cast; ring
  have hc := charge_le hd0 hN4 hβ.le Γ
  have hsumC := sum_contacts_le hd0 hN4 hn Γ
  have hsum : ∑ x, b x ≤ β * ∑ w, (Γ.contacts w : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun x _ ↦ (hc x).2.1
  have hsum0 : 0 ≤ ∑ x, b x := sum_nonneg fun x _ ↦ (hc x).1
  have hspread (x : Torus d N) :
      (2 * l : ℝ) ^ d * ((1 + δ) / δ * avg^[K + 1] b x) ≤ η := by
    refine le_trans ?_ hr
    have h1 := iterate_le hd0 (show 2 * (K + 1) < N by omega) (fun x ↦ (hc x).1) x
    have h2 : 0 ≤ ret d ((K + 1) / 2) := by unfold ret; positivity
    gcongr
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ h2)
    nlinarith
  have htilt := expect_exp_tilt (q := q) hl hN h4 hd0 hβ hδ hη hη1 K b (fun x ↦ (hc x).1) hspread
  set f : Torus d N → ℝ := fun x ↦ b x / (2 * d * β) with hf
  have hgreen := green_le hd h60 Γ hK f (fun x ↦ div_nonneg (hc x).1 hJ.le) (fun x ↦ by
    have h := (hc x).2.1
    rw [(hc x).2.2] at h
    have h0 : 0 ≤ avg (fun y ↦ if y ∈ Γ.sites then (1 : ℝ) else 0) x := by
      unfold avg
      positivity
    rw [hf, div_le_iff₀ hJ]
    refine h.trans ?_
    split_ifs
    · rw [mul_zero]
      positivity
    · exact le_of_eq (by ring))
  have hbf : b = fun x ↦ 2 * d * β * f x := by
    ext x
    rw [hf]
    field_simp
  have hscale : green K b = (2 * d * β) ^ 2 * green K f := by
    rw [hbf]
    exact green_scale hd0 _ f K
  have hdot : ∑ x, b x ^ 2 = (2 * d * β) ^ 2 * dot f f := by
    rw [hbf]
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  have hfollow := follows_le (q := q) hd0 hN4 hNe hβ hn3 Γ
  have hexp := exponent_le (q := q) hd hq hβ (δ := δ) (η := η) (B := ∑ x, b x)
    (C := ∑ w, (Γ.contacts w : ℝ)) (F := dot f f) (g := green K f) k hθ hθ1 hδ.le hη hsum0 hsum
    hsumC (sum_nonneg fun x _ ↦ mul_self_nonneg _) (by rw [← hS, ← hcard]; exact hgreen.1)
    (by rw [← hS, ← hcard]; exact hgreen.2) (fun hs ↦ by
      have h := sum_le_sum fun w (_ : w ∈ univ) ↦ charge_sub_le hN4 hβ.le hs Γ w
      simp only [sum_sub_distrib, ← mul_sum, ← Finset.sum_div] at h
      rw [← hdot]
      exact h)
  have hX : 0 < (1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β) :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (Real.exp_pos _)
  have hM1 : (0 : ℝ) < 2 * d - 1 := by
    have : (100 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq0 : (0 : ℝ) < q := by positivity
  have hpow {x : ℝ} (hx : 0 < x) (m : ℕ) : x ^ m = Real.exp (m * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have hW : (Real.exp (0.0075 * leafLength d) *
      (2 * d * (2 * d - 1 : ℝ) ^ (leafLength d - 2))) ^ 2 ^ k =
      Real.exp (2 ^ k * (0.0075 * leafLength d + Real.log (2 * d) +
        (leafLength d - 2) * Real.log (2 * d - 1))) := by
    rw [hpow hM1, ← Real.exp_log hM, Real.log_exp, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_nat_mul]
    push_cast [Nat.cast_sub (show 2 ≤ leafLength d by omega)]
    rw [add_assoc]
  have hY : ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) ^ ((leafLength d - 1) * 2 ^ k) =
      Real.exp ((leafLength d - 1) * 2 ^ k *
        Real.log ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β))) := by
    rw [hpow hX]
    push_cast [Nat.cast_sub (show 1 ≤ leafLength d by omega)]
    rfl
  have hQ : ((q : ℝ) ^ (leafLength d * 2 ^ k))⁻¹ =
      Real.exp (-(leafLength d * 2 ^ k * Real.log q)) := by
    rw [hpow hq0, Real.exp_neg]
    push_cast
    rfl
  rw [hW]
  refine (mul_le_mul_of_nonneg_left (hfollow.trans
    (mul_le_mul_of_nonneg_left htilt ?_)) (Real.exp_pos _).le).trans ?_
  · positivity
  rw [hY, hQ, hscale]
  unfold mark
  calc _ = q * Real.exp (2 ^ k * (0.0075 * leafLength d + Real.log (2 * d) +
        (leafLength d - 2) * Real.log (2 * d - 1)) +
        (leafLength d - 1) * 2 ^ k *
          Real.log ((1 - Real.exp (-β)) * Real.exp ((1 - 1 / q) * β)) +
        -(leafLength d * 2 ^ k * Real.log q) +
        -(β / q) * ∑ w, (Γ.contacts w : ℝ) +
        ((1 + δ) * (1 - 1 / q) * ((2 * d * β) ^ 2 * green K f) / (2 * (2 * d * β)) +
          (1 / q + (1 - 1 / q) * wiredArm d q β l) * (1 + η) * ∑ x, b x)) := by
        simp only [Real.exp_add]
        ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hq0.le
      refine le_trans (le_of_eq ?_) hexp
      ring

theorem wiredArm_nonneg (l : ℕ) : 0 ≤ wiredArm d q β l := by
  unfold wiredArm
  rw [Weight.expect_prob]
  exact sum_nonneg fun A _ ↦ mul_nonneg (Weight.prob_nonneg _ A) (by split_ifs <;> norm_num)

theorem wiredArm_le_one (l : ℕ) : wiredArm d q β l ≤ 1 := by
  unfold wiredArm
  refine (Weight.expect_mono _ (g := fun _ ↦ 1) fun A ↦ ?_).trans_eq (Weight.expect_const _ _)
  split_ifs <;> norm_num

theorem wiredArm_zero (hd : 0 < d) : wiredArm d q β 0 = 1 := by
  have h : collapse d 0 0 = none := by
    unfold collapse
    rw [dite_eq_right]
    intro h
    exact absurd ((mem_filter.mp h).2 ⟨0, hd⟩) (by omega)
  unfold wiredArm
  rw [h]
  simp [Network.Linked]

omit [NeZero q] in
theorem cap_pos (hq : 3 ≤ q) : 0 < cap q := by
  unfold cap
  have := Real.log_pos (show (1 : ℝ) < q by exact_mod_cast (by omega : 1 < q))
  split_ifs <;> positivity

end Main

open Main

/-- Below the cap and at small order, long crossings of a large torus are exponentially rare. -/
theorem torusArm_eventually_le (hd : 100 ≤ d) (hq : 3 ≤ q) (hβ : 0 < β)
    (hJ : 2 * d * β ≤ 1.0001 * cap q) (ho : order d q β ≤ 1 / 1000) (k : ℕ) :
    ∃ᶠ N : ℕ in atTop, ∃ h : NeZero N,
      @torusArm d N h q _ β (radius (leafLength d) k) ≤
        q * Real.exp (-0.002 * leafLength d * 2 ^ k) := by
  have hd0 : 0 < d := by omega
  have hJ0 : 0 < 2 * d * β := by positivity
  obtain ⟨l, hl⟩ : ∃ l, wiredArm d q β l < 0.001005 :=
    exists_lt_of_ciInf_lt (lt_of_le_of_lt ho (by norm_num))
  have hl0 : 0 < l := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [h, wiredArm_zero hd0] at hl
    norm_num at hl
  have hrate := rate_lt hd hq hJ0 hJ (wiredArm_nonneg (q := q) (β := β) l)
    (hl.le.trans (by norm_num))
  obtain ⟨δ, η, hδ, hη, hη1, hslack⟩ : ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ η ≤ 1 ∧
      rate d q (2 * d * β) (wiredArm d q β l) + slack (2 * d * β) δ η ≤ -0.002 := by
    set g := -0.002 - rate d q (2 * d * β) (wiredArm d q β l) with hg
    have hg0 : 0 < g := by linarith
    refine ⟨g / (2 * d * β), min 1 (g / (2 * (2 * d * β))), by positivity, by positivity,
      min_le_left _ _, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (g / (2 * (2 * d * β)))) hJ0.le
    have h2 : g / (2 * (2 * d * β)) * (2 * d * β) = g / 2 := by field_simp
    have h3 : g / (2 * d * β) * (2 * d * β) = g := by field_simp
    unfold slack
    rw [h3]
    linarith
  obtain ⟨m, hm⟩ : ∃ m, (2 * l : ℝ) ^ d * ((1 + δ) / δ *
      (ret d m * (2 * d * β * (leafLength d * 2 ^ k)))) ≤ η := by
    have h := (((ret_tendsto hd0).mul_const (2 * d * β * (leafLength d * 2 ^ k))).const_mul
      ((1 + δ) / δ)).const_mul ((2 * l : ℝ) ^ d)
    simp only [zero_mul, mul_zero] at h
    exact (h.eventually_le_const hη).exists
  rw [frequently_atTop]
  intro N₀
  set N := 2 * l * (N₀ + 4 * m + 60 + 10 * radius (leafLength d) k + 2) with hNdef
  have hNle : N₀ + 4 * m + 60 + 10 * radius (leafLength d) k + 2 ≤ N :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hN4 : 4 * l ≤ N := by rw [hNdef]; nlinarith
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, by omega, inferInstance, ?_⟩
  obtain ⟨ι, _, Γ, hι, hΓ⟩ := exists_leaves (d := d) (N := N) hd k (by omega)
  have hfam i := family_le (N := N) (q := q) hd hq hβ hl0 (Dvd.intro _ rfl) hN4 (by omega) hδ
    hη.le hη1 (k := k) (K := 2 * m) (by omega)
    (by rwa [show (2 * m + 1) / 2 = m by omega]) (wiredArm_nonneg l) (wiredArm_le_one l) (Γ i)
  have hunion : torusArm d N q β (radius (leafLength d) k) ≤
      ∑ i, (torusLaw d N q β).expect (fun A ↦ if (Γ i).Follows A then (1 : ℝ) else 0) := by
    unfold torusArm
    simp_rw [Weight.expect_prob]
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left ?_ (Weight.prob_nonneg _ A)
    split_ifs with hA
    · obtain ⟨i, hi⟩ := hΓ A hA
      refine le_trans (by simp [hi]) (single_le_sum (fun i _ ↦ ?_) (mem_univ i))
      split_ifs <;> norm_num
    · exact sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  set W : ℝ := (Real.exp (0.0075 * leafLength d) *
    (2 * d * (2 * d - 1 : ℝ) ^ (leafLength d - 2))) ^ 2 ^ k
  have hW : 0 < W := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have : (0 : ℝ) < 2 * d - 1 := by linarith
    positivity
  set U := q * Real.exp (leafLength d * 2 ^ k *
    (rate d q (2 * d * β) (wiredArm d q β l) + slack (2 * d * β) δ η)) with hU
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ (le_div_iff₀' hW).mpr (hfam i)
  rw [sum_const, nsmul_eq_mul, card_univ] at hsum
  have hUW : 0 ≤ U / W := by positivity
  calc torusArm d N q β (radius (leafLength d) k) ≤ Fintype.card ι * (U / W) := hunion.trans hsum
    _ ≤ W * (U / W) := mul_le_mul_of_nonneg_right hι hUW
    _ = U := by field_simp
    _ ≤ q * Real.exp (-0.002 * leafLength d * 2 ^ k) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg q)
      have h : (0 : ℝ) ≤ leafLength d * 2 ^ k := by positivity
      linarith [mul_le_mul_of_nonneg_left hslack h]

namespace Main

theorem freeArm_antitone (l : ℕ) : Antitone (freeArm d q β l) := by
  intro r s h
  refine Weight.expect_mono _ fun A ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨y, hy, hA⟩ := h1
    exact absurd ⟨y, h.trans hy, hA⟩ h2
  · norm_num
  · exact le_rfl

theorem freeArm_le_one (l r : ℕ) : freeArm d q β l r ≤ 1 := by
  unfold freeArm
  refine (Weight.expect_mono _ (g := fun _ ↦ 1) fun A ↦ ?_).trans_eq (Weight.expect_const _ _)
  split_ifs <;> norm_num

theorem freeArm_le (hd : 100 ≤ d) (hq : 3 ≤ q) (hβ : 0 < β) (hJ : 2 * d * β ≤ 1.0001 * cap q)
    (ho : order d q β ≤ 1 / 1000) (l k : ℕ) :
    freeArm d q β l (radius (leafLength d) k) ≤
      q * Real.exp (-0.002 * leafLength d * 2 ^ k) := by
  obtain ⟨N, ⟨h, hN⟩, hl⟩ := ((torusArm_eventually_le hd hq hβ hJ ho k).and_eventually
    (eventually_gt_atTop (2 * l + 2))).exists
  exact (@freeArm_le_torus d N h q _ β l _ hl hβ.le).trans hN

/-- Interpolate the bound at the tree radii to every distance. -/
theorem decay_of_radii (hd : 0 < d) (hq : 1 ≤ q)
    (h : ∀ l k, freeArm d q β l (radius (leafLength d) k) ≤
      q * Real.exp (-0.002 * leafLength d * 2 ^ k)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ l r : ℕ, freeArm d q β l r ≤ C * Real.exp (-c * r) := by
  set n := leafLength d with hn
  have hn0 : 0 < n := by rw [hn]; unfold leafLength; positivity
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨q * Real.exp (0.00025 * (4 * n)), 0.00025, by norm_num, fun l r ↦ ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  rcases lt_or_ge r (4 * n) with hr | hr
  · have hr' : (r : ℝ) ≤ 4 * n := by exact_mod_cast hr.le
    refine (freeArm_le_one l r).trans ?_
    have h1 : 1 ≤ Real.exp (0.00025 * (4 * n) + -0.00025 * r) :=
      Real.one_le_exp (by linarith)
    nlinarith
  · have hdiv : r / (4 * n) ≠ 0 := (Nat.div_pos hr (by positivity)).ne'
    set k := Nat.log 2 (r / (4 * n))
    have hlow : 4 * n * 2 ^ k ≤ r :=
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hdiv)).trans (Nat.mul_div_le _ _)
    have hhigh : r < 4 * n * 2 ^ (k + 1) := by
      have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (r / (4 * n))
      rw [Nat.div_lt_iff_lt_mul (by positivity)] at h1
      rwa [mul_comm] at h1
    have hhigh' : (r : ℝ) ≤ 8 * (n * 2 ^ k) := by
      have h1 : (r : ℝ) ≤ 4 * n * 2 ^ (k + 1) := by exact_mod_cast hhigh.le
      rw [pow_succ] at h1
      linarith
    refine (freeArm_antitone l ((radius_le n k).trans hlow)).trans ((h l k).trans ?_)
    gcongr
    have : (0 : ℝ) ≤ n := by positivity
    linarith

theorem freeDecay_of_exp
    (h : ∃ C c : ℝ, 0 < c ∧ ∀ l r : ℕ, freeArm d q β l r ≤ C * Real.exp (-c * r)) :
    FreeDecay d q β := by
  intro ε hε
  obtain ⟨C, c, hc, hC⟩ := h
  have h1 : Tendsto (fun r : ℕ ↦ C * Real.exp (-c * r)) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  rw [mul_zero] at h1
  obtain ⟨r, hr⟩ := (h1.eventually_le_const hε).exists
  exact ⟨r, fun l ↦ (hC l r).trans hr⟩

theorem order_eq_zero_of_lt (hβ : 0 ≤ β) (h : β < threshold d q) : order d q β = 0 :=
  le_antisymm (not_lt.mp fun hp ↦
    (csInf_le (s := {β | 0 ≤ β ∧ 0 < order d q β}) ⟨0, fun _ hx ↦ hx.1⟩ ⟨hβ, hp⟩).not_gt h)
    (order_nonneg d q β)

theorem threshold_le (hd : 100 ≤ d) (hq : 3 ≤ q) : 2 * d * threshold d q ≤ cap q := by
  have hM : (0 : ℝ) < 2 * d := by
    have : (100 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  by_contra! h
  have hlt : cap q / (2 * d) < threshold d q := (div_lt_iff₀' hM).mpr h
  obtain ⟨β, h1, h2⟩ := exists_between hlt
  have hβ : 0 < β := (div_pos (cap_pos hq) hM).trans h1
  have h3 := coupling_lt_cap hd hq hβ (order_eq_zero_of_lt hβ.le h2)
  exact absurd ((div_lt_iff₀' hM).mp h1) h3.not_gt

/-- The bound survives at the threshold, since the arm of a fixed cube is continuous. -/
theorem freeArm_threshold_le (hd : 100 ≤ d) (hq : 3 ≤ q) (l k : ℕ) :
    freeArm d q (threshold d q) l (radius (leafLength d) k) ≤
      q * Real.exp (-0.002 * leafLength d * 2 ^ k) := by
  have hT := threshold_pos (by omega : 2 ≤ d) q
  refine le_of_tendsto (((freeArm_continuous d q l _).tendsto _).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (threshold d q)))) ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with β hβ
  refine freeArm_le hd hq hβ.1 ?_ ?_ l k
  · have h1 := threshold_le hd hq
    have h2 := cap_pos hq
    have h3 : 2 * d * β ≤ 2 * d * threshold d q := by gcongr; exact hβ.2.le
    linarith
  · rw [order_eq_zero_of_lt hβ.1.le hβ.2]
    norm_num

end Main

/-- The Potts transition is discontinuous for `d ≥ 100` and `q ≥ 3` colors. -/
theorem discontinuous (hd : 100 ≤ d) (hq : 3 ≤ q) : Discontinuous d q := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hT := threshold_pos hd2 q
  have hdecay := decay_of_radii hd0 (by omega) (freeArm_threshold_le hd hq)
  have hjump : 1 / 1000 ≤ order d q (threshold d q) := by
    by_contra! hlt
    obtain ⟨β₁, hβ₁, ho₁⟩ := order_right d q hlt
    obtain ⟨β₂, hβ₂, hβ₂₁, hcap⟩ : ∃ β₂, threshold d q < β₂ ∧ β₂ ≤ β₁ ∧
        2 * d * β₂ ≤ 1.0001 * cap q := by
      have hM : (0 : ℝ) < 2 * d := by positivity
      refine ⟨min β₁ (1.0001 * cap q / (2 * d)), lt_min hβ₁ ?_, min_le_left _ _, ?_⟩
      · rw [lt_div_iff₀' hM]
        linarith [threshold_le (d := d) hd hq, cap_pos hq]
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (by field_simp)
    obtain ⟨γ, ⟨hγ, hγ₂⟩, hzero⟩ := exists_order_eq_zero hd2 q hT hβ₂
    have hγJ : 2 * d * γ ≤ 1.0001 * cap q := by
      refine le_trans ?_ hcap
      gcongr
    have hoγ : order d q γ ≤ 1 / 1000 := (order_mono d q (hγ₂.le.trans hβ₂₁)).trans ho₁.le
    have hfree := freeDecay_of_exp
      (decay_of_radii hd0 (by omega) (freeArm_le hd hq (hT.trans hγ) hγJ hoγ))
    exact (order_pos_of_threshold_lt hd2 hγ).ne' (hzero hfree)
  exact {
    onset := hT
    jump := hjump
    decay := hdecay
    volume := fun β hβ ↦ boxPressure_tendsto hd0 hβ
    latent := latent_of_order hd2 hT (freeDecay_of_exp hdecay)
      (lt_of_lt_of_le (by norm_num) hjump) }

end StatMech.Cubic
