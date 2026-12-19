module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimization of the scale estimates in §§6 and 8 of the FK-Ising one-arm paper.
All model-dependent estimates are explicit inputs. Radius variables are natural numbers,
including at nested intermediate scales. -/
@[expose] public section
noncomputable section
open Filter Real Topology

namespace StatMech.RandomCurrent.Rates

/-- A uniform power bound down to radius one. -/
def Decays (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ) ^ (-c)

variable {f : ℕ → ℝ} {a b c p q t d e : ℝ}

/-- Absorb the finitely many small radii into the implicit constant. -/
theorem of_eventually {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ (-c)) : Decays f c := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  obtain ⟨m, _, hm⟩ := (Finset.range (k + 1)).exists_max_image
    (fun n ↦ f n / (n : ℝ) ^ (-c)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨max C (f m / (m : ℝ) ^ (-c)), hC.trans_le (le_max_left ..), fun n hn ↦ ?_⟩
  by_cases hkn : k ≤ n
  · exact (hk n hkn).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ (-c))).mp
  exact (hm n (Finset.mem_range.mpr (by omega))).trans (le_max_right ..)

/-- The positive exponent gives the vanishing needed for continuity. -/
theorem Decays.tendsto (h : Decays f c) (hc : 0 < c) (hf : ∀ n, 0 ≤ f n) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := h
  have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hf) ((eventually_ge_atTop 1).mono hC)

theorem of_eventually_sq {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, f n ^ 2 ≤ C * (n : ℝ) ^ (-(2 * c))) : Decays f c := by
  apply of_eventually (C := √C + 1) (by positivity)
  filter_upwards [h] with n hn
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := hn
    _ = (√C * (n : ℝ) ^ (-c)) ^ 2 := by
      rw [mul_pow, sq_sqrt hC, ← Real.rpow_two ((n : ℝ) ^ (-c)),
        ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
      ring_nf
    _ ≤ _ := by gcongr; linarith

/-- Bounds on both contributions at an integer intermediate radius. A logarithm can be
spent on either contribution, allowing the same estimate to cover the energy calculation. -/
structure Balanced (a b q p : ℝ) (n r : ℕ) : Prop where
  pos : 1 ≤ r
  le : r ≤ n
  log : 1 ≤ Real.log n
  small : Real.log n * (r : ℝ) ^ (-a) ≤ 2 ^ a * (n : ℝ) ^ (-p)
  large : (r : ℝ) ^ b * (Real.log n * (n : ℝ) ^ (-q)) ≤ (n : ℝ) ^ (-p)

variable {n r : ℕ}

theorem Balanced.power (h : Balanced a b q p n r) :
    (r : ℝ) ^ (-a) ≤ 2 ^ a * (n : ℝ) ^ (-p) :=
  (le_mul_of_one_le_left (by positivity) h.log).trans h.small

theorem Balanced.noLog (h : Balanced a b q p n r) :
    (r : ℝ) ^ b * (n : ℝ) ^ (-q) ≤ (n : ℝ) ^ (-p) :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h.log)
    (by positivity)).trans h.large

theorem Balanced.fluct (h : Balanced a b (1 / 2) p n r) :
    (r : ℝ) ^ b * √(Real.log n / n) ≤ (n : ℝ) ^ (-p) := by
  have hl := h.log
  refine le_trans ?_ h.large
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.sqrt_div (by linarith), Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)),
    ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    ((Real.sqrt_le_left (by linarith : 0 ≤ Real.log n)).mpr (by nlinarith)) (by positivity)

theorem Balanced.entropy (h : Balanced 1 b q p n r) :
    Real.log r / r ≤ 2 ^ (1 : ℝ) * (n : ℝ) ^ (-p) := by
  have hr := h.pos
  refine le_trans ?_ h.small
  rw [Real.rpow_neg_one, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by positivity) (by exact_mod_cast h.le)) (by positivity)

/-- Choose the integer part of n^t. The lower cutoff m may itself be the threshold
for an earlier application, as in the two nested scales of Theorem B. -/
theorem balance (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) (ht' : t < 1)
    (hcost : (a + b) * t ≤ q) (hp : p < a * t) (m k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, m ≤ r ∧ k * r ≤ n ∧ Balanced a b q p n r := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := hcast.eventually
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hp)).def (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop ht).comp hcast).eventually (eventually_ge_atTop (max 2 m : ℝ)),
    ((tendsto_rpow_atTop (sub_pos.mpr ht')).comp hcast).eventually
      (eventually_ge_atTop (k : ℝ)), hlog] with n hn hl hs hk hlog
  change 1 ≤ (n : ℝ) at hn
  change 1 ≤ Real.log n at hl
  change max 2 (m : ℝ) ≤ (n : ℝ) ^ t at hs
  change (k : ℝ) ≤ (n : ℝ) ^ (1 - t) at hk
  have hn' : 0 < (n : ℝ) := by linarith
  have hln : Real.log n ≤ (n : ℝ) ^ (a * t - p) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log n),
      abs_of_pos (Real.rpow_pos_of_pos hn' (a * t - p)), one_mul] using hlog
  set x := (n : ℝ) ^ t
  let r := ⌊x⌋₊
  obtain ⟨hx, hm⟩ := max_le_iff.mp hs
  have hr : (r : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx' : x / 2 ≤ (r : ℝ) := by
    have : x < (r : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  refine ⟨r, Nat.le_floor hm, ?_, Nat.le_floor (by norm_num; linarith), ?_, hl, ?_, ?_⟩
  · have : (k : ℝ) * (r : ℝ) ≤ (n : ℝ) := calc
      _ ≤ (n : ℝ) ^ (1 - t) * (n : ℝ) ^ t :=
        mul_le_mul hk hr (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_one]
    exact_mod_cast this
  · have : (r : ℝ) ≤ (n : ℝ) := hr.trans
      ((Real.rpow_le_rpow_of_exponent_le hn ht'.le).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  · calc
      _ ≤ (n : ℝ) ^ (a * t - p) * (x / 2) ^ (-a) :=
        mul_le_mul hln (Real.rpow_le_rpow_of_nonpos (by linarith) hx' (neg_nonpos.mpr ha.le))
          (by positivity) (by positivity)
      _ = _ := by
        rw [Real.div_rpow (by linarith : 0 ≤ x) (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, ← mul_assoc,
          ← Real.rpow_mul hn'.le, ← Real.rpow_add hn', show a * t - p + t * -a = -p by ring,
          mul_comm]
  · calc
      _ ≤ ((n : ℝ) ^ t) ^ b * ((n : ℝ) ^ (a * t - p) * (n : ℝ) ^ (-q)) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) hr hb)
          (mul_le_mul_of_nonneg_right hln (by positivity))
          (mul_nonneg (by linarith) (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn', ← Real.rpow_add hn']
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

/-- Pass a bound from a comparable smaller scale, e.g. from even to arbitrary radii. -/
theorem Decays.compare {g : ℕ → ℝ} {k : ℕ} (h : Decays g c) (hc : 0 < c) (hk : 0 < k)
    (hcomp : ∀ᶠ n : ℕ in atTop, ∃ m, 1 ≤ m ∧ n ≤ k * m ∧ f n ≤ g m) : Decays f c := by
  obtain ⟨C, hC, h⟩ := h
  apply of_eventually (C := C * (k : ℝ) ^ c) (by positivity)
  filter_upwards [hcomp, eventually_ge_atTop 1] with n hn hn'
  obtain ⟨m, hm, hnm, hfg⟩ := hn
  have hnm' : (n : ℝ) / k ≤ m := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hnm
  calc
    _ ≤ _ := hfg.trans (h m hm)
    _ ≤ C * ((n : ℝ) / k) ^ (-c) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hnm' (neg_nonpos.mpr hc.le)) hC.le
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.rpow_neg (by positivity : 0 ≤ (k : ℝ)), div_inv_eq_mul]
      ring

theorem of_double (hf : Antitone f) (hc : 0 < c)
    (h : Decays (fun n ↦ f (2 * n)) c) : Decays f c := by
  apply h.compare hc (show 0 < 3 by decide)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ⟨n / 2, by omega, by omega, hf (by omega)⟩

/-- Wired FK radius n corresponds to plus magnetization at radius n−1. -/
theorem Decays.pred (h : Decays f c) (hc : 0 < c) :
    Decays (fun n ↦ f (n - 1)) c := by
  apply h.compare hc (show 0 < 2 by decide)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ⟨n - 1, by omega, by omega, le_rfl⟩

variable {A B D : ℝ}

theorem Balanced.twoTerms (h : Balanced a b (1 / 2) p n r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * (r : ℝ) ^ (-a) + B * (r : ℝ) ^ b * √(Real.log n / n) ≤
      (A * 2 ^ a + B) * (n : ℝ) ^ (-p) := by
  rw [mul_assoc B, add_mul, mul_assoc A]
  exact add_le_add (mul_le_mul_of_nonneg_left h.power hA) (mul_le_mul_of_nonneg_left h.fluct hB)

/-- Theorem A, including the variant with a general two-point exponent a.
The input is the split into the infrared and far-pair terms at scale s. -/
theorem free_of_split (ha : 0 < a) (hb : 0 ≤ b) (hab : 1 < 2 * (a + b))
    (hc : c < a / (4 * (a + b))) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ n s : ℕ, 1 ≤ s → 5 * s ≤ n →
      f n ^ 2 ≤ A * (s : ℝ) ^ (-a) + B * (s : ℝ) ^ b * √(Real.log n / n)) :
    Decays f c := by
  have ht : 1 / (2 * (a + b)) < 1 := (div_lt_one (by positivity)).mpr hab
  have hc' : 2 * c < a * (1 / (2 * (a + b))) := by
    convert mul_lt_mul_of_pos_left hc (by norm_num : (0 : ℝ) < 2) using 1
    field_simp; norm_num
  have hh := balance ha hb (by positivity) ht
    (q := 1 / 2) (by field_simp; exact le_rfl) hc' 1 5
  apply of_eventually_sq (C := A * 2 ^ a + B) (by positivity)
  filter_upwards [hh] with n hn
  obtain ⟨s, hs, hsn, hbal⟩ := hn
  exact (h n s hs hsn).trans (hbal.twoTerms hA hB)

/-- Theorem A with the dimension-dependent exponents from equation (A-main). -/
theorem free (hd : 3 ≤ d) (hc : c < (d - 2) / (4 * (7 * d - 4)))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ n s : ℕ, 1 ≤ s → 5 * s ≤ n →
      f n ^ 2 ≤ A * (s : ℝ) ^ (-(d - 2)) +
        B * (s : ℝ) ^ (6 * d - 2) * √(Real.log n / n)) :
    Decays f c := by
  have hab : d - 2 + (6 * d - 2) = 7 * d - 4 := by ring
  exact free_of_split (by linarith) (by linarith) (by linarith) (by rwa [hab]) hA hB h

/-- The energy estimate in §8(c), after the bulk average and Jensen. -/
theorem energy (hd : 3 ≤ d) (hc : c < 1 / (8 * (10 * d - 3))) (hA : 0 ≤ A)
    (h : ∀ L r : ℕ, 2 ≤ r → 16 * r ≤ L →
      f L ≤ A * √(Real.log r / r + (r : ℝ) ^ (10 * d - 4) * √(Real.log L / L))) :
    Decays f c := by
  have hb : 0 ≤ 10 * d - 4 := by linarith
  have hx : 0 < 10 * d - 3 := by linarith
  have ht : 1 / (4 * (10 * d - 3)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hc' : 2 * c < 1 * (1 / (4 * (10 * d - 3))) := by
    convert mul_lt_mul_of_pos_left hc (by norm_num : (0 : ℝ) < 2) using 1
    field_simp; norm_num
  have hh := balance (by norm_num : (0 : ℝ) < 1) hb (by positivity) ht
    (q := 1 / 2) (by
      rw [show 1 + (10 * d - 4) = 10 * d - 3 by ring]
      field_simp
      linarith) hc' 2 16
  apply of_eventually (C := A * √3 + 1) (by positivity)
  filter_upwards [hh] with L hL
  obtain ⟨r, hr, hrL, hbal⟩ := hL
  have hsum := add_le_add hbal.entropy hbal.fluct
  rw [Real.rpow_one] at hsum
  refine (h L r hr hrL).trans ?_
  calc
    _ ≤ A * √(3 * (L : ℝ) ^ (-(2 * c))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hA
    _ = A * √3 * (L : ℝ) ^ (-c) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((L : ℝ) ^ (-(2 * c))),
        ← Real.rpow_mul (by positivity : 0 ≤ (L : ℝ)), show -(2 * c) * (1 / 2) = -c by ring,
        mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Theorem B at fixed energy exponent. The first two terms represent the local
infrared and far-pair estimates, the last one represents the cost of local mixing. -/
theorem wired_of_split (hd : 3 ≤ d) (he : 0 < e) (he' : e < 1)
    (hc : 0 < c) (hc' : c < (d - 2) * e / (8 * d * (7 * d - 4))) (hf : Antitone f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∀ n r s : ℕ, 1 ≤ s → 4 * s ≤ r → 4 * r ≤ n →
      f (2 * n) ^ 2 ≤ A * (s : ℝ) ^ (-(d - 2)) +
        B * (s : ℝ) ^ (6 * d - 2) * √(Real.log r / r) +
        D * (r : ℝ) ^ d * (n : ℝ) ^ (-e)) :
    Decays f c := by
  have hd' : 0 < d := by linarith
  have ha : 0 < d - 2 := by linarith
  have hx : 0 < 7 * d - 4 := by linarith
  have ht : 0 < e / (2 * d) := by positivity
  have ht' : e / (2 * d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hgap : 2 * c / (e / (2 * d)) < (d - 2) * (1 / (2 * (7 * d - 4))) := by
    rw [div_lt_iff₀ ht]
    convert mul_lt_mul_of_pos_left hc' (by norm_num : (0 : ℝ) < 2) using 1
    field_simp; norm_num
  obtain ⟨p, hp, hp'⟩ := exists_between hgap
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hp1 : p < 1 := hp'.trans (by
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    linarith)
  have hi : 1 / (2 * (7 * d - 4)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hinner := balance ha (by linarith : 0 ≤ 6 * d - 2) (by positivity) hi
    (q := 1 / 2) (by
      rw [show d - 2 + (6 * d - 2) = 7 * d - 4 by ring]
      field_simp
      exact le_rfl) hp' 1 4
  obtain ⟨m, hm⟩ := eventually_atTop.mp hinner
  have hcost : (p + d) * (e / (2 * d)) ≤ e := calc
    _ ≤ 2 * d * (e / (2 * d)) := mul_le_mul_of_nonneg_right (by linarith) ht.le
    _ = _ := by field_simp
  have houter := balance hp0 hd'.le ht ht' hcost ((div_lt_iff₀ ht).mp hp) m 4
  apply of_double hf hc
  apply of_eventually_sq (C := (A * 2 ^ (d - 2) + B) * 2 ^ p + D) (by positivity)
  filter_upwards [houter] with n hn
  obtain ⟨r, hr, hrn, hnr⟩ := hn
  obtain ⟨s, hs, hsr, hrs⟩ := hm r hr
  refine (h n r s hs hsr hrn).trans ?_
  rw [mul_assoc D, add_mul, mul_assoc (A * 2 ^ (d - 2) + B)]
  exact add_le_add ((hrs.twoTerms hA hB).trans
    (mul_le_mul_of_nonneg_left hnr.power (by positivity))) (mul_le_mul_of_nonneg_left hnr.noLog hD)

/-- Theorem B after taking the supremum over admissible energy exponents. -/
theorem wired (hd : 3 ≤ d) (hc : 0 < c)
    (hc' : c < (d - 2) / (64 * d * (7 * d - 4) * (10 * d - 3))) (hf : Antitone f)
    (h : ∀ e : ℝ, 0 < e → e < 1 / (8 * (10 * d - 3)) →
      ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ n r s : ℕ, 1 ≤ s → 4 * s ≤ r → 4 * r ≤ n →
        f (2 * n) ^ 2 ≤ A * (s : ℝ) ^ (-(d - 2)) +
          B * (s : ℝ) ^ (6 * d - 2) * √(Real.log r / r) +
          D * (r : ℝ) ^ d * (n : ℝ) ^ (-e)) :
    Decays f c := by
  have hd' : 0 < d := by linarith
  have ha : 0 < d - 2 := by linarith
  have hx : 0 < 7 * d - 4 := by linarith
  have hy : 0 < 10 * d - 3 := by linarith
  have hgap : c * (8 * d * (7 * d - 4)) / (d - 2) < 1 / (8 * (10 * d - 3)) := by
    rw [div_lt_div_iff₀ ha (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hc'
    linarith
  obtain ⟨e, he, he'⟩ := exists_between hgap
  have he0 : 0 < e := lt_trans (by positivity) he
  have he1 : e < 1 := he'.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hce : c < (d - 2) * e / (8 * d * (7 * d - 4)) := by
    rw [lt_div_iff₀ (by positivity), mul_comm (d - 2)]
    exact (div_lt_iff₀ ha).mp he
  obtain ⟨A, B, D, hA, hB, hD, hsplit⟩ := h e he0 he'
  exact wired_of_split hd he0 he1 hc hce hf hA hB hD hsplit

/-- Transfer a one-arm bound directly via the event reaching radius r.
The input is unsquared, so the optimized exponent is a e / (d + a). -/
theorem local_transfer {g : ℕ → ℝ} (hg : Decays g a)
    (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (he' : e < d + a)
    (hc : c < a * e / (d + a)) (hD : 0 ≤ D)
    (h : ∀ n r : ℕ, 4 ≤ n → 1 ≤ r → 2 * r ≤ n →
      f n ≤ g r + D * (r : ℝ) ^ d * (n : ℝ) ^ (-e)) :
    Decays f c := by
  obtain ⟨A, hA, hg⟩ := hg
  have hc' : c < a * (e / (d + a)) := by rwa [← mul_div_assoc]
  have ht := (div_lt_one (by positivity : 0 < d + a)).mpr he'
  have hcost : (a + d) * (e / (d + a)) ≤ e := by rw [add_comm]; field_simp; exact le_rfl
  have hh := balance ha hd.le (by positivity) ht hcost hc' 1 2
  apply of_eventually (C := A * 2 ^ a + D) (by positivity)
  filter_upwards [hh, eventually_ge_atTop 4] with n hn hn'
  obtain ⟨r, hr, hrn, hbal⟩ := hn
  refine (h n r hn' hr hrn).trans ?_
  rw [mul_assoc D, add_mul, mul_assoc A]
  exact add_le_add ((hg r hr).trans (mul_le_mul_of_nonneg_left hbal.power hA.le))
    (mul_le_mul_of_nonneg_left hbal.noLog hD)

/-- Take both exponents up to their respective thresholds. No uniformity in the
constants as the thresholds are approached is needed. -/
theorem local_transfer_all {g : ℕ → ℝ} (ha : 0 < a) (hd : 0 < d) (he : e ≤ d)
    (hc : 0 < c) (hc' : c < a * e / (d + a))
    (hg : ∀ k : ℝ, 0 < k → k < a → Decays g k)
    (h : ∀ u : ℝ, 0 < u → u < e → ∃ D : ℝ, 0 ≤ D ∧
      ∀ n r : ℕ, 4 ≤ n → 1 ≤ r → 2 * r ≤ n →
        f n ≤ g r + D * (r : ℝ) ^ d * (n : ℝ) ^ (-u)) :
    Decays f c := by
  rw [lt_div_iff₀ (by positivity)] at hc'
  have hgap : c * (d + a) / a < e := (div_lt_iff₀ ha).mpr (by linarith)
  obtain ⟨u, hu, hu'⟩ := exists_between hgap
  have hu0 : 0 < u := lt_trans (by positivity) hu
  rw [div_lt_iff₀ ha] at hu
  have hcu : c < u := by
    apply lt_of_mul_lt_mul_right _ ha.le
    nlinarith [mul_pos hc hd]
  have hgap' : c * d / (u - c) < a := (div_lt_iff₀ (sub_pos.mpr hcu)).mpr (by linarith)
  obtain ⟨k, hk, hk'⟩ := exists_between hgap'
  have hk0 : 0 < k := lt_trans (div_pos (mul_pos hc hd) (sub_pos.mpr hcu)) hk
  rw [div_lt_iff₀ (sub_pos.mpr hcu)] at hk
  obtain ⟨D, hD, hbound⟩ := h u hu0 hu'
  exact local_transfer (hg k hk0 hk') hk0 hd hu0 (by linarith)
    ((lt_div_iff₀ (by positivity)).mpr (by linarith)) hD hbound

end StatMech.RandomCurrent.Rates
