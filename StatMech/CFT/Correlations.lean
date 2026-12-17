module

public import StatMech.CFT.ThreeState
public import StatMech.Analysis.GenericLine

/-! A conditional uniqueness test for complex three-state correlations on separated
configurations. The input is the unnormalized chiral factor, before division by any
pair powers. We derive the common degree bound by clearing denominators. -/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech

/-- Taking a positive integer power clears a common denominator in the local exponents. -/
theorem SupportedAt.pow {u : ℂ → ℝ} {z : ℂ} (h : SupportedAt u z) (m : ℕ) :
    SupportedAt (fun w => u w ^ m) z := by
  obtain ⟨hc, f, he, hd, hl⟩ := h
  refine ⟨hc.pow m, fun w => f w ^ m, by rw [norm_pow, he], ?_, ?_⟩
  · exact hd.mono fun w hw => hw.fun_pow m
  · filter_upwards [hl] with w hw
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw m

namespace ThreeState
variable {n : ℕ}

abbrev Correlations := ∀ n : ℕ, (Fin n → Bool) → (Fin n → ℂ) → ℂ

def Agree (F G : Correlations) (k : ℕ) : Prop :=
  ∀ s x, Function.Injective x → F k s x = G k s x

def line (x b : Fin n → ℂ) (w : ℂ) (i : Fin n) := x i + w * b i

def order (s : Fin n → Bool) (p : Fin n × Fin n) : ℤ := if s p.1 = s p.2 then -8 else 2

theorem sum_order (s : Fin n → Bool) :
    (∑ p ∈ pairs n, (order s p : ℝ)) = (n : ℝ) - cost 8 s := by
  rw [pairs, sum_filter, Fintype.sum_prod_type]
  have he (i j : Fin n) : (order s (i,j) : ℝ) = -pair 8 (s i) (s j) := by
    by_cases h : s i = s j <;> norm_num [order, pair, h]
  simp only [cost, he, sub_add_cancel_left, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp

/-- A single-valued chiral length. The factorization can use different local
branches. No global choice of a vector or collision value is required. -/
def Branches (D : (Fin n → ℂ) → ℂ) (x b : Fin n → ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ z ∉ (pairs n).image (collisionTime x b),
    ∃ (d : ℕ) (f : ℂ → EuclideanSpace ℂ (Fin d)) (c : ℂ → Fin d → ℂ),
      (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) ∧
      ∀ᶠ w in 𝓝 z, u w = ‖f w‖ ∧ D (line x b w) = ∑ i, f w i * c w i

/-- Pair estimates on the punctured neighborhoods. The sign convention is that
a positive order allows a pole. At infinity the output is the vacuum. -/
def Bounds (s : Fin n → Bool) (x b : Fin n → ℂ) (u : ℂ → ℝ) : Prop :=
  (∀ z, 0 ≤ u z) ∧
  (∀ p ∈ pairs n, ∃ M : ℝ, ∀ᶠ w in 𝓝[≠] (collisionTime x b p),
    u w ≤ M * ‖w - collisionTime x b p‖ ^ (-(order s p : ℝ) / 15)) ∧
  ∃ K : ℝ, ∀ᶠ w in cocompact ℂ, u w ≤ K * ‖w‖ ^ (-(n : ℝ) / 15)

theorem origin_regular {x b : Fin n → ℂ} (hx : Function.Injective x)
    (hb : Function.Injective b) : (0 : ℂ) ∉ (pairs n).image (collisionTime x b) := by
  rintro h
  obtain ⟨⟨i,j⟩, hp, h0⟩ := mem_image.mp h
  have hij : i < j := (mem_filter.mp hp).2
  exact (div_ne_zero (sub_ne_zero.mpr (hx.ne hij.ne')) (sub_ne_zero.mpr (hb.ne hij.ne))) h0

theorem local_clearing {u : ℂ → ℝ} (hu : ∀ z, 0 ≤ u z) {z : ℂ} {e : ℤ} {M : ℝ}
    (h : ∀ᶠ w in 𝓝[≠] z, u w ≤ M * ‖w - z‖ ^ (-(e : ℝ) / 15)) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, u w ^ 15 * ‖w - z‖ ^ e ≤ C := by
  refine ⟨max (u z ^ 15 * ‖z - z‖ ^ e) (M ^ 15), ?_⟩
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with w hw
  by_cases he : w = z
  · subst w
    exact le_max_left _ _
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hpow := pow_le_pow_left₀ (hu w) (hw he) 15
  apply le_trans _ (le_max_right _ _)
  apply (mul_le_mul_of_nonneg_right hpow (zpow_nonneg hp.le e)).trans
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (15 : ℝ) ≠ 0), Real.rpow_neg hp.le, Real.rpow_intCast,
    mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hp.ne'), mul_one]

/-- The two local exponents and the vacuum homogeneity force the difference to
vanish at the base configuration. No normalized line witness is an input. -/
theorem vanish_on_line (hn : 2 < n) {s : Fin n → Bool} {x b : Fin n → ℂ}
    (hx : Function.Injective x) (hb : Function.Injective b)
    (ha : Set.InjOn (collisionTime x b) ↑(pairs n))
    {D : (Fin n → ℂ) → ℂ} {u : ℂ → ℝ} (h : Branches D x b u) (hu : Bounds s x b u) :
    D x = 0 := by
  obtain ⟨hnn, hc, K, hK⟩ := hu
  by_contra hd
  have h0 := origin_regular hx hb
  have hp : 0 < u 0 := by
    obtain ⟨d, f, c, _, he⟩ := h 0 h0
    obtain ⟨hf, hD⟩ := he.self_of_nhds
    rw [hf, norm_pos_iff]
    intro hz
    have hline : line x b 0 = x := by funext i; simp [line]
    apply hd
    simpa [hline, hz] using hD
  have hdeg : 0 ≤ -(n : ℝ) + ∑ p ∈ pairs n, (order s p : ℝ) := by
    refine divisor_exponent_nonneg (pairs n) (collisionTime x b) (order s) ha
      (u := fun z => u z ^ 15) (fun w => pow_nonneg (hnn w) _) ?_ ?_
      ⟨0, h0, pow_pos hp 15⟩ (K := K ^ 15) ?_
    · intro w hw
      obtain ⟨d, f, c, hd', he⟩ := h w hw
      exact (SupportedAt.of_local_norm hd' (he.mono fun _ e => e.1)).pow 15
    · intro p hmem
      obtain ⟨M, hm⟩ := hc p hmem
      exact local_clearing hnn hm
    · filter_upwards [hK] with w hw
      have hpow := pow_le_pow_left₀ (hnn w) hw 15
      rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_ofNat,
        div_mul_cancel₀ _ (by norm_num : (15 : ℝ) ≠ 0)] at hpow
      exact hpow
  rw [sum_order] at hdeg
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n from hn)
  nlinarith [cost_identity 8 s, sq_nonneg (∑ i, sign (s i))]

/-- Two complex correlation hierarchies with the same low moments agree at
all distinct configurations, provided the indicated local factorization and
estimates follow from the lower moments. No condition is imposed on diagonals. -/
theorem correlations_unique (F G : Correlations) (base : ∀ k ≤ 2, Agree F G k)
    (channels : ∀ k > 2, (∀ j < k, Agree F G j) →
      ∀ (s : Fin k → Bool) (x b : Fin k → ℂ), Function.Injective x →
      Function.Injective b → Set.InjOn (collisionTime x b) ↑(pairs k) →
      ∃ u, Branches (fun y => F k s y - G k s y) x b u ∧ Bounds s x b u) :
    ∀ k, Agree F G k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ 2
    · exact base k hk
    intro s x hx
    obtain ⟨b, hb, ha⟩ := generic_line x hx
    obtain ⟨u, h, hu⟩ := channels k (lt_of_not_ge hk) ih s x b hx hb ha
    exact sub_eq_zero.mp (vanish_on_line (lt_of_not_ge hk) hx hb ha h hu)

end ThreeState
end StatMech
