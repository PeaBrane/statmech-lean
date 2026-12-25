module

public import StatMech.FK.Continuity.Torus
public import StatMech.FK.Continuity.Leave
public import StatMech.FK.Continuity.TwoArms
public import StatMech.FK.Plane.Window

/-!
# Large boxes have an arm

If the wired measure has an infinite cluster, then a large box is joined to the outside with
probability close to one, in every finite volume that contains a larger box. This holds for the
wired law by a second moment, and for the free law by the inequality of Wu and Yang.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
open StatMech.Network
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {F : Finset Pt} {q : ℝ} {L : ℕ}

theorem card_box (z : Pt) (u : ℕ) : #(box z u) = (2 * u + 1) ^ 2 := by
  rw [box, card_rect, sq]
  congr 1 <;> omega

theorem exists_subset_box (Λ : Finset Pt) : ∃ r : ℕ, Λ ⊆ box 0 r := by
  refine ⟨Λ.sup fun x ↦ univ.sup fun i ↦ (x i).natAbs, fun x hx ↦ mem_box.mpr fun i ↦ ?_⟩
  have h₁ := le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)
  have h₂ := le_sup (f := fun x : Pt ↦ univ.sup fun i ↦ (x i).natAbs) hx
  rw [Pi.zero_apply, sub_zero, Int.abs_eq_natAbs]
  exact_mod_cast h₁.trans h₂

/-- **Large boxes have an arm in the wired law.** -/
theorem exists_wired_arm (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hq : 1 ≤ q) (h : 0 < wiredTheta J q (zero_lt_one.trans_le hq) 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ r : ℕ, ∀ u ≥ u₀, ∀ (z : Pt) (Δ : Finset Pt), box z (u + r) ⊆ Δ →
      1 - chance (wiredBox J q (zero_lt_one.trans_le hq) Δ) (fun A ↦ ∃ y : Δ,
        y.val ∈ (box z u : Set Pt) ∧ (wiredBoxNet Δ).Linked A (some y) none) ≤ δ := by
  have hq₀ := zero_lt_one.trans_le hq
  set θ := wiredTheta J q hq₀ 0
  have hθ (x : Pt) : wiredTheta J q hq₀ x = θ := by
    have := hF.wiredTheta_add hq₀ 0 x
    rwa [zero_add] at this
  set t := min 1 (δ / 6)
  have ht : 0 < t := by positivity
  obtain ⟨Λ₀, h₀, hΛ₀⟩ := exists_wiredArm_lt (J := J) hq₀ (show θ < θ * (1 + t) by nlinarith)
  obtain ⟨r, hr⟩ := exists_subset_box Λ₀
  set K : ℕ := (2 * (2 * r + L) + 1) ^ 2 with hK
  obtain ⟨u₀, hu₀⟩ := exists_nat_ge (2 * K / (θ ^ 2 * δ))
  refine ⟨u₀, r, fun u hu z Δ hΔ ↦ ?_⟩
  set w := wiredArm J q hq₀ 0 Λ₀
  have hw : 0 ≤ w := chance_nonneg _ _
  let Λ (x : Pt) : Finset Pt := Λ₀.image (· + x)
  have hxΛ (x : Pt) : x ∈ Λ x := mem_image.mpr ⟨0, h₀, zero_add x⟩
  have hΛx {x y : Pt} (hy : y ∈ Λ x) (i : Fin 2) : |y i - x i| ≤ r := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have h₁ := mem_box.mp (hr ha) i
    rw [Pi.zero_apply, sub_zero] at h₁
    rwa [Pi.add_apply, add_sub_cancel_right]
  have hΛ (x : Pt) : wiredArm J q hq₀ x (Λ x) = w := by
    have h₁ := hF.wiredArm_add hq₀ x h₀
    rw [zero_add] at h₁
    convert h₁
  have hΛΔ {x : Pt} (hx : x ∈ box z u) : Λ x ⊆ Δ := fun y hy ↦ hΔ (mem_box.mpr fun i ↦ by
    have h₁ := abs_le.mp (hΛx hy i)
    have h₂ := abs_le.mp (mem_box.mp hx i)
    rw [abs_le]
    push_cast
    omega)
  set s := box z u
  have hs : #s = (2 * u + 1) ^ 2 := card_box z u
  have hs₀ : (0 : ℝ) < #s := by
    rw [hs]
    positivity
  set μ := wiredBox J q hq₀ Δ
  have h₁ := sq_mul_chance_none_le μ s (fun x ↦ ToOutside x Δ) h.le fun x hx ↦ by
    rw [← hθ x]
    exact wiredTheta_le_wiredArm hq₀ (hΛΔ hx (hxΛ x))
  -- Pairs at a large distance are almost independent, and there are few other pairs.
  have h₂ : ∀ x ∈ s, ∑ y ∈ s, chance μ (fun ω ↦ ToOutside x Δ ω ∧ ToOutside y Δ ω) ≤
      #s * w ^ 2 + K := by
    intro x hx
    rw [← sum_filter_add_sum_filter_not s (fun y ↦ y ∈ box x (2 * r + L)), add_comm]
    refine add_le_add ?_ ?_
    · refine (sum_le_sum fun y hy ↦ (?_ : _ ≤ w ^ 2)).trans ?_
      · obtain ⟨hy, hxy⟩ := mem_filter.mp hy
        obtain ⟨i, hi⟩ : ∃ i, ((2 * r + L : ℕ) : ℤ) < |y i - x i| := by
          by_contra! h₃
          exact hxy (mem_box.mpr h₃)
        push_cast at hi
        have hfar {a b : Pt} (ha : a ∈ Λ x) (hb : b ∈ Λ y) : (L : ℤ) < |a i - b i| := by
          have h₃ := abs_le.mp (hΛx ha i)
          have h₄ := abs_le.mp (hΛx hb i)
          rcases abs_cases (y i - x i) with h₅ | h₅ <;>
            rcases abs_cases (a i - b i) with h₆ | h₆ <;> omega
        have h₃ := chance_two_arms_le hF.summable hq (hxΛ x) (hxΛ y) (hΛΔ hx) (hΛΔ hy)
          (disjoint_left.mpr fun a ha hb ↦ by
            have h₃ := hfar ha hb
            rw [sub_self, abs_zero] at h₃
            omega) fun a ha b hb ↦ by
              by_contra h₃
              exact (hfar ha hb).not_ge (hL a b h₃ i)
        rwa [hΛ, hΛ, ← sq] at h₃
      · rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (sq_nonneg _)
    · refine (sum_le_sum fun y _ ↦ chance_le_one _ _).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one, hK, ← card_box x]
      exact_mod_cast card_le_card fun y hy ↦ (mem_filter.mp hy).2
  have h₃ : 1 - chance μ (fun A ↦ ∃ y : Δ, y.val ∈ (s : Set Pt) ∧
      (wiredBoxNet Δ).Linked A (some y) none) = chance μ fun ω ↦ ∀ x ∈ s, ¬ ToOutside x Δ ω := by
    rw [← chance_not]
    refine congrArg _ (funext fun A ↦ propext ?_)
    constructor
    · rintro h₃ x hx ⟨y, rfl, h₄⟩
      exact h₃ ⟨y, hx, h₄⟩
    · rintro h₃ ⟨y, hy, h₄⟩
      exact h₃ y.val hy ⟨y, rfl, h₄⟩
  rw [h₃]
  set P := chance μ fun ω ↦ ∀ x ∈ s, ¬ ToOutside x Δ ω
  have h₄ : (θ * #s) ^ 2 * P ≤ #s * (#s * w ^ 2 + K) - (θ * #s) ^ 2 := by
    refine h₁.trans (sub_le_sub_right ((sum_le_sum h₂).trans_eq ?_) _)
    rw [sum_const, nsmul_eq_mul]
  have h₅ : w ^ 2 ≤ θ ^ 2 * (1 + δ / 2) := by
    have h₆ : w ^ 2 ≤ (θ * (1 + t)) ^ 2 := pow_le_pow_left₀ hw hΛ₀.le 2
    have h₇ : t ≤ 1 := min_le_left _ _
    have h₈ : t ≤ δ / 6 := min_le_right _ _
    refine h₆.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith
  have h₆ : (K : ℝ) ≤ #s * (θ ^ 2 * (δ / 2)) := by
    have h₇ : (u₀ : ℝ) ≤ #s := by
      rw [hs]
      exact_mod_cast (by nlinarith : u₀ ≤ (2 * u + 1) ^ 2)
    have h₈ := (div_le_iff₀ (by positivity)).mp (hu₀.trans h₇)
    linarith
  have h₇ : (θ * #s) ^ 2 * P ≤ (θ * #s) ^ 2 * δ := by
    refine h₄.trans ?_
    have h₈ := mul_le_mul_of_nonneg_left h₅ (sq_nonneg (#s : ℝ))
    have h₉ := mul_le_mul_of_nonneg_left h₆ hs₀.le
    nlinarith
  exact le_of_mul_le_mul_left h₇ (by positivity)

/-- The points of `D` close to a point outside `D`. -/
def edge (L : ℕ) (D : Finset Pt) : Set Pt := {y | y ∈ D ∧ ¬ box y L ⊆ D}

/-- **Large boxes have an arm in the free law.** -/
theorem exists_free_arm (hF : FiniteRange J F) (hL : ∀ x y, J s(x, y) ≠ 0 → ∀ i, |x i - y i| ≤ L)
    (hq : 1 ≤ q) (hq₂ : q < 2) (h : 0 < wiredTheta J q (zero_lt_one.trans_le hq) 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ u₀ r : ℕ, ∀ u ≥ u₀, ∀ (z : Pt) (D : Finset Pt), box z (u + r) ⊆ D →
      pr J hq D (fun ω ↦ ¬ Meet D (box z u) (edge L D) ω) ≤ δ := by
  set κ := ((2 - q) / 500) ^ 2
  have hκ : 0 < κ := pow_pos (by linarith) 2
  obtain ⟨u₀, r, h₁⟩ := exists_wired_arm hF hL hq h (δ := δ ^ κ⁻¹) (Real.rpow_pos_of_pos hδ _)
  refine ⟨u₀, r + L, fun u hu z D hD ↦ ?_⟩
  let Λ : Finset Pt := D.filter fun y ↦ box y L ⊆ D
  have hzΛ : box z (u + r) ⊆ Λ := fun y hy ↦ by
    have h₂ := mem_box.mp hy
    refine mem_filter.mpr ⟨hD (box_mono (by omega) hy), fun x hx ↦ hD (mem_box.mpr fun i ↦ ?_)⟩
    have h₃ := abs_le.mp (h₂ i)
    have h₄ := abs_le.mp (mem_box.mp hx i)
    rw [abs_le]
    push_cast at h₃ ⊢
    omega
  have h₂ := free_apart_le (J := J) hq hq₂ (filter_subset _ D : Λ ⊆ D) (fun y hy z hz ↦
    (mem_filter.mp hy).2 (mem_box.mpr fun i ↦ by
      rw [abs_sub_comm]
      exact hL y z hz.ne' i)) (box z u) (coe_subset.mpr ((box_mono (by omega)).trans hzΛ))
  have h₃ := h₁ u hu z Λ hzΛ
  rw [pr_not]
  refine le_trans (sub_le_sub_left ?_ 1) (h₂.trans ((Real.rpow_le_rpow
    (sub_nonneg.mpr (chance_le_one _ _)) h₃ hκ.le).trans_eq (Real.rpow_inv_rpow hδ.le hκ.ne')))
  refine chance_mono _ fun A ⟨x, y, hx, hy, h₄⟩ ↦ ⟨x.val, hx, y.val, ⟨y.property, fun h₅ ↦
    hy (mem_filter.mpr ⟨y.property, h₅⟩)⟩, (linked_iff (S := D) fun e ↦ ?_).mp h₄⟩
  exact ⟨fun he ↦ ⟨he, Subtype.property _, Subtype.property _⟩, And.left⟩

end StatMech.FKDomain
