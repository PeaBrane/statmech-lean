module

public import StatMech.FK.Tiles.LeafEvents

/-!
# Uniform costs of the two terminal slit tests

The tip and fragment tests need separate bounds even when their combined loss is small.
Take the larger parity cost for each test and retain the change of law for the joint tip
mean. The original prices remain inside the products and need no uniform bound.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

/-- Joint threshold for a reference exponent at most `H` and at most `J` slits.
The zero in each parity maximum allows fewer than `J` occurrences. -/
def slitCost (lam c k : ℝ) (H J : ℕ) (t f : Bool → ℝ) : ℝ :=
  let W := H * log (2 * cos lam)
  let tip := fun b ↦ 2 * c + 2 * (W + t b)
  let fragment := fun b ↦ W + f b
  max 0 (max (W + J * max 0 (max (tip false) (tip true)))
    (2 * log (2 * cos lam) + k + J * max 0 (max (fragment false) (fragment true))))

variable {M r h H J : ℕ} {R : Finset (WallInterval M)} {a : WallInterval M → SlitCopy M}
  {lam c k L : ℝ} {t f : Bool → ℝ}

private theorem parity_sum_le (hR : R.card ≤ J) {u v : Bool → ℝ} (hu : ∀ b, u b ≤ v b) :
    ∑ s ∈ R, u (a s).odd ≤ J * max 0 (max (v false) (v true)) := by
  have bound (b) : u b ≤ max 0 (max (v false) (v true)) := by
    refine (hu b).trans (le_trans ?_ (le_max_right _ _))
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hs := sum_le_card_nsmul R (fun s ↦ u (a s).odd) _ fun s _ ↦ bound (a s).odd
  rw [nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (le_max_left _ _))

namespace CopyRecord.Census

/-- The logarithmic costs in `tests` are separately bounded, including the reference
factor multiplying the tip mean. Both costs use the same census. -/
theorem losses_le (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hh : h ≤ H) (hR : R.card ≤ J) :
    h * log (2 * cos lam) + tipLoss lam c h R a t ≤ slitCost lam c k H J t f ∧
    fragmentLoss lam k h R a f ≤ slitCost lam c k H J t f := by
  have hd : 1 ≤ 2 * cos lam := by
    have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
    rw [cos_pi_div_three] at hc
    linarith
  have hW := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (log_nonneg hd)
  have tips : tipLoss lam c h R a t =
      ∑ s ∈ R, (2 * c + 2 * (h * log (2 * cos lam) + t (a s).odd)) := by
    rw [tipLoss, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [tips, fragmentLoss, slitCost]
  constructor
  · refine le_trans (add_le_add hW ?_) ((le_max_left _ _).trans (le_max_right _ _))
    exact parity_sum_le (a := a) hR fun b ↦ add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hW le_rfl) (by norm_num))
  · refine le_trans (add_le_add le_rfl ?_) ((le_max_right _ _).trans (le_max_right _ _))
    exact parity_sum_le (a := a) hR fun b ↦ add_le_add hW le_rfl

variable [NeZero M] {E D : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {xs : List (FeatureLog M)} {z : CopyRecord E D G T F xs} {cap : Flag M → Flag M}

private theorem reference_size {S : ℕ} (hS : D.sites.card + 1 ≤ S) (hR : 2 * R.card ≤ S) :
    2 + 2 * R.card + #{g | D.Mark g} / 2 ≤ 2 + S + S / 2 := by
  rw [Diagram.sites, card_disjSum] at hS
  have hm : (univ.filter D.Mark).card ≤ S := by omega
  exact Nat.add_le_add (Nat.add_le_add_left hR 2) (Nat.div_le_div_right hm)

/-- The two price fields of `LeafEvents` at any common budget above the threshold.
The reference exponent and the number of intervals may vary within their bounds. -/
theorem slit_tests (hc : z.Census r R a) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hD : D.Regular r) (hcap : D.Caps cap) (href : 2 + 2 * R.card + #{g | D.Mark g} / 2 ≤ h)
    (hh : h ≤ H) (hR : R.card ≤ J) (hL : slitCost lam c k H J t f ≤ L)
    (d : SlitEstimates D lam c k r h cap (checker hD.even 0) R a T F t f) :
    D.bondMean lam cap (checker hD.even 0)
        (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
      (∏ s ∈ R, ∏ b, exp (T ((a s).tipOrigin s b))) * exp L ∧
    D.fkSum lam cap (checker hD.even 0) univ 1 ≤
      (2 * cos lam) ^ D.loops cap (checker hD.even 0) *
        ((∏ s ∈ R, exp (F (a s).origin)) * exp L * (empty M).loopMass lam id 1) := by
  obtain ⟨ht, hf⟩ := hc.tests h₀ h₁ hD hcap href d
  rw [hc.tip_prices] at ht
  rw [hc.fragment_prices] at hf
  obtain ⟨htip, hfrag⟩ := losses_le (a := a) (c := c) (k := k) (t := t) (f := f) h₀ h₁ hh hR
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  constructor
  · exact ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (htip.trans hL))
      (prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ (exp_pos _).le))
  exact hf.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hfrag.trans hL))
      (prod_nonneg fun _ _ ↦ (exp_pos _).le))
    ((empty M).loopMass_one_pos id h₀ h₁).le) (by positivity))

open Occupation

/-- Assemble the event witness for a terminal summand from its transported census.
The remaining local tests use the same cap and cost as the two slit tests. -/
theorem leafEvents {S B : ℕ} {C δ P Q : ℝ} (hc : z.Census r R a)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (regular : D.Regular r) (caps : D.Caps cap)
    (siteCount : D.sites.card + 1 ≤ S) (slitCount : 2 * R.card ≤ S)
    (hL : slitCost lam c k (2 + S + S / 2) (S / 2) t f ≤ L)
    (d : SlitEstimates D lam c k r (2 + S + S / 2) cap (checker regular.even 0) R a T F t f)
    (shells : D.LeafShellTails lam cap (checker regular.even 0) r (leafShellRate lam S) C)
    (barrier : ∀ i ∈ D.sites, Barrier (D.network cap (checker regular.even 0))
      (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) (D.siteSupport r i) (siteBox r i)ᶜ (exp L))
    (passage : ∀ centers : Fin J → Tile M,
      (∀ g, D.wall g ∨ D.string g ≠ 0 → ∃ j, Near (B * r) (centers j) g.1) →
      ∀ i (l : ℕ), D.bondMean lam cap (checker regular.even 0)
        (fun τ ↦ if l ≤ D.patchCount (patchGrid B r centers i) τ then 1 else 0) ≤
        exp L * exp (-((PassageCover.rate lam δ (patchGridCount B J) + log 2) * l)))
    (mark : ∀ g, D.Mark g → D.bondMean lam cap (checker regular.even 0)
      (D.siteFactor lam r (.inl g)) ≤ exp (D.markCost lam P Q g + L))
    (point : ∀ v, D.Point v → D.bondMean lam cap (checker regular.even 0)
      (D.siteFactor lam r (.inr v)) ≤ exp (G (D.charge v) + L)) :
    LeafEvents D lam C L δ P Q G T F S B J r R a regular cap := by
  obtain ⟨ht, hf⟩ := hc.slit_tests h₀ h₁ regular caps (reference_size siteCount slitCount)
    le_rfl (by omega) hL d
  exact ⟨caps, siteCount, slitCount, shells, barrier, passage, mark, point, ht, hf⟩

end CopyRecord.Census

/-- Choose one nonnegative budget before the torus, radius, diagrams, cap and prices.
The two cardinality bounds in `LeafEvents` suffice for the reference exponent used
by `LeafTests.data`. The same estimates work after increasing the budget. -/
theorem uniform_slit_tests (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (c k : ℝ) (S : ℕ)
    (t f : Bool → ℝ) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ {L : ℝ}, L₀ ≤ L →
      ∀ {M : ℕ} [NeZero M] {E D : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
        {r : ℕ} {R : Finset (WallInterval M)} {a : WallInterval M → SlitCopy M}
        {xs : List (FeatureLog M)} {z : CopyRecord E D G T F xs} {cap : Flag M → Flag M}
        (hD : D.Regular r), D.Caps cap → z.Census r R a → D.sites.card + 1 ≤ S →
        2 * R.card ≤ S →
        SlitEstimates D lam c k r (2 + S + S / 2) cap (checker hD.even 0) R a T F t f →
        D.bondMean lam cap (checker hD.even 0)
            (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
          (∏ s ∈ R, ∏ b, exp (T ((a s).tipOrigin s b))) * exp L ∧
        D.fkSum lam cap (checker hD.even 0) univ 1 ≤
          (2 * cos lam) ^ D.loops cap (checker hD.even 0) *
            ((∏ s ∈ R, exp (F (a s).origin)) * exp L * (empty M).loopMass lam id 1) := by
  refine ⟨slitCost lam c k (2 + S + S / 2) (S / 2) t f, le_max_left _ _, ?_⟩
  intro L hL M _ E D G T F r R a xs z cap hD hcap hc hS hR d
  exact hc.slit_tests h₀ h₁ hD hcap (CopyRecord.Census.reference_size hS hR)
    le_rfl (by omega) hL d

end StatMech.Tiles.Diagram
