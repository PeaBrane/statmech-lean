module

public import StatMech.FK.Tiles.Joint
public import StatMech.FK.Tiles.JointMoments
public import StatMech.FK.Tiles.SurfaceBudget

/-!
# Terminal estimates with one choice of caps

We use one checkerboard FK law per summand for the local and surface estimates. The
comparison with the capped law costs two factors for a collar and one for a marginal.
The exponent of the polynomial moment bound is fixed before the passage tail rate.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {E D : Diagram M} {cap : Flag M → Flag M}
  {lam C L A δ K P Q : ℝ} {G : ℝ → ℝ} {T F : Flag M → ℝ} {S B J n r : ℕ}

/-- Tests on a single terminal diagram. The two price products refer to occurrences in
the same record. In the fragment test the reference smoothing contributes its own factor
to the unnormalised FK partition. The choice of caps precedes the supporting boxes. -/
structure LeafTests (E D : Diagram M) (lam C L δ P Q : ℝ) (G : ℝ → ℝ) (T F : Flag M → ℝ)
    (S B J r : ℕ) (cap : Flag M → Flag M) where
  regular : D.Regular r
  caps : D.Caps cap
  siteCount : D.sites.card + 1 ≤ S
  tipCount : D.tipEnds.card ≤ S
  shells : D.LeafShellTails lam cap (checker regular.even 0) r (leafShellRate lam S) C
  collar : ∀ i ∈ D.sites, D.TraceBound lam cap (checker regular.even 0) (siteBox r i)ᶜ
    (D.siteFactor lam r i) (exp L * D.bondMean lam cap (checker regular.even 0)
      (D.siteFactor lam r i))
  passage : ∀ centers : Fin J → Tile M,
    (∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1) →
    ∀ i (k : ℕ), D.bondMean lam cap (checker regular.even 0)
      (fun τ ↦ if k ≤ D.patchCount (patchGrid B r centers i) τ then 1 else 0) ≤
      exp L * exp (-((PassageCover.rate lam δ (patchGridCount B J) + log 2) * k))
  mark : ∀ f, D.Mark f → D.bondMean lam cap (checker regular.even 0)
    (D.siteFactor lam r (.inl f)) ≤ exp (D.markCost lam P Q f + L)
  point : ∀ v, D.Point v → D.bondMean lam cap (checker regular.even 0)
    (D.siteFactor lam r (.inr v)) ≤ exp (G (D.charge v) + L)
  labels : List (FeatureLog M)
  copies : CopyRecord E D G T F labels
  tip : D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤ CopyRecord.prices copies.tips T * exp L
  fragment : D.fkSum lam cap (checker regular.even 0) univ 1 ≤
    (2 * cos lam) ^ D.loops cap (checker regular.even 0) *
      (CopyRecord.prices copies.fragments F * exp L * (empty M).loopMass lam id 1)

/-- Remove the reference weight before dividing by the empty loop partition. -/
theorem Reference.loopRatio_le_of_fkSum {σ : Tile M → Bool} {h : ℕ} {Z : ℝ}
    (ref : D.Reference cap σ h) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hf : D.fkSum lam cap σ univ 1 ≤
      (2 * cos lam) ^ D.loops cap σ * (Z * (empty M).loopMass lam id 1)) :
    D.loopRatio lam cap 1 ≤ Z := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have counts := loop_count_bounds ref.wall ref.caps ref.bound
  have lower := (D.loopMass_fkSum_bounds cap σ h₀ h₁ (fun W ↦ (counts W).1)
    (fun W ↦ (counts W).2) 1 (fun _ ↦ zero_le_one)).1
  exact (div_le_iff₀ ((empty M).loopMass_one_pos id h₀ h₁)).mpr
    ((mul_le_mul_iff_right₀ (by positivity : 0 < (2 * cos lam) ^ D.loops cap σ)).mp
      (lower.trans hf))

/-- Logarithmic loss of one change of law, uniform in the slit lengths and the period. -/
def leafReferenceLoss (lam : ℝ) (S : ℕ) : ℝ :=
  ((2 + S + S / 2 : ℕ) : ℝ) * log (2 * cos lam)

/-- The unweighted slit price in loop units implies the FK fragment test with one
additional uniform comparison loss. The reference loop count itself can grow. -/
theorem Reference.fkSum_le_of_loopRatio {σ : Tile M → Bool} {Z : ℝ}
    (ref : D.Reference cap σ (2 + S + S / 2)) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hf : D.loopRatio lam cap 1 ≤ Z * exp L) :
    D.fkSum lam cap σ univ 1 ≤ (2 * cos lam) ^ D.loops cap σ *
      (Z * exp (leafReferenceLoss lam S + L) * (empty M).loopMass lam id 1) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have counts := loop_count_bounds ref.wall ref.caps ref.bound
  have upper := (D.loopMass_fkSum_bounds cap σ h₀ h₁ (fun W ↦ (counts W).1)
    (fun W ↦ (counts W).2) 1 (fun _ ↦ zero_le_one)).2
  have hm := (div_le_iff₀ ((empty M).loopMass_one_pos id h₀ h₁)).mp hf
  refine upper.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)).trans_eq ?_)
  rw [exp_add, leafReferenceLoss, exp_nat_mul, exp_log (by positivity)]
  rw [mul_left_comm, ← mul_assoc _ (Z * exp L), mul_left_comm _ Z]

/-- The first threshold depends only on the prefactor of the raw shell tails. -/
def leafExponent (C : ℝ) : ℝ := max 0 ((log 2)⁻¹ * log (2 * C))

/-- A common additive budget for the moments, collars, passages and prices.
`S` bounds the number of sites plus one and the number of tips, while `J` counts boxes. -/
def leafConstant (lam L : ℝ) (S B J : ℕ) : ℝ :=
  let W := leafReferenceLoss lam S
  max 0 (max (log (1 + S * exp (leafShellLoss lam S)) + W)
    (max (S * (W + (W + L)))
      (max (log (1 + patchGridCount B J * (2 * exp (W + L)))) (W + L + L))))

/-- Each supporting cover gives the same cap and comparison exponent. -/
theorem LeafTests.data (z : LeafTests E D lam C L δ P Q G T F S B J r cap)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hA : leafExponent C ≤ A) (hK : leafConstant lam L S B J ≤ K)
    (hr : r ≤ n) (room : J * (2 * (B * r) + 1) < M) (centers : Fin J → Tile M)
    (support : ∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1) :
    Nonempty (LeafData lam A δ K n r P Q G D cap (2 + S + S / 2) B centers) := by
  let h := 2 + S + S / 2
  let W := leafReferenceLoss lam S
  have hd : 1 ≤ 2 * cos lam := by
    have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
    rw [cos_pi_div_three] at hc
    linarith
  have hd₀ := zero_lt_one.trans_le hd
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hd)
  have hw : (2 * cos lam) ^ h = exp W := by
    rw [show W = h * log (2 * cos lam) from rfl, exp_nat_mul, exp_log hd₀]
  have hs : D.sites.card ≤ S := Nat.le_of_lt z.siteCount
  rw [sites, card_disjSum] at hs
  have marks : (univ.filter D.Mark).card ≤ S := (Nat.le_add_right _ _).trans hs
  have size : 2 + D.tipEnds.card + #{f | D.Mark f} / 2 ≤ h :=
    Nat.add_le_add (Nat.add_le_add_left z.tipCount 2) (Nat.div_le_div_right marks)
  have gaps := finiteSlits_of_boxes (D := D) centers room fun f hf ↦ support f (.inl hf)
  have ref := slit_reference z.regular z.caps gaps size
  simp only [leafConstant, max_le_iff] at hK
  obtain ⟨-, hm, hc, hp, hz⟩ := hK
  obtain ⟨sq, tips⟩ := bondMean_leaf_moments_of_tails (h := h) (H := h)
    h₀ h₁ hC ((le_max_right _ _).trans hA) hm z.regular hr le_rfl z.siteCount z.tipCount z.shells
  have site {x y : ℝ} (hy : y ≤ exp (x + L)) : (2 * cos lam) ^ h * y ≤ exp (x + K) := by
    rw [hw]
    refine (mul_le_mul_of_nonneg_left hy (exp_pos W).le).trans ?_
    rw [← exp_add, exp_le_exp]
    change W + L + L ≤ K at hz
    linarith
  refine ⟨⟨z.regular, z.caps, size, W + (W + L), ?_, ?_, exp (W + L), (exp_pos _).le,
    ?_, hp, fun f hf ↦ site (z.mark f hf), fun v hv ↦ site (z.point v hv), sq, tips,
    z.copies.surface, z.copies.features lam, ?_⟩⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ W + (W + L))) hc
    exact_mod_cast hs
  · intro i hi η U X hu
    have test := (traceBound_iff h₀ h₁).mp (z.collar i hi) η hu
    rw [hw, exp_add W, exp_add W L, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left test (exp_pos W).le) (exp_pos W).le
  · intro i k
    rw [hw, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.passage centers support i k) (exp_pos W).le
  · refine z.copies.ratio_of_comparisons h₀ h₁ (kT := W + L) ?_
      (ref.loopRatio_le_of_fkSum h₀ h₁ z.fragment) hz
    have hsin := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
    have hcos : 0 < cos lam := by linarith
    refine ref.transfer h₀ h₁ (fun _ ↦ by positivity) ?_
    rw [hw, exp_add, mul_left_comm _ (exp W)]
    exact mul_le_mul_of_nonneg_left z.tip (exp_pos W).le

/-- For a single covered diagram the copy record also supplies the signed charges
required for the lower bounds in (I3). -/
theorem LeafTests.inputs {c₀ : ℝ} (z : LeafTests E D lam C L δ P Q G T F S B J r cap)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hA : leafExponent C ≤ A) (hK : leafConstant lam L S B J ≤ K)
    (radius : 8 ≤ r) (hr : r ≤ n) (room : J * (2 * (B * r) + 1) < M)
    (centers : Fin J → Tile M)
    (support : ∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1)
    (hb : E.FeatureBounds lam c₀ A δ K n P Q G) :
    D.LeafInputs lam r A δ K n cap P Q G (budget lam) := by
  obtain ⟨data⟩ := z.data h₀ h₁ hC hL hA hK hr room centers support
  exact data.inputs radius room support h₀ h₁ hδ hb z.copies.signedCopies

/-- Assemble the terminal condition of a scheme at explicit budget thresholds. -/
theorem atLeaf_of_tests {N : Comb M}
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hA : leafExponent C ≤ A) (hK : leafConstant lam L S B J ≤ K)
    (hr : r ≤ n) (room : J * (2 * (B * r) + 1) < M)
    (tests : ∀ p ∈ N, ∃ cap, Nonempty (LeafTests E p.2 lam C L δ P Q G T F S B J r cap)) :
    AtLeaf lam A δ K n r P Q G B J N := by
  intro p hp centers support
  obtain ⟨cap, ⟨z⟩⟩ := tests p hp
  exact ⟨cap, _, z.data h₀ h₁ hC hL hA hK hr room centers support⟩

/-- **Uniform terminal estimates.** Choose the exponent before the passage loss `δ`,
then the constant before the mesh, torus, prices and caps. One cap per summand works
simultaneously for every covering family of box centres. -/
theorem uniform_atLeaf_of_tests (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 1 ≤ C) (S : ℕ) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (δ L : ℝ) (B J : ℕ), 0 ≤ L →
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {A K : ℝ}, A₀ ≤ A → K₀ ≤ K →
        ∀ {M : ℕ} [NeZero M] {E : Diagram M} {N : Comb M} {P Q : ℝ} {G : ℝ → ℝ}
          {T F : Flag M → ℝ} {n r : ℕ}, r ≤ n → J * (2 * (B * r) + 1) < M →
          (∀ p ∈ N, ∃ cap, Nonempty (LeafTests E p.2 lam C L δ P Q G T F S B J r cap)) →
          AtLeaf lam A δ K n r P Q G B J N := by
  refine ⟨leafExponent C, le_max_left _ _, fun δ L B J hL ↦
    ⟨leafConstant lam L S B J, le_max_left _ _, ?_⟩⟩
  intro A K hA hK M _ E N P Q G T F n r
  exact atLeaf_of_tests h₀ h₁ hC hL hA hK

end StatMech.Tiles.Diagram
