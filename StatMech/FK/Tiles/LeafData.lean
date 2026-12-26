module

public import StatMech.FK.Tiles.BoxGaps
public import StatMech.FK.Tiles.SiteBoxes
public import StatMech.FK.Tiles.PatchGrid
public import StatMech.FK.Tiles.FeatureBudget
public import StatMech.FK.Tiles.TagTransport

/-!
# Leaf estimates from one FK reference

Use the same reference, cap and normalisation for all comparisons at a leaf. The local
hypotheses are FK estimates on the graph of the reference smoothing, with the cost of the
change of measure displayed. The surface comparison uses the empty loop vacuum. Estimates
on the other sign of a charge come from the original diagram and the copy law of the scheme.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M]

/-- Original feature costs, in units of the empty arrow sum. -/
def budget (lam : ℝ) (D : Diagram M) : ℝ := tagCost (vacuumLog lam M) D

/-- The FK estimates still required at one terminal summand. The parameter `h` bounds
the full-occupancy deficit. `surface` is the sum of the fragment and tip contributions.
The factor `(2 * cos lam) ^ h` occurs twice in a collar ratio, once for each law. -/
structure LeafData (lam A δ K : ℝ) (n r : ℕ) (P Q : ℝ) (G : ℝ → ℝ) (D : Diagram M)
    (cap : Flag M → Flag M) (h B : ℕ) {J : ℕ} (centers : Fin J → Tile M) where
  regular : D.Regular r
  caps : D.Caps cap
  size : 2 + D.tipEnds.card + #{f | D.Mark f} / 2 ≤ h
  c : ℝ
  allowance : (#{f | D.Mark f} + #{v | D.Point v} : ℝ) * c ≤ K
  collar : ∀ i ∈ D.sites, ∀ η,
    let S := univ.filter fun W ↦ switchTrace (siteBox r i)ᶜ (switched (checker regular.even 0) W) = η
    let X := D.siteFactor lam r i
    S.Nonempty → (2 * cos lam) ^ h * ((2 * cos lam) ^ h *
      (D.fkSum lam cap (checker regular.even 0) S X /
        D.fkSum lam cap (checker regular.even 0) S 1)) ≤
      exp c * D.bondMean lam cap (checker regular.even 0) X
  C : ℝ
  nonneg : 0 ≤ C
  tails : ∀ i (k : ℕ), (2 * cos lam) ^ h * D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ if k ≤ D.patchCount (patchGrid B r centers i) τ then 1 else 0) ≤
      C * exp (-((PassageCover.rate lam δ (patchGridCount B J) + log 2) * k))
  constant : log (1 + patchGridCount B J * (2 * C)) ≤ K
  mark : ∀ f, D.Mark f → (2 * cos lam) ^ h * D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ arcWeight lam (D.drop lam f) ^ D.arcsOver r τ f) ≤ exp (D.markCost lam P Q f + K)
  point : ∀ v, D.Point v → (2 * cos lam) ^ h * D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ (|cos (lam + D.charge v)| / cos lam) ^ D.loopsAround r τ v) ≤ exp (G (D.charge v) + K)
  square : (2 * cos lam) ^ h * D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ D.localFactor lam r τ ^ 2) ≤ exp (A * log n + K)
  tips : (2 * cos lam) ^ h * exp (-(A * log n + K)) ≤ D.bondMean lam cap (checker regular.even 0)
    (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ)
  surface : ℝ
  features : budget lam D = vacuumLog lam M + (surface + ∑ v with D.Point v, G |D.charge v|)
  ratio : D.loopRatio lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
    exp (surface + K)

/-- The FK comparison, collar product estimate, passage cover, scalar charge budgets
and the change of vacuum together give (I1)–(I4) for a leaf. -/
theorem LeafData.inputs {lam A δ K P Q c₀ : ℝ} {n r h : ℕ} {G : ℝ → ℝ} {D E : Diagram M}
    {cap : Flag M → Flag M}
    {B J : ℕ} {centers : Fin J → Tile M}
    (z : LeafData lam A δ K n r P Q G D cap h B centers)
    (radius : 8 ≤ r) (room : J * (2 * (B * r) + 1) < M)
    (support : ∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ)
    (hb : E.FeatureBounds lam c₀ A δ K n P Q G)
    (hc : ∀ w, D.Point w → ∃ v, E.Point v ∧ (D.charge w = E.charge v ∨ D.charge w = -E.charge v)) :
    D.LeafInputs lam r A δ K n cap P Q G (budget lam) := by
  have hr := z.regular.size
  have grid := passageCover_patchGridOfBoxes radius (by omega) centers support
  have gaps := finiteSlits_of_boxes (D := D) centers room fun f hf ↦ support f (.inl hf)
  have ref := slit_reference z.regular z.caps gaps z.size
  have hsin := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine ⟨capMean_localFactor_le h₀ h₁ z.regular.collarRegions ?_ z.allowance,
    grid.large h₀ h₁ hδ (le_of_eq (Fintype.card_fin _)) z.nonneg ?_ z.constant,
    fun f hf ↦ ref.transfer h₀ h₁ ?_ (z.mark f hf),
    fun v hv ↦ ref.transfer h₀ h₁ ?_ (z.point v hv),
    ref.transfer h₀ h₁ (fun _ ↦ sq_nonneg _) z.square,
    hb.mark_ge D, hb.point_ge D hc, ?_, ?_⟩
  · exact fun i hi ↦ ref.collar h₀ h₁ (D.siteFactor_nonneg h₀ h₁ r i) (z.collar i hi)
  · exact fun i k ↦ ref.transfer h₀ h₁ (fun τ ↦ by split <;> simp) (z.tails i k)
  · intro τ
    unfold arcWeight
    positivity
  · intro τ
    positivity
  · let X := fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2 * cos lam) ^ h)).mp
      (z.tips.trans (ref.comparison h₀ h₁ X (fun _ ↦ by unfold X; positivity)).2)
  · rw [z.features, leafBaseline_iff D cap h₀ h₁]
    rw [add_right_comm z.surface, exp_add (z.surface + K)]
    exact mul_le_mul_of_nonneg_right z.ratio (exp_pos _).le

end StatMech.Tiles.Diagram
