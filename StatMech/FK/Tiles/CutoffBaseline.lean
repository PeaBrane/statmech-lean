module

public import StatMech.FK.Tiles.BaselineTest
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Separate cutoff boxes for the original insertion

Count each loop or tip arc only if the whole raw strand lies inside its own square.
For the lower comparison, read the switches from a single probability space. The collar
tests concern its finite marginal, with the enlarged square chosen separately at each site.
No comparison to a common diameter cutoff or a tilted torus law is used.
-/

@[expose] public section
noncomputable section
open Finset Real Classical MeasureTheory
namespace StatMech.Tiles

namespace PlaneTrace

open LocalLaw

/-- Copy the plane switches in a finite union of windows to the torus. Unused tiles
are filled by false. The projection must be injective to recover the input. -/
def cutoffReading (M : ℕ) (U : Finset (ℤ × ℤ)) (ω : Plane) : Tile M → Bool :=
  Function.extend (fun x : ↥U ↦ tile M x.val) (fun x ↦ ω x.val) (fun _ ↦ false)

theorem measurable_cutoffReading (M : ℕ) (U : Finset (ℤ × ℤ)) :
    Measurable (cutoffReading M U) := by
  have hm : Measurable (fun ω : Plane ↦ fun x : ↥U ↦ ω x.val) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply x.val
  exact (measurable_of_finite (fun w : ↥U → Bool ↦
    Function.extend (fun x : ↥U ↦ tile M x.val) w (fun _ ↦ false))).comp hm

/-- Every window is read faithfully once the period exceeds the enclosing diameter. -/
theorem cutoffReading_apply {M m : ℕ} {U : Finset (ℤ × ℤ)} (hu : U ⊆ box m)
    (hM : 2 * m < M) (ω : Plane) {x : ℤ × ℤ} (hx : x ∈ U) :
    cutoffReading M U ω (tile M x) = ω x := by
  have hi : Function.Injective (fun y : ↥U ↦ tile M y.val) :=
    fun _ _ e ↦ Subtype.ext (tile_injOn hM (hu (Subtype.property _)) (hu (Subtype.property _)) e)
  exact hi.extend_apply (fun y ↦ ω y.val) (fun _ ↦ false) ⟨x, hx⟩

end PlaneTrace

namespace Diagram

variable {M r q : ℕ} [NeZero M] {D : Diagram M} {S : Finset (WallInterval M)}
  {lam : ℝ} {u v : ChargeList lam} {ι : Type*} [Fintype ι]
  {P : PolygonRoutes M ι} {a : Fin 4 → Fin 4} {W : Finset (Flag M)}

/-- The actual cutoff square, with the flag's tile as origin at a tip. -/
def cutoffBox (q : ℕ) (i : Tile M ⊕ Flag M) : Finset (Tile M) :=
  univ.filter (Near q (rootCenter i))

/-- The auxiliary strict diameter bound is automatic inside this square. -/
theorem small_of_cutoff {i : Tile M ⊕ Flag M} (h : ∀ f ∈ W, f.1 ∈ cutoffBox q i) :
    Small (2 * q + 1) W := by
  intro f hf g hg
  obtain ⟨x, y, hx, hy, e⟩ := near_add (near_symm (mem_filter.mp (h f hf)).2)
    (mem_filter.mp (h g hg)).2
  exact ⟨x, y, by omega, by omega, e⟩

/-- A loop around the point or an arc across the gap at the specified tip, wholly in
the cutoff box. A strand counts just once even if it crosses the gap repeatedly. -/
def CutoffStrand (D : Diagram M) (q : ℕ) (i : Tile M ⊕ Flag M) (W : Finset (Flag M)) : Prop :=
  (∀ f ∈ W, f.1 ∈ cutoffBox q i) ∧
    match i with
    | .inl x => D.Around (2 * q + 1) W x
    | .inr t => ∃ a b c, D.TipCrossing (2 * q + 1) W t a b c

/-- On an embedded box the longer ray in the winding test adds no crossings. -/
theorem cutoff_point_iff {x : Tile M} (hM : 6 * (q + 1) < M) :
    D.CutoffStrand q (.inl x) W ↔
      (∀ f ∈ W, f.1 ∈ cutoffBox q (.inl x) ∧ D.wall f = false) ∧
      Odd #{k ∈ range (q + 1) | (move x (k : ℕ) (-1), (1 : Fin 4)) ∈ W} := by
  have ray (h : ∀ f ∈ W, f.1 ∈ cutoffBox q (.inl x)) :
      (range (2 * q + 1 + 1)).filter (fun k ↦ (move x (k : ℕ) (-1), (1 : Fin 4)) ∈ W) =
      (range (q + 1)).filter (fun k ↦ (move x (k : ℕ) (-1), (1 : Fin 4)) ∈ W) := by
    ext k
    simp only [mem_filter, mem_range]
    refine ⟨fun ⟨hk, hw⟩ ↦ ⟨?_, hw⟩, fun ⟨hk, hw⟩ ↦ ⟨by omega, hw⟩⟩
    obtain ⟨a, b, ha, hb, e⟩ := (mem_filter.mp (h _ hw)).2
    have he : ((k : ℤ), (-1 : ℤ)) = (a, b) :=
      PassagePatch.square_embedded hM x (by constructor <;> simp <;> omega)
        (by constructor <;> simp <;> omega) e
    have := (Prod.mk.inj he).1
    have := (le_abs_self a).trans ha
    omega
  constructor
  · rintro ⟨box, -, closed, odd⟩
    exact ⟨fun f hf ↦ ⟨box f hf, (closed f hf).1⟩, by rwa [← ray box]⟩
  rintro ⟨h, odd⟩
  have box := fun f hf ↦ (h f hf).1
  refine ⟨box, small_of_cutoff box, fun f hf ↦ ⟨(h f hf).2, ?_⟩, by rwa [ray box]⟩
  obtain ⟨a, b, ha, hb, e⟩ := (mem_filter.mp (box f hf)).2
  exact ⟨a, b, by omega, by omega, e⟩

/-- The two positive weights on the raw strands of a single box. -/
def cutoffFactor (D : Diagram M) (lam : ℝ) (q : ℕ) (i : Tile M ⊕ Flag M)
    (τ : Tile M → Bool) : ℝ :=
  (match i with
   | .inl x => cos (lam + D.charge x) / cos lam
   | .inr _ => cos lam / sin lam) ^ #{W ∈ D.strands τ | D.CutoffStrand q i W}

/-- The product with a separate geometric cutoff at every point and tip. -/
def cutoffTilt (D : Diagram M) (lam : ℝ) (q : Tile M ⊕ Flag M → ℕ) (τ : Tile M → Bool) : ℝ :=
  ∏ i ∈ D.rootSites, D.cutoffFactor lam (q i) i τ

theorem cutoffFactor_local (D : Diagram M) (lam : ℝ) (q : ℕ) (i : Tile M ⊕ Flag M) :
    SwitchLocal (cutoffBox q i) (D.cutoffFactor lam q i) := by
  intro σ τ he
  unfold cutoffFactor
  apply D.strandPower_local (D.CutoffStrand q i) _ σ τ
  intro t ht
  obtain ⟨_, W, -, h, f, hf, rfl⟩ := (mem_filter.mp ht).2
  exact he _ (h.1 f hf)

/-- In particular the joint insertion is independent of the fill outside the windows. -/
theorem cutoffTilt_local (D : Diagram M) (lam : ℝ) (q : Tile M ⊕ Flag M → ℕ) :
    SwitchLocal (D.rootSites.biUnion fun i ↦ cutoffBox (q i) i) (D.cutoffTilt lam q) := by
  intro σ τ he
  exact prod_congr rfl fun i hi ↦ cutoffFactor_local _ _ _ _ σ τ fun x hx ↦
    he x (mem_biUnion.mpr ⟨i, hi, hx⟩)

namespace Polygon

variable (p : D.Polygon lam r P a u v) (h₀ : 0 < lam)
  (hs : WallInterval.Separated r S) (hw : D.wall = WallInterval.wall S)

include p h₀

theorem cutoffFactor_pos (h₁ : lam ≤ π / 3) (q : ℕ) (i : Tile M ⊕ Flag M)
    (hi : i ∈ D.rootSites) (τ : Tile M → Bool) : 0 < D.cutoffFactor lam q i τ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  apply pow_pos
  cases i with
  | inl x =>
    obtain ⟨z, e, hz, -, hu⟩ := (p.partition h₀).entry x (by simpa [rootSites] using hi)
    have hp := mul_pos h₀ hz
    simp only [e]
    exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩) hc
  | inr t => exact div_pos hc (sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos]))

/-- Sufficient separation when all the outer scales fit the polygon. The density
comparison itself can use larger boxes if the required disjointness is proved directly. -/
theorem cutoff_apart {i j : Tile M ⊕ Flag M} (hi : i ∈ D.rootSites) (hj : j ∈ D.rootSites)
    (hne : i ≠ j) {s : ℕ} (hs : s ≤ r) (hq : q < 2 * r) :
    Disjoint (pointBox s (rootCenter i)) (cutoffBox q j) := by
  apply (p.rootBoxes_disjoint h₀ i hi j hj hne).mono
  · intro t ht
    obtain ⟨a, b, ha, hb, e⟩ := near_of_pointBox ht
    exact mem_filter.mpr ⟨mem_univ _, a, b, by omega, by omega, e⟩
  · intro t ht
    obtain ⟨a, b, ha, hb, e⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, a, b, by omega, by omega, e⟩

include hs hw

/-- In a small box about the designated tip, joining opposite banks suffices. A
crossing cannot have been assigned to any other tip. -/
theorem cutoff_tip_iff {t : Flag M} {τ : Tile M → Bool} (ht : t ∈ D.tipEnds)
    (hq : 2 * q < r) (hW : W ∈ D.strands τ) :
    D.CutoffStrand q (.inr t) W ↔ (∀ f ∈ W, f.1 ∈ cutoffBox q (.inr t)) ∧
      ∃ f ∈ W, ∃ g ∈ W, D.wall f ∧ D.wall g ∧ f.2 ≠ g.2 := by
  constructor
  · rintro ⟨box, a, b, c, h⟩
    obtain ⟨hf, hwf⟩ := (h.ends _).mpr (.inl rfl)
    obtain ⟨hg, hwg⟩ := (h.ends _).mpr (.inr rfl)
    exact ⟨box, _, hf, _, hg, hwf, hwg, (by decide : ∀ k : Fin 4, k ≠ k + 2) t.2⟩
  rintro ⟨box, ends⟩
  have reg := (p.at_cutoff hs hw (q := 2 * q + 1) (by omega) hq).regular h₀
  have small := small_of_cutoff box
  obtain ⟨w, a, b, c, h⟩ := AtTip.localize ⟨small, ends⟩ reg hW
  suffices e : w = t from ⟨box, a, b, c, e ▸ h⟩
  by_contra ne
  have apart := p.cutoff_apart h₀ (i := .inr w) (j := .inr t) (by simpa [rootSites] using h.tip)
    (by simpa [rootSites] using ht) (by simpa using ne) le_rfl (by omega : q < 2 * r)
  have hf := h.crosses.1
  refine disjoint_left.mp apart ?_ (box _ hf)
  obtain ⟨x, y, hx, hy, e⟩ := h.window reg hW small hf
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change Near (2 * r - 1) w.1 _
  rw [e, ← show place w (0, 0) = w.1 from congrArg Prod.fst (lift_zero w)]
  exact near_place (by simp; omega) (by simp; omega)

/-- Exactly one point factor per route and both terminal factors of every interval. -/
theorem cutoff_product (q : Tile M ⊕ Flag M → ℕ) (τ : Tile M → Bool) :
    D.cutoffTilt lam q τ =
      (∏ j, D.cutoffFactor lam (q (.inl (P.point j))) (.inl (P.point j)) τ) *
      ∏ s ∈ S, ∏ b, D.cutoffFactor lam (q (.inr (s.tip b))) (.inr (s.tip b)) τ := by
  rw [cutoffTilt, p.root_sites h₀ hs hw, prod_disjSum, prod_image P.point_inj.injOn,
    prod_image (WallInterval.tip_inj hs hw), prod_product]

end Polygon

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {χ : Ω → Tile M → Bool}

/-- Distribution of a finite switch reading, with any unused switches filled in by
the reading itself. -/
def switchMarginal (μ : Measure Ω) (χ : Ω → Tile M → Bool) (τ : Tile M → Bool) : ℝ :=
  (μ.map χ).real {τ}

theorem switchMarginal_total (μ : Measure Ω) [IsProbabilityMeasure μ] (χ : Ω → Tile M → Bool) :
    ∑ τ, switchMarginal μ χ τ = 1 := by
  simp [switchMarginal]

/-- Expectations of joint tests use the single marginal of the whole reading. -/
theorem switchMarginal_integral (hχ : Measurable χ) (X : (Tile M → Bool) → ℝ) :
    ∫ ω, X (χ ω) ∂μ = ∑ τ, switchMarginal μ χ τ * X τ := by
  rw [← integral_map hχ.aemeasurable (measurable_of_finite X).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [switchMarginal, smul_eq_mul]

theorem switchMarginal_pos (hχ : Measurable χ) {X : (Tile M → Bool) → ℝ}
    (hX : ∀ τ, 0 < X τ) : 0 < ∫ ω, X (χ ω) ∂μ := by
  rw [switchMarginal_integral hχ]
  have ht : 0 < ∑ τ, switchMarginal μ χ τ := by rw [switchMarginal_total]; exact one_pos
  obtain ⟨τ, hτ, hp⟩ := (sum_pos_iff_of_nonneg
    (fun σ _ ↦ show 0 ≤ switchMarginal μ χ σ from measureReal_nonneg)).mp ht
  exact sum_pos' (fun σ _ ↦ mul_nonneg measureReal_nonneg (hX σ).le) ⟨τ, hτ, mul_pos hp (hX τ)⟩

/-- Lower conditional density relative to the actual inner marginal. Empty exterior
fibres are allowed and the inner pattern is extended by false off its box. -/
def LowerDensity (w : (Tile M → Bool) → ℝ) (I R : Finset (Tile M)) (c : ℝ) : Prop :=
  ∀ η ξ, exp (-c) * (∑ τ with switchTrace I τ = ξ, w τ) *
    (∑ τ with switchTrace Rᶜ τ = η, w τ) ≤
    ∑ τ ∈ univ.filter (fun τ ↦ switchTrace Rᶜ τ = η) with switchTrace I τ = ξ, w τ

/-- The density test may be verified directly on events of the original space. -/
theorem LowerDensity.of_measure {I R : Finset (Tile M)} {c : ℝ} (hχ : Measurable χ)
    (h : ∀ η ξ, exp (-c) * μ.real {ω | switchTrace I (χ ω) = ξ} *
      μ.real {ω | switchTrace Rᶜ (χ ω) = η} ≤
      μ.real {ω | switchTrace Rᶜ (χ ω) = η ∧ switchTrace I (χ ω) = ξ}) :
    LowerDensity (switchMarginal μ χ) I R c := by
  have e (s : Finset (Tile M → Bool)) : (∑ τ ∈ s, switchMarginal μ χ τ) =
      μ.real {ω | χ ω ∈ s} := by
    unfold switchMarginal
    rw [sum_measureReal_singleton, map_measureReal_apply hχ s.measurableSet]
    rfl
  intro η ξ
  simpa only [e, mem_filter, mem_univ, true_and] using! h η ξ

/-- Pay separately for the marginal price comparison and the conditional density. -/
theorem LowerDensity.collar {c d L H : ℝ} {I R : Finset (Tile M)} {X : (Tile M → Bool) → ℝ}
    (h : LowerDensity (switchMarginal μ χ) I R c) (hχ : Measurable χ)
    (hn : ∀ τ, 0 ≤ X τ) (hl : SwitchLocal I X)
    (cost : d + c ≤ H) (price : exp L ≤ (∫ ω, X (χ ω) ∂μ) * exp d) :
    LowerCollar (switchMarginal μ χ) R X (L - H) := by
  rw [show L - H = L - (H - c) - c by ring]
  refine LowerCollar.of_density (fun ξ ↦ ∑ τ with switchTrace I τ = ξ, switchMarginal μ χ τ)
    (fun _ ↦ measureReal_nonneg) hn hl ?_ h
  refine (exp_le_exp.mpr (sub_le_sub_left (le_sub_iff_add_le.mpr cost) L)).trans ?_
  rw [exp_sub]
  rw [switchMarginal_integral hχ, ← sum_fiberwise univ (switchTrace I)
    (fun τ ↦ switchMarginal μ χ τ * X τ)] at price
  refine ((div_le_iff₀ (exp_pos d)).mpr price).trans_eq ?_
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun τ ht ↦ congrArg (switchMarginal μ χ τ * ·) (hl τ ξ ?_)
  intro x hx
  rw [← (mem_filter.mp ht).2, switchTrace, ite_eq_left hx]

end Diagram

namespace TorusStencil.TestBudget

open Diagram

variable {lam c₀ A K C Z : ℝ} {n r j : ℕ} {B : FeatureCosts} {u v : ChargeList lam}
  {P : Pattern lam c₀} {t : TorusStencil} {T R : Flag t.M → ℝ} {X : TestRange} {Y : TestCosts}
  {route : PolygonRoutes t.M (Fin j)} {a : Fin 4 → Fin 4} {S : Finset (WallInterval t.M)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {χ : Ω → Tile t.M → Bool} {q s : Tile t.M ⊕ Flag t.M → ℕ}
  (h : TestBudget P u v X Y C A K) (p : t.D.Polygon lam r route a u v)
  (hχ : Measurable χ)
  (apart : ∀ i ∈ t.D.rootSites, ∀ l ∈ t.D.rootSites, i ≠ l →
    Disjoint (pointBox (s i) (rootCenter i)) (cutoffBox (q l) l))

include h p hχ apart

/-- The lower field of the lattice data, with the denominator given by the actual
surface times the joint insertion mean. A collar may meet another collar provided
it misses every other inner box. The bound is uniform in the two radius functions. -/
theorem lower_cutoffs (tips : t.D.tipEnds.card ≤ X.sites)
    (localTest : ∀ i ∈ t.D.rootSites,
      LowerCollar (switchMarginal μ χ) (pointBox (s i) (rootCenter i))
        (t.D.cutoffFactor lam (q i) i) (t.D.rootLog (B.G lam n) T i - Y.collar))
    (surface : (∏ y ∈ t.D.fragmentEnds, exp (R y)) ≤ Z * exp Y.surface) :
    exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤
      Z * (∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) * exp K := by
  have he (i) (hi : i ∈ t.D.rootSites) (l) (hl : l ∈ t.D.rootSites) (ne : i ≠ l) :
      SwitchLocal (pointBox (s i) (rootCenter i))ᶜ (t.D.cutoffFactor lam (q l) l) := by
    intro σ τ e
    exact cutoffFactor_local _ _ _ _ σ τ fun x hx ↦
      e x (mem_compl.mpr fun h' ↦ disjoint_left.mp (apart i hi l hl ne) h' hx)
  have bound := LowerCollar.prod t.D.rootSites (fun i ↦ pointBox (s i) (rootCenter i))
    (fun i ↦ t.D.cutoffFactor lam (q i) i) (fun i ↦ t.D.rootLog (B.G lam n) T i - Y.collar)
    (w := switchMarginal μ χ) (by rw [switchMarginal_total]; exact one_pos)
    (fun i hi τ ↦ (p.cutoffFactor_pos h.pos h.upper _ i hi τ).le) he localTest
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, switchMarginal_total, div_one] at bound
  rw [← exp_sum, ← div_le_iff₀ (exp_pos _), ← exp_sub] at surface
  rw [switchMarginal_integral hχ, ← div_le_iff₀ (exp_pos K), ← exp_sub]
  refine le_trans ?_ (mul_le_mul surface bound (exp_pos _).le ((exp_pos _).le.trans surface))
  rw [← exp_add, exp_le_exp]
  simp only [rootSites, sum_disjSum, rootLog, card_disjSum, (p.partition h.pos).card]
  linarith [h.root _ tips]

variable (hs : WallInterval.Separated r S) (hw : t.D.wall = WallInterval.wall S)
  (size : 2 * S.card ≤ X.sites)

include hs hw size

/-- Lower comparison from a density bound and unconditional one-site tests. The
point charge used in the price is the charge of that route. Each tip and each
isolated surface are charged at their own flags, even for repeated prices. -/
theorem lower_cutoff_density {c d : ℝ} (cost : d + c ≤ Y.collar)
    (density : ∀ i ∈ t.D.rootSites,
      LowerDensity (switchMarginal μ χ) (cutoffBox (q i) i) (pointBox (s i) (rootCenter i)) c)
    (point : ∀ k, B.F lam n (lam * route.weight k) ≤
      (∫ ω, t.D.cutoffFactor lam (q (.inl (route.point k))) (.inl (route.point k)) (χ ω) ∂μ) *
        exp d)
    (tip : ∀ y ∈ t.D.tipEnds, exp (T y) ≤
      (∫ ω, t.D.cutoffFactor lam (q (.inr y)) (.inr y) (χ ω) ∂μ) * exp d)
    (surface : (∏ z ∈ S, exp (R (z.tip (z.initialBank t.D)))) ≤ Z * exp Y.surface) :
    exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤
      Z * (∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) * exp K := by
  rw [← (hs.root_prices hw T R).2] at surface
  refine h.lower_cutoffs p hχ apart (by rwa [(hs.counts hw).1]) ?_ surface
  intro i hi
  refine (density i hi).collar hχ (fun τ ↦ (p.cutoffFactor_pos h.pos h.upper _ i hi τ).le)
    (cutoffFactor_local _ _ _ _) cost ?_
  cases i with
  | inl x =>
    have hx : t.D.Point x := by simpa [rootSites] using hi
    obtain ⟨k, rfl⟩ := (p.located.point_iff p.string h.pos x).mp hx
    obtain ⟨y, e, hy⟩ := (p.partition h.pos).entry _ hx
    have hf : 0 < B.F lam n (lam * route.weight k) := by
      rw [← PolygonRoutes.charge_distant p.string k, e]
      exact (B.F_bounds h.pos n hy).1
    rw [rootLog, abs_of_pos ((p.partition h.pos).charge_pos h.pos _ hx), FeatureCosts.G,
      PolygonRoutes.charge_distant p.string, exp_log hf]
    exact point k
  | inr y => exact tip y (by simpa [rootSites] using hi)

/-- **Lower bound in the original units.** Use the actual positive tip means, so
only the point experiments need a change of scale. The isolated partition `single`
is indexed by the terminal flag carrying the fragment price. No comparison of the
joint tilted ratio is assumed. -/
theorem lower_cutoff_marginals {c d : ℝ} (cost : d + c ≤ Y.collar) (hd : 0 ≤ d)
    (density : ∀ i ∈ t.D.rootSites,
      LowerDensity (switchMarginal μ χ) (cutoffBox (q i) i) (pointBox (s i) (rootCenter i)) c)
    (point : ∀ k, B.F lam n (lam * route.weight k) ≤
      (∫ ω, t.D.cutoffFactor lam (q (.inl (route.point k))) (.inl (route.point k)) (χ ω) ∂μ) *
        exp d)
    (single : Flag t.M → ℝ) (positive : ∀ y ∈ t.D.fragmentEnds, 0 < single y)
    (surface : (∏ z ∈ S, single (z.tip (z.initialBank t.D))) ≤ Z * exp Y.surface) :
    (∏ k, B.F lam n (lam * route.weight k)) *
      (∏ z ∈ S, ∏ b, ∫ ω, t.D.cutoffFactor lam (q (.inr (z.tip b))) (.inr (z.tip b)) (χ ω) ∂μ) *
      (∏ z ∈ S, single (z.tip (z.initialBank t.D))) ≤
      Z * (∫ ω, t.D.cutoffTilt lam q (χ ω) ∂μ) * exp K := by
  let V (y : Flag t.M) := ∫ ω, t.D.cutoffFactor lam (q (.inr y)) (.inr y) (χ ω) ∂μ
  have hp (y) (hy : y ∈ t.D.tipEnds) : 0 < V y :=
    switchMarginal_pos hχ (p.cutoffFactor_pos h.pos h.upper _ (.inr y)
      (by simpa [rootSites] using hy))
  have tip (y) (hy : y ∈ t.D.tipEnds) : exp (log (V y)) ≤ V y * exp d := by
    rw [exp_log (hp y hy)]
    exact le_mul_of_one_le_right (hp y hy).le (one_le_exp_iff.mpr hd)
  have fragments :
      (∏ z ∈ S, exp (log (single (z.tip (z.initialBank t.D))))) =
      ∏ z ∈ S, single (z.tip (z.initialBank t.D)) :=
    prod_congr rfl fun z hz ↦ exp_log (positive _ ((WallInterval.fragment_iff hs hw hz _).mpr rfl))
  have tips : (∏ z ∈ S, ∏ b, exp (log (V (z.tip b)))) = ∏ z ∈ S, ∏ b, V (z.tip b) :=
    prod_congr rfl fun z hz ↦ prod_congr rfl fun b _ ↦ exp_log (hp _
      ((hs.edge_mem_tipEnds_iff hw hz b (by omega) le_rfl).mpr rfl))
  have bound := h.lower_cutoff_density (T := fun y ↦ log (V y)) (R := fun y ↦ log (single y))
    p hχ apart hs hw size cost density point tip (fragments.trans_le surface)
  rw [p.baseline_product h.pos hs hw, tips, fragments] at bound
  exact bound

end TorusStencil.TestBudget

end StatMech.Tiles
