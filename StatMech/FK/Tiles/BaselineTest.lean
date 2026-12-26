module

public import StatMech.FK.Tiles.LeafThreshold
public import StatMech.FK.Tiles.SlitEndpoints

/-!
# Lower tests on the original separated polygon

Use the canonical census to charge one partition and two tip prices per slit. Condition on
the exterior of each point or tip under the induced FK law on the original diagram, then
compare the whole weighted partition to the loop law once. The local estimates, the
unweighted surface comparison and identification of the plane denominator are separate.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

namespace Diagram

variable {M r q n : ℕ} [NeZero M] {D : Diagram M} {S : Finset (WallInterval M)}
  {lam : ℝ} {u v : ChargeList lam} {ι : Type*} [Fintype ι]
  {P : PolygonRoutes M ι} {a : Fin 4 → Fin 4}

/-- The initial census reindexes prices on the unmarked wall. Neither the costs nor
the number of nonzero labels need to distinguish different endpoints. -/
theorem WallInterval.Separated.root_prices (hs : WallInterval.Separated r S)
    (hw : D.wall = WallInterval.wall S) (T R : Flag M → ℝ) :
    (∏ f ∈ D.tipEnds, exp (T f)) = (∏ s ∈ S, ∏ b, exp (T (s.tip b))) ∧
    (∏ f ∈ D.fragmentEnds, exp (R f)) = ∏ s ∈ S, exp (R (s.tip (s.initialBank D))) := by
  have c := CopyRecord.Census.root hs hw (D.carries_featureLogs 0 T R) rfl
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩)
  constructor
  · simpa only [CopyRecord.prices, CopyRecord.initial, List.map_map, prod_map_toList,
      Function.comp_def, SlitCopy.initial_origin] using! c.tip_prices
  · simpa only [CopyRecord.prices, CopyRecord.initial, List.map_map, prod_map_toList,
      Function.comp_def, SlitCopy.initial] using! c.fragment_prices

namespace Polygon

variable (p : D.Polygon lam r P a u v) (h₀ : 0 < lam) (hs : WallInterval.Separated r S)
  (hw : D.wall = WallInterval.wall S)

include p hs hw in
omit [NeZero M] in
/-- The cutoff can shrink inside the original exterior collars. Separation still
controls straightness at the smaller scale. -/
theorem at_cutoff (hq : 0 < q) (hr : q ≤ r) : D.Polygon lam q P a u v := by
  have lift {x y : Tile M} (h : Near (4 * q) x y) : Near (4 * r) x y := by
    obtain ⟨i, j, hi, hj, e⟩ := h
    exact ⟨i, j, by omega, by omega, e⟩
  have sep : WallInterval.Separated q S :=
    ⟨hq, fun s h ↦ by have := hs.long s h; omega, fun s h ↦ by have := hs.short s h; omega,
      fun s h t k b c i j hi hi' hj hj' e ↦ hs.apart s h t k b c i j hi hi' hj hj' (lift e)⟩
  exact { p with
    size := by have := p.size; omega
    pos := hq
    fragment := sep.fragment hw
    buffer := fun i k h h' ↦ p.buffer i k (by omega) (by omega)
    separate := fun i j h ↦ p.separate i j (lift h)
    clear := fun j g h ↦ p.clear j g (lift h)
    distant := fun i j h ↦ p.distant i j (lift h) }

include p h₀ hs hw

/-- Exact index set for the factors on the original diagram, including zero prices. -/
theorem root_sites :
    D.rootSites = (univ.image P.point).disjSum
      ((S ×ˢ (univ : Finset Bool)).image fun z ↦ z.1.tip z.2) := by
  rw [rootSites, p.located.points p.string h₀, hs.tipEnds_eq hw]
  rfl

/-- The original positive insertion is a product over the routes and the two
terminal flags of each interval, evaluated with the original switches. -/
theorem root_product (hq : 0 < q) (hr : q ≤ r) (τ : Tile M → Bool) :
    D.rootTilt lam q τ =
      (∏ i, (cos (lam + lam * P.weight i) / cos lam) ^ D.loopsAround q τ (P.point i)) *
        ∏ s ∈ S, ∏ b, D.tipFactor lam q (s.tip b) τ := by
  have reg := (p.at_cutoff hs hw hq hr).regular h₀
  rw [rootTilt_eq_prod reg, p.root_sites h₀ hs hw, prod_disjSum, prod_image P.point_inj.injOn,
    prod_image (WallInterval.tip_inj hs hw), prod_product]
  simp only [rootFactor, PolygonRoutes.charge_distant p.string, tipFactor]

/-- Only switches near the original route endpoints and slit terminals enter the
insertion. The support statement concerns the observable, before taking its mean. -/
theorem root_switches (hq : 0 < q) (hr : q ≤ r) :
    SwitchLocal ((univ.image P.point ∪ (S ×ˢ (univ : Finset Bool)).image
      (fun z ↦ (z.1.tip z.2).1)).biUnion fun x ↦ univ.filter (Near q x))
      (D.rootTilt lam q) := by
  have reg := (p.at_cutoff hs hw hq hr).regular h₀
  intro σ τ e
  rw [rootTilt_eq_prod reg, rootTilt_eq_prod reg]
  refine prod_congr rfl fun i hi ↦ rootFactor_local reg lam i σ τ fun x hx ↦
    e x (mem_biUnion.mpr ⟨rootCenter i, ?_, hx⟩)
  rw [p.root_sites h₀ hs hw] at hi
  cases i with
  | inl x => exact mem_union_left _ (inl_mem_disjSum.mp hi)
  | inr x =>
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hi)
    exact mem_union_right _ (mem_image.mpr ⟨z, hz, rfl⟩)

/-- The exact scalar prices in the lower field of the lattice data. The product
counts equal charges once per path and equal tip costs once per physical terminal. -/
theorem baseline_product (B : FeatureCosts) (n : ℕ) (T R : Flag M → ℝ) :
    exp ((∑ x with D.Point x, B.G lam n |D.charge x|) + (∑ f ∈ D.tipEnds, T f) +
      ∑ f ∈ D.fragmentEnds, R f) =
    (∏ i, B.F lam n (lam * P.weight i)) * (∏ s ∈ S, ∏ b, exp (T (s.tip b))) *
      ∏ s ∈ S, exp (R (s.tip (s.initialBank D))) := by
  obtain ⟨tips, fragments⟩ := hs.root_prices hw T R
  rw [exp_add, exp_add, exp_sum, exp_sum, exp_sum, tips, fragments,
    p.located.points p.string h₀, prod_image P.point_inj.injOn]
  congr 2
  refine prod_congr rfl fun i _ ↦ ?_
  have hv := (p.located.point_iff p.string h₀ _).mpr ⟨i, rfl⟩
  obtain ⟨x, e, hx⟩ := (p.partition h₀).entry _ hv
  rw [abs_of_pos ((p.partition h₀).charge_pos h₀ _ hv), FeatureCosts.G,
    ← PolygonRoutes.charge_distant p.string i, e, exp_log (B.F_bounds h₀ n hx).1]

end Polygon

variable {cap : Flag M → Flag M} {σ : Tile M → Bool} {g : (Tile M → Bool) → ℝ}

/-- A lower bound on a single conditional FK mean for every nonempty exterior fiber. -/
def FKLower (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (R : Finset (Tile M)) (g : (Tile M → Bool) → ℝ) (L : ℝ) : Prop :=
  ∀ η, let U := univ.filter fun A ↦ switchTrace Rᶜ (switched σ A) = η
       U.Nonempty → L ≤ D.fkSum lam cap σ U g / D.fkSum lam cap σ U 1

/-- Unnormalised FK mass in switch coordinates on the actual capped network. -/
def fkSwitchMass (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M)
    (σ τ : Tile M → Bool) : ℝ :=
  (D.network cap σ).fkMass (fun _ ↦ 2 * cos lam) ((2 * cos lam) ^ 2) ((switchEquiv σ).symm τ)

/-- Reindex any event in switch coordinates without changing its unnormalised mass. -/
theorem fkSwitchMass_sum (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (U : (Tile M → Bool) → Prop) [DecidablePred U] (g : (Tile M → Bool) → ℝ) :
    (∑ τ with U τ, D.fkSwitchMass lam cap σ τ * g τ) =
      D.fkSum lam cap σ (univ.filter fun A ↦ U (switched σ A)) g := by
  rw [sum_filter, ← (switchEquiv σ).sum_comp, fkSum, sum_filter]
  simp only [fkSwitchMass, Equiv.symm_apply_apply]
  rfl

/-- In particular all configurations contribute, once each, to the FK expectation. -/
theorem fkSwitchMass_total (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool)
    (g : (Tile M → Bool) → ℝ) :
    (∑ τ, D.fkSwitchMass lam cap σ τ * g τ) = D.fkSum lam cap σ univ g := by
  simpa using D.fkSwitchMass_sum lam cap σ (fun _ ↦ True) g

/-- No comparison cost is incurred when the product of collars is taken in the FK law. -/
theorem FKLower.collar {R : Finset (Tile M)} {L : ℝ} (h : D.FKLower lam cap σ R g (exp L))
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    LowerCollar (D.fkSwitchMass lam cap σ) R g L := by
  intro η
  let U := univ.filter fun A ↦ switchTrace Rᶜ (switched σ A) = η
  have he := D.fkSwitchMass_sum lam cap σ (fun τ ↦ switchTrace Rᶜ τ = η) 1
  simp only [Pi.one_apply, mul_one] at he
  rw [he, fkSwitchMass_sum]
  by_cases hu : U.Nonempty
  · exact (le_div_iff₀ (D.fkSum_one_pos cap σ h₀ h₁ U hu)).mp (h η hu)
  · have e := not_nonempty_iff_eq_empty.mp hu
    change exp L * D.fkSum lam cap σ U 1 ≤ D.fkSum lam cap σ U g
    simp [e, fkSum]

/-- Pass the surface times the *entire* tilted mean to the loop normalization.
The reference smoothing cancels and the empty diagram contributes no loss. -/
theorem Reference.fk_tilt_le (ref : D.Reference cap σ n) {m : ℕ}
    (hv : (empty M).Reference id σ m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hg : ∀ τ, 0 ≤ g τ) :
    D.fkSurface lam cap σ * D.bondMean lam cap σ g ≤
      (2 * cos lam) ^ n * D.loopRatio lam cap g := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hp : 0 < (2 * cos lam) ^ D.loops cap σ := by positivity
  have hw := D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty
  have hi := (empty M).loopMass_one_pos id h₀ h₁
  have he := (hv.fkLoopMass_bounds h₀ h₁).1
  have counts := loop_count_bounds ref.wall ref.caps ref.bound
  have h := (D.loopMass_fkSum_bounds cap σ h₀ h₁ (fun W ↦ (counts W).1)
    (fun W ↦ (counts W).2) g hg).2
  have hmain : D.fkLoopMass lam cap σ * D.bondMean lam cap σ g ≤
      (2 * cos lam) ^ n * D.loopMass lam cap g := by
    rw [fkLoopMass, bondMean, div_mul_eq_mul_div, mul_div_cancel₀ _ hw.ne', div_le_iff₀ hp]
    exact h.trans_eq (by ac_rfl)
  have hn : 0 ≤ D.loopMass lam cap g := sum_nonneg fun τ _ ↦ mul_nonneg (by positivity) (hg τ)
  rw [fkSurface, div_mul_eq_mul_div, loopRatio, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) hmain hi he

variable {k f c : ℝ} {B : FeatureCosts} {T R : Flag M → ℝ}

/-- One choice of original tip cost is the log of its actual marginal FK mean. -/
def originalTip (D : Diagram M) (lam : ℝ) (q : ℕ) (cap : Flag M → Flag M)
    (σ : Tile M → Bool) (y : Flag M) : ℝ :=
  log (D.bondMean lam cap σ (D.tipFactor lam q y))

/-- Original isolated surface cost at the canonical terminal, zero elsewhere. -/
def originalFragment (D : Diagram M) (lam : ℝ) (S : Finset (WallInterval M))
    (isolated : WallInterval M → Flag M → Flag M) (σ : Tile M → Bool) (y : Flag M) : ℝ :=
  ∑ s ∈ S, if s.tip (s.initialBank D) = y then
    log ((s.isolate D).fkSurface lam (isolated s) σ) else 0

theorem exp_originalTip (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (y : Flag M) :
    exp (D.originalTip lam q cap σ y) = D.bondMean lam cap σ (D.tipFactor lam q y) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  apply exp_log
  apply div_pos _ (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty)
  simp only [fkSum, tipFactor, Network.fkMass, Network.bondMass, prod_const]
  exact sum_pos (fun _ _ ↦ by positivity) univ_nonempty

/-- The actual partition is recovered for each individual interval. -/
theorem WallInterval.Separated.exp_originalFragment (hs : WallInterval.Separated r S)
    (hw : D.wall = WallInterval.wall S) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (isolated : WallInterval M → Flag M → Flag M) {s} (hi : s ∈ S) :
    exp (D.originalFragment lam S isolated σ (s.tip (s.initialBank D))) =
      (s.isolate D).fkSurface lam (isolated s) σ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [originalFragment, sum_eq_single_of_mem s hi, ite_eq_left rfl]
  · apply exp_log
    apply div_pos <;> exact div_pos (fkSum_one_pos _ _ _ h₀ h₁ univ univ_nonempty) (by positivity)
  · intro t ht ne
    refine ite_eq_right fun eq ↦ ne ?_
    have e : (t, t.initialBank D) = (s, s.initialBank D) := WallInterval.tip_inj hs hw
      (mem_product.mpr ⟨ht, mem_univ (t.initialBank D)⟩)
      (mem_product.mpr ⟨hi, mem_univ (s.initialBank D)⟩) eq
    exact congrArg Prod.fst e

/-- The physical tests at the root. The cost `k` is for separating the unweighted
surfaces, `f` for each isolated surface, and `c` for each individual collar. The
reference point experiment uses the positive charge even when values repeat. -/
structure RootTests (D : Diagram M) (P : PolygonRoutes M ι) (S : Finset (WallInterval M))
    (lam k f c : ℝ) (n r q : ℕ) (B : FeatureCosts) (T R : Flag M → ℝ)
    (cap : Flag M → Flag M) (σ : Tile M → Bool) where
  isolated : WallInterval M → Flag M → Flag M
  total : (∏ s ∈ S, (s.isolate D).fkSurface lam (isolated s) σ) ≤ D.fkSurface lam cap σ * exp k
  single : ∀ s ∈ S, exp (R (s.tip (s.initialBank D))) ≤
    (s.isolate D).fkSurface lam (isolated s) σ * exp f
  point : ∀ i, D.FKLower lam cap σ (pointBox r (P.point i))
    (fun τ ↦ (cos (lam + lam * P.weight i) / cos lam) ^ D.loopsAround q τ (P.point i))
    (B.F lam n (lam * P.weight i) / exp c)
  tip : ∀ s ∈ S, ∀ b, D.FKLower lam cap σ (pointBox r (s.tip b).1)
    (D.tipFactor lam q (s.tip b)) (exp (T (s.tip b)) / exp c)

namespace RootTests

/-- Construct both price functions from FK experiments. With this choice of
original prices there is no separate single-fragment estimate or log loss. -/
def of_marginals (hs : WallInterval.Separated r S) (hw : D.wall = WallInterval.wall S)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (isolated : WallInterval M → Flag M → Flag M)
    (total : (∏ s ∈ S, (s.isolate D).fkSurface lam (isolated s) σ) ≤
      D.fkSurface lam cap σ * exp k)
    (point : ∀ i, D.FKLower lam cap σ (pointBox r (P.point i))
      (fun τ ↦ (cos (lam + lam * P.weight i) / cos lam) ^ D.loopsAround q τ (P.point i))
      (B.F lam n (lam * P.weight i) / exp c))
    (tip : ∀ s ∈ S, ∀ b, D.FKLower lam cap σ (pointBox r (s.tip b).1)
      (D.tipFactor lam q (s.tip b)) (D.bondMean lam cap σ (D.tipFactor lam q (s.tip b)) / exp c)) :
    D.RootTests P S lam k 0 c n r q B (D.originalTip lam q cap σ)
      (D.originalFragment lam S isolated σ) cap σ where
  isolated := isolated
  total := total
  single s h := by rw [hs.exp_originalFragment hw h₀ h₁ isolated h, exp_zero, mul_one]
  point := point
  tip s h b := by rw [exp_originalTip h₀ h₁]; exact tip s h b

variable (z : D.RootTests P S lam k f c n r q B T R cap σ)
  (hs : WallInterval.Separated r S) (hw : D.wall = WallInterval.wall S)
include z hs hw

/-- Replacing the isolated factors costs once per original fragment, even if its
designated gap flag also carries a tip price. -/
theorem surface :
    (∏ y ∈ D.fragmentEnds, exp (R y)) ≤ D.fkSurface lam cap σ * exp (k + S.card * f) := by
  rw [(hs.root_prices hw T R).2]
  refine (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) z.single).trans ?_
  rw [prod_mul_distrib, prod_const, ← exp_nat_mul, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right z.total (exp_pos _).le

/-- Exhaust the actual root sites by individual paths and oriented slit endpoints. -/
theorem collars (p : D.Polygon lam r P a u v) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    ∀ i ∈ D.rootSites, LowerCollar (D.fkSwitchMass lam cap σ) (pointBox r (rootCenter i))
      (D.rootFactor lam q i) (D.rootLog (B.G lam n) T i - c) := by
  intro i hi
  rw [p.root_sites h₀ hs hw] at hi
  apply FKLower.collar _ h₀ h₁
  cases i with
  | inl x =>
    obtain ⟨j, -, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hi)
    have hv := (p.located.point_iff p.string h₀ _).mpr ⟨j, rfl⟩
    obtain ⟨y, e, hy⟩ := (p.partition h₀).entry _ hv
    have hp : 0 < B.F lam n (lam * P.weight j) := by
      rw [← PolygonRoutes.charge_distant p.string j, e]
      exact (B.F_bounds h₀ n hy).1
    have ef : D.rootFactor lam q (.inl (P.point j)) =
        fun τ ↦ (cos (lam + lam * P.weight j) / cos lam) ^ D.loopsAround q τ (P.point j) := by
      funext τ
      rw [rootFactor, PolygonRoutes.charge_distant p.string]
    simp only [ef, rootLog, PolygonRoutes.charge_distant p.string,
      abs_of_pos (mul_pos h₀ (P.pos j)), exp_sub, FeatureCosts.G, exp_log hp]
    exact z.point j
  | inr x =>
    obtain ⟨⟨s, b⟩, h, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hi)
    rw [rootLog, exp_sub]
    exact z.tip s (mem_product.mp h).1 b

end RootTests

end Diagram

namespace TorusStencil

open Diagram

variable {lam c₀ A K C k f b γ : ℝ} {n r q j : ℕ} {B : FeatureCosts}
  {u v : ChargeList lam} {P : Pattern lam c₀} {t : TorusStencil} {T R : Flag t.M → ℝ}
  {X : TestRange} {Y : TestCosts} {route : PolygonRoutes t.M (Fin j)} {a : Fin 4 → Fin 4}
  {S : Finset (WallInterval t.M)} {cap : Flag t.M → Flag t.M} {σ : Tile t.M → Bool}

namespace TestBudget

variable (h : TestBudget P u v X Y C A K) (p : t.D.Polygon lam r route a u v)
  (hs : WallInterval.Separated r S) (hw : t.D.wall = WallInterval.wall S)
  (size : 2 * S.card ≤ X.sites) (hq : 0 < q) (hr : q ≤ r)
include h p hs hw size hq hr

/-- The lower field for a scalar dominating the original FK insertion. All tests
use the unmarked diagram. A comparison with a prescribed denominator costs `γ`. -/
theorem lower_of_fk (z : t.D.RootTests route S lam k f Y.collar n r q B T R cap σ)
    (cost : k + S.card * f + γ ≤ Y.surface)
    (base : t.D.fkSurface lam cap σ * t.D.bondMean lam cap σ (t.D.rootTilt lam q) ≤ b * exp γ) :
    exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤ b * exp K := by
  have tips : t.D.tipEnds.card ≤ X.sites := by rwa [(hs.counts hw).1]
  have reg := (p.at_cutoff hs hw hq hr).regular h.pos
  have e := t.D.fkSwitchMass_total lam cap σ 1
  simp only [Pi.one_apply, mul_one] at e
  refine h.lower (Z := t.D.fkSurface lam cap σ / exp γ) p tips reg hr ?_
    (z.collars hs hw p h.pos h.upper) ?_ ?_
  · rw [e]
    exact t.D.fkSum_one_pos cap σ h.pos h.upper univ univ_nonempty
  · have bound := z.surface hs hw
    have hn := (pos_of_mul_pos_left
      ((prod_pos fun _ _ ↦ exp_pos _).trans_le bound) (exp_pos _).le).le
    rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right bound (exp_pos γ).le).trans ?_
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr cost) hn
  · rw [fkSwitchMass_total, e, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
    exact base

/-- Root lower comparison from the unweighted surface and individual FK tests.
The eight marked banks give a fixed contribution of four to the exponent. Each
of the two tips per slit costs one collar and one unit in the single global
change of law. A finite root can take its own loop ratio with `γ = 0`. -/
theorem lower_of_slits (hc : t.D.Caps cap)
    (z : t.D.RootTests route S lam k f Y.collar n r q B T R cap (checker p.even 0))
    (cost : k + S.card * f + ((6 + 2 * S.card : ℕ) * log (2 * cos lam) + γ) ≤ Y.surface)
    (base : t.D.loopRatio lam cap (t.D.rootTilt lam q) ≤ b * exp γ) :
    exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤ b * exp K := by
  have reg := p.regular h.pos
  have marks := (p.marks.counts p.wall_opp reg.string_wall h.pos
    (by linarith [h.upper, pi_pos])).1
  have ref : t.D.Reference cap (checker p.even 0) (6 + 2 * S.card) := by
    apply slit_reference reg hc (hs.finiteSlits hw)
    rw [(hs.counts hw).1, marks]
    omega
  have hv := empty_checker_reference p.even (by have := p.size; have := p.pos; omega)
  have ht (τ) : 0 ≤ t.D.rootTilt lam q τ := by
    rw [rootTilt_eq_prod ((p.at_cutoff hs hw hq hr).regular h.pos)]
    exact prod_nonneg fun i hi ↦ (p.rootFactor_pos h.pos h.upper q i hi τ).le
  refine h.lower_of_fk p hs hw size hq hr z cost ?_
  have hd : 0 < cos lam := cos_pos_of_mem_Ioo
    ⟨by linarith [h.pos, pi_pos], by linarith [h.upper, pi_pos]⟩
  refine (ref.fk_tilt_le hv h.pos h.upper ht).trans
    ((mul_le_mul_of_nonneg_left base (by positivity)).trans_eq ?_)
  rw [exp_add, exp_nat_mul, exp_log (by positivity)]
  ac_rfl

/-- Exact finite-root comparison. No bound or identity for the tilted mean is assumed. -/
theorem lower_finite (hc : t.D.Caps cap)
    (z : t.D.RootTests route S lam k f Y.collar n r q B T R cap (checker p.even 0))
    (cost : k + S.card * f + (6 + 2 * S.card : ℕ) * log (2 * cos lam) ≤ Y.surface) :
    exp ((∑ x with t.D.Point x, B.G lam n |t.D.charge x|) +
      (∑ y ∈ t.D.tipEnds, T y) + ∑ y ∈ t.D.fragmentEnds, R y) ≤
      t.D.loopRatio lam cap (t.D.rootTilt lam q) * exp K :=
  h.lower_of_slits p hs hw size hq hr hc z (γ := 0) (by simpa using cost) (by simp)

omit p hs hw hq hr in
/-- A single log allowance works throughout the range, including when an
individual surface comparison has negative log cost. -/
theorem surface_cost
    (cost : k + (X.sites / 2 : ℕ) * max 0 f + ((6 + X.sites : ℕ) * log (2 * cos lam) + γ)
      ≤ Y.surface) :
    k + S.card * f + ((6 + 2 * S.card : ℕ) * log (2 * cos lam) + γ) ≤ Y.surface := by
  have hd := log_nonneg (fugacity h.pos h.upper)
  refine le_trans (add_le_add (add_le_add le_rfl ?_) (add_le_add ?_ le_rfl)) cost
  · refine (mul_le_mul_of_nonneg_left (le_max_right 0 f) (Nat.cast_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd

/-- The finite lower bound in physical units. Its left side lists the actual
one-point experiments, the two marginal means for each slit, and one isolated
surface per slit. The allowance uses only the fixed upper bound on the tip count. -/
theorem lower_marginals (hc : t.D.Caps cap)
    (isolated : WallInterval t.M → Flag t.M → Flag t.M)
    (total : (∏ s ∈ S, (s.isolate t.D).fkSurface lam (isolated s) (checker p.even 0)) ≤
      t.D.fkSurface lam cap (checker p.even 0) * exp k)
    (point : ∀ i, t.D.FKLower lam cap (checker p.even 0) (pointBox r (route.point i))
      (fun τ ↦ (cos (lam + lam * route.weight i) / cos lam) ^ t.D.loopsAround q τ (route.point i))
      (B.F lam n (lam * route.weight i) / exp Y.collar))
    (tip : ∀ s ∈ S, ∀ b, t.D.FKLower lam cap (checker p.even 0) (pointBox r (s.tip b).1)
      (t.D.tipFactor lam q (s.tip b))
      (t.D.bondMean lam cap (checker p.even 0) (t.D.tipFactor lam q (s.tip b)) / exp Y.collar))
    (cost : k + (6 + X.sites : ℕ) * log (2 * cos lam) ≤ Y.surface) :
    (∏ i, B.F lam n (lam * route.weight i)) *
      (∏ s ∈ S, ∏ b, t.D.bondMean lam cap (checker p.even 0) (t.D.tipFactor lam q (s.tip b))) *
      (∏ s ∈ S, (s.isolate t.D).fkSurface lam (isolated s) (checker p.even 0)) ≤
      t.D.loopRatio lam cap (t.D.rootTilt lam q) * exp K := by
  let z := RootTests.of_marginals (P := route) (B := B) (n := n) (q := q) (σ := checker p.even 0)
    (cap := cap) (c := Y.collar) (k := k) hs hw h.pos h.upper isolated total point tip
  have bound := h.surface_cost (t := t) (k := k) (f := 0) (γ := 0) size (by simpa using cost)
  have lower := h.lower_finite p hs hw size hq hr hc z (by simpa using bound)
  rw [p.baseline_product h.pos hs hw] at lower
  simp only [exp_originalTip h.pos h.upper] at lower
  have he :
      (∏ s ∈ S, exp (t.D.originalFragment lam S isolated (checker p.even 0)
        (s.tip (s.initialBank t.D)))) =
      ∏ s ∈ S, (s.isolate t.D).fkSurface lam (isolated s) (checker p.even 0) :=
    prod_congr rfl fun _ hi ↦ hs.exp_originalFragment hw h.pos h.upper isolated hi
  rwa [he] at lower

end TestBudget
end TorusStencil
end StatMech.Tiles
