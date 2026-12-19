module

public import StatMech.CFT.FusionComparison
public import StatMech.CFT.ReferenceGauge

/-!
# Change of the two spin bases in the Ward recursion

In §12 of the three-state Potts paper the reference spin tops are rescaled by
reciprocal constants. A pair fusion flips the surviving charge and removes one
insertion. Thus the relative multiplier of the original and shorter words is
the cube of a single multiplier. The same change works at every descendant level.
-/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace StatMech.ThreeState.Fusion

variable {n : ℕ} {s : Fin (n + 1) → Bool} {p : Pair n} {y : Points n}
  {F G : Correlations} {g : ℝ} {u : ℂ} {b : Bool → ℂ}

def weight (u : ℂ) (a : Bool) : ℂ := if a then u else u⁻¹

def multiplier (u : ℂ) {m : ℕ} (t : Fin m → Bool) : ℂ := ∏ i, weight u (t i)

theorem multiplier_fused (hu : u ≠ 0) (hp : p.1 ≠ p.2) (he : s p.1 = s p.2) :
    multiplier u s = weight u (s p.1) ^ 3 * multiplier u (fused s p) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hp
  have hf (i : Fin n) : weight u (s (p.2.succAbove i)) =
      (if i = k then weight u (s p.1) ^ 2 else 1) * weight u (fused s p i) := by
    by_cases hi : i = k
    · subst i
      simp only [fused, hk, ↓reduceIte]
      cases h : s p.1 <;> simp [weight] <;> field_simp
    have hn : p.2.succAbove i ≠ p.1 := fun h ↦
      hi (Fin.succAbove_right_injective (h.trans hk.symm))
    simp [fused, hi, hn]
  unfold multiplier
  rw [Fin.prod_univ_succAbove _ p.2, ← he]
  simp_rw [hf]
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ k)]
  ring

theorem level_rephase (hu : u ≠ 0) (hp : p.1 ≠ p.2) (he : s p.1 = s p.2)
    (hb : weight u (s p.1) ^ 3 * b (s p.1) = g)
    (W : WardData p) (z : Points n) (k : ℕ × ℕ) :
    level W g (rephase G u) s z k =
      multiplier u s * level W (b (s p.1)) G s z k := by
  have hl : lower (rephase G u) s p = multiplier u (fused s p) • lower G s p := rfl
  simp only [level, hl, ← hb, multiplier_fused hu hp he, map_smul, smul_eq_mul]
  ring

variable {C : RightCharts n} {A : PairChart C s p y} {W : WardData p}

/-- Every mixed Ward coefficient, including all descendants, transforms with
the multiplier of the complete word. -/
def Expansion.rebase (e : Expansion A W G (b (s p.1))) (hp : p.1 ≠ p.2) (hu : u ≠ 0)
    (hb : ∀ a, weight u a ^ 3 * b a = g) :
    Expansion A W (rephase G u) g where
  L z := multiplier u s • e.L z
  R z := multiplier u s • e.R z
  spin := e.spin.const_smul (c := multiplier u s)
  residual := e.residual.const_smul (c := multiplier u s)
  scalar := by
    filter_upwards [e.scalar] with w hw
    intro hs
    change multiplier u s * G _ _ _ = _
    rw [hw hs, channel_scale, pairValue, pairValue, contract_scale, mul_left_comm]
  ward he := by
    filter_upwards [e.ward he] with z hz
    rw [contract_scale]
    rw [funext (level_rephase (G := G) hu hp he (hb _) W z)]
    exact hz.mul_left _
  neutral he := by funext z; simp [e.neutral he]

/-- The reference theory supplies expansions in its original bases, with
possibly different complex three-point constants for the two charges. -/
def Basis.Reference (B : Basis s) (G : Correlations) (b : Bool → ℂ) : Prop :=
  Nonempty (Factorization B.regular (G (n + 1) s)) ∧ ∀ c,
    Nonempty (Expansion (B.pair c) (B.ward c) G (b (s c.p.1)))

theorem Basis.Reference.rebase {B : Basis s} (r : B.Reference G b) (hu : u ≠ 0)
    (hb : ∀ a, weight u a ^ 3 * b a = g) : B.Realizes (rephase G u) g := by
  refine ⟨⟨r.1.some.scale (multiplier u s)⟩, fun c ↦ ?_⟩
  exact ⟨(r.2 c).some.rebase (mem_filter.mp c.mem).2.ne hu hb⟩

/-- Above four spins, both signs of the first charge are used. No charge
reversal symmetry of the unnormalized reference is required. -/
def CommonFrames (F G : Correlations) (g : ℝ) (b : Bool → ℂ) : Prop :=
  ∀ n : ℕ, 4 < n + 1 → ∀ s : Fin (n + 1) → Bool, ∑ i, clock (s i) = 0 →
    ∃ B : Basis s, B.Realizes F g ∧ B.Reference G b

theorem CommonFrames.compare (H : CommonFrames F G g b) (hu : u ≠ 0)
    (hb : ∀ a, weight u a ^ 3 * b a = g) :
    ReferenceGauge.NeutralFusion F (rephase G u) g := by
  intro n hn s hz
  obtain ⟨B, ⟨⟨f⟩, a⟩, h⟩ := H n hn s hz
  obtain ⟨⟨r⟩, d⟩ := h.rebase hu hb
  refine ⟨(f.sub r).atlas, (f.sub r).dilation, ?_⟩
  intro p hp y hy hsingle
  let c : Collision n := ⟨p, hp, y, hy, hsingle⟩
  exact Expansion.compare hp hy f r (a c).some (d c).some

end StatMech.ThreeState.Fusion
