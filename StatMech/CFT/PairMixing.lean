module

public import StatMech.Analysis.DyadicMixing
public import StatMech.Potts.Increment
public import StatMech.CFT.VacuumPair
public import StatMech.Potts.ArmNormalization
import Mathlib.Tactic.FinCases

/-!
# From finite FK increment estimates to the neutral collision bound

The upper-bound argument of Proposition 2.1 in §2 uses two families of
increments: first connection inside expanding boxes and first neutrality
outside shrinking boxes. Separated scales use relative mixing. Overlapping
scales and the disconnected remainder use four-arm bounds. These estimates
and the conversion from the arm normalization to the continuum powers are
the physical inputs. Here we sum the estimates, apply the exact FK identity,
and take the mesh limit at fixed separated points.
-/
@[expose] public section
noncomputable section
open Filter Topology
namespace StatMech.ThreeState
open ReferenceGauge

namespace NeutralPair

def spectators (x : Config) : Fin 2 → ℂ := ![x 0, x 1]

def factor (x : Config) := ‖x 2 - x 3‖ ^ ((4 : ℝ) / 15)

/-- The constant q includes the product of point-arm probabilities and the
crossing boost. The number of dyadic scales is allowed to vary with the mesh. -/
structure Increments (M : SpinMesh) (x : Config) (ρ q : ℝ) where
  m : ℕ
  inner : M.Increments (ι := Fin (m + 1)) (M.linked (x 2) (x 3))
  outer : M.Increments (ι := Fin (m + 1)) (M.balanced ![true,false] (spectators x))
  far : ∀ i j : Fin (m + 1), i.val + 3 ≤ j.val →
    M.covariance (inner.event i) (outer.event j) ≤ q * ρ ^ (i.val + (m - j.val))
  near : ∀ i j : Fin (m + 1), j.val < i.val + 3 →
    M.covariance (inner.event i) (outer.event j) ≤ q * ρ ^ m
  remainder : M.event 0 (M.pairRemainder true ![true,false] (x 2) (x 3) (spectators x)) ≤ q

/-- Estimates are on finite FK probabilities. The constants may depend on a
compact range of spectator shapes, and the mesh cutoff may depend on the tuple. -/
def Mixing (M : ℕ → SpinMesh) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ ρ C δ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 < δ ∧
    ∀ x : Config, Function.Injective x → shape x ≤ R → ratio x < δ →
      ∀ᶠ k in atTop, ∃ q : ℝ, 0 ≤ q ∧ Nonempty (Increments (M k) x ρ q) ∧
        factor x * (M k).scale ^ 4 * q ≤ C * envelope x

variable {M : ℕ → SpinMesh} {F : Correlations}

theorem lattice_limit (hs : SpinLimit M F) (hp : PairScaling M) {x : Config}
    (hx : Function.Injective x) :
    Tendsto (fun k ↦ factor x *
      (M k).centeredFK true ![true,false] (x 2) (x 3) (spectators x)) atTop
      (𝓝 (centered F x).re) := by
  let e : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hw : withPair true false ![true,false] = fourWord 1 ∘ e := by
    funext i; fin_cases i <;> rfl
  have he : withPair (x 2) (x 3) (spectators x) = x ∘ e := by
    funext i; fin_cases i <;> rfl
  have ht := hs.centered_tendsto hp true ![true,false] (x 2) (x 3) (spectators x)
    (he.symm ▸ hx.comp e.injective)
  have hperm := hs.laws.permute (fourWord 1) hx e
  simp only [Bool.not_true, hw, he, hperm] at ht
  simpa only [factor, spectators, centered, normalized, Complex.sub_re, Complex.re_ofReal_mul]
    using ht

theorem Mixing.upper (h : Mixing M) (hs : SpinLimit M F) (hp : PairScaling M) :
    NeutralPairUpper F := by
  intro R hR
  obtain ⟨ρ, C, δ, h₀, h₁, hC, hδ, hm⟩ := h R hR
  obtain ⟨D, hD, hd⟩ := dyadic_mixing ρ h₀ h₁
  refine ⟨(D + 1) * C, by positivity, δ, hδ, ?_⟩
  intro x hx hr ht
  apply le_of_tendsto (lattice_limit hs hp hx)
  filter_upwards [hm x hx hr ht] with k hk
  obtain ⟨q, hq, ⟨a⟩, scale⟩ := hk
  have hc := hd a.m (fun i j ↦ (M k).covariance (a.inner.event i) (a.outer.event j))
    q hq a.far a.near
  rw [← (M k).covariance_increments a.inner a.outer] at hc
  have hf : 0 ≤ factor x := by unfold factor; positivity
  unfold SpinMesh.centeredFK
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hc a.remainder) (pow_nonneg (M k).pos.le _)) hf).trans ?_
  calc
    _ = (D + 1) * (factor x * (M k).scale ^ 4 * q) := by ring
    _ ≤ (D + 1) * (C * envelope x) := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ := by ring

end NeutralPair

namespace SquareBox.ArmInput

/-- No collision estimate for a continuum function is needed if the finite
increment bounds hold along sufficiently large free boxes. -/
theorem upper_of_mixing (A : ArmInput) (h : ∃ R : ℕ → ℕ, ∀ r : ℕ → ℕ,
    (∀ᶠ k in atTop, R k ≤ r k) →
    NeutralPair.Mixing (fun k ↦ mesh A.paperScale A.paperScale_pos k (r k))) :
    NeutralPairUpper A.F := by
  obtain ⟨S, hm⟩ := h
  obtain ⟨R, _, hr⟩ := (exhaustion A.paperScale A.paperScale_pos).threshold A.paper_limit
  let r (k : ℕ) := max (R k) (S k)
  have hs : SpinLimit (fun k ↦ mesh A.paperScale A.paperScale_pos k (r k)) A.F :=
    hr r (Eventually.of_forall fun _ ↦ le_max_left _ _)
  exact (hm r (Eventually.of_forall fun _ ↦ le_max_right _ _)).upper hs
    (hs.pairScaling A.base)

end SquareBox.ArmInput
end StatMech.ThreeState
