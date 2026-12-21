module

public import StatMech.Analysis.RatioProxy
public import StatMech.CFT.BallCovariance
public import StatMech.CFT.MobiusBalls
public import StatMech.Potts.BallEvents
public import StatMech.Potts.ConnectionSpin
public import StatMech.Potts.EuclideanArm

/-!
# From macroscopic FK events to separated spin limits

T6, Theorem 1 and Corollary 2. The inner filter keeps all lattice approximations
of a separated configuration. Each fixed ball radius has its own mesh cutoff.
The exterior comparison uses one prescribed block partition throughout.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

variable {n : ℕ}

abbrev Marks (n : ℕ) := ℕ × (Fin n → ℤ × ℤ)

/-- Mesh goes to zero while all marked sites tend to their specified centres. -/
def approaching (x : Fin n → ℂ) : Filter (Marks n) :=
  comap Prod.fst atTop ⊓ comap (fun t ↦ squarePoint t.1 ∘ t.2) (𝓝 x)

theorem tendsto_approaching {x : Fin n → ℂ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {p : ℕ → Fin n → ℤ × ℤ} (hp : Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x)) :
    Tendsto (fun j ↦ (k j, p j)) atTop (approaching x) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hk, tendsto_comap_iff.mpr hp⟩

instance approaching_neBot (x : Fin n → ℂ) : (approaching x).NeBot :=
  (tendsto_approaching (x := x) (k := id) (p := fun k ↦ cell k ∘ x) tendsto_id
    (tendsto_pi_nhds.mpr fun i ↦ squareSnap_tendsto (x i))).neBot

def pointRatio (B : Setoid (Fin n)) (t : Marks n) : ℝ :=
  (euclideanArm (t.1 + 1 : ℝ))⁻¹ ^ n * freeConn t.1 n B (squarePoint t.1 ∘ t.2)

def ballRatio (B : Setoid (Fin n)) (r : Fin n → ℝ) (t : Marks n) : ℝ :=
  ballHit t.1 B t.2 r / ∏ i, ballArm t.1 (r i)

/-- Fixed-radius continuum data. Only evaluations on balls and their pole-free
images are used. No correlation function or point limit is part of these data. -/
structure BallData where
  ρ : ℕ → ℝ
  small : Tendsto ρ atTop (𝓝[>] 0)
  p : ℝ → ℝ
  Y : ∀ {n : ℕ}, Setoid (Fin n) → (Fin n → Set ℂ) → ℝ

namespace BallData

variable (D : BallData)

def hits (B : Setoid (Fin n)) (x : Fin n → ℂ) (r : Fin n → ℝ) : ℝ :=
  D.Y B (fun i ↦ Metric.ball (x i) (r i))

/-- The geometric and probabilistic inputs of the ball comparison.
The error may depend on the configuration, partition and vector of radii. -/
structure Estimates : Prop where
  arm_pos : ∀ s : ℝ, 0 < s → ∀ᶠ j in atTop, 0 < D.p (s * D.ρ j)
  arm : ∀ s : ℝ, 0 < s → ∀ᶠ j in atTop,
    Tendsto (fun k ↦ ballArm k (s * D.ρ j)) atTop (𝓝 (D.p (s * D.ρ j)))
  ratio : ∀ s : ℝ, 0 < s → Tendsto (fun j ↦ D.p (s * D.ρ j) / D.p (D.ρ j)) atTop
    (𝓝 (s ^ ((2 : ℝ) / 15)))
  fixedBall : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
    ∀ᶠ j in atTop,
      let r := fun i ↦ s i * D.ρ j
      0 < D.hits B x r ∧ Tendsto (fun t : Marks n ↦ ballHit t.1 B t.2 r)
        (approaching x) (𝓝 (D.hits B x r))
  factor : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ᶠ t in approaching x,
      let v := ballRatio B (fun i ↦ s i * D.ρ j) t
      |pointRatio B t - v| ≤ δ j * v
  mono : ∀ {n : ℕ} (B : Setoid (Fin n)), Monotone (D.Y B)
  image : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ m : Mobius, (∀ i, m.denom (x i) ≠ 0) →
    ∀ᶠ j in atTop, (∀ i, ∀ w ∈ Metric.ball (x i) (D.ρ j), m.denom w ≠ 0) →
      D.Y B (fun i ↦ m.apply '' Metric.ball (x i) (D.ρ j)) = D.hits B x (fun _ ↦ D.ρ j)

end BallData

/-- Canonical connection density. Only singleton-free separated entries are used. -/
def pointDensity : PartitionDensities := fun _ B x ↦ limUnder (approaching x) (pointRatio B)

namespace BallData.Estimates

variable {D : BallData} (H : D.Estimates)
include H

theorem limits (B : Setoid (Fin n)) (hB : NoSingleton B)
    (x : Fin n → ℂ) (hx : Function.Injective x) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    0 < pointDensity n B x ∧ Tendsto (pointRatio B) (approaching x) (𝓝 (pointDensity n B x)) ∧
      Tendsto (fun j ↦ D.hits B x (fun i ↦ s i * D.ρ j) / ∏ i, D.p (s i * D.ρ j))
        atTop (𝓝 (pointDensity n B x)) := by
  obtain ⟨δ, hδ, he⟩ := H.factor B hB x hx s hs
  have hp := eventually_all.mpr fun i ↦ H.arm_pos (s i) (hs i)
  have hm := H.fixedBall B hB x hx s hs
  have ht : Tendsto (@Prod.fst ℕ (Fin n → ℤ × ℤ)) (approaching x) atTop :=
    tendsto_inf_left tendsto_comap
  have h := tendsto_of_ratio_proxy (l := approaching x) (f := pointRatio B)
    (g := fun j ↦ ballRatio B (fun i ↦ s i * D.ρ j))
    (c := fun j ↦ D.hits B x (fun i ↦ s i * D.ρ j) / ∏ i, D.p (s i * D.ρ j)) hδ
    (by
      filter_upwards [hp, hm] with j hj hmj
      exact div_pos hmj.1 (Finset.prod_pos fun i _ ↦ hj i))
    (by
      filter_upwards [hp, hm, eventually_all.mpr fun i ↦ H.arm _ (hs i)] with j hj hmj ha
      exact hmj.2.div (tendsto_finsetProd _ fun i _ ↦ (ha i).comp ht)
        (Finset.prod_pos fun i _ ↦ hj i).ne') he
  obtain ⟨a, ha, hf, hc⟩ := h
  rw [pointDensity, hf.limUnder_eq]
  exact ⟨ha, hf, hc⟩

theorem covariant : PartitionCovariant pointDensity := by
  intro n B hB x hx m hd
  apply ball_covariance (m := m) (Y := D.hits B x) (Z := D.hits B (m.apply ∘ x))
    hd H.arm_pos H.ratio
  · simpa using (H.limits B hB x hx (fun _ ↦ 1) fun _ ↦ one_pos).2.2
  · exact fun s hs ↦ (H.limits B hB _ (m.injective hx hd) s hs).2.2
  intro ε hε hε₁
  filter_upwards [H.image B hB x hx m hd, eventually_all.mpr fun i ↦
    D.small.eventually (m.eventually_ball_sandwich (hd i) hε hε₁)] with j he hj
  rw [← he fun i ↦ (hj i).1]
  exact ⟨H.mono B (fun i ↦ (hj i).2.1), H.mono B (fun i ↦ (hj i).2.2)⟩

theorem scaling : ConnectionScaling freeConn euclideanArm pointDensity := by
  constructor
  · intro k n B x
    exact freeConn_tendsto k B x
  · intro n B hB x hx k hk p hp
    have ht := (H.limits B hB x hx (fun _ ↦ 1) (fun _ ↦ one_pos)).2.1
    simpa only [Function.comp_def, pointRatio] using
      ht.comp (tendsto_approaching (k := k) (p := p) (x := x) hk hp)
  · intro n x hx hB
    exact (H.limits ⊤ hB x hx (fun _ ↦ 1) (fun _ ↦ one_pos)).1
  · exact H.covariant

def armInput : ArmInput := H.scaling.toArmInput euclideanArm_pos euclideanArm_le_one

end BallData.Estimates
end StatMech.ThreeState.SquareBox
