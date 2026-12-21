module

public import StatMech.Potts.OpenComponents
public import StatMech.Potts.RandomClusterWeight
public import StatMech.Potts.SquareGraph
public import StatMech.Potts.BallEvents

/-!
# Identifying the finite square random-cluster law

These formulas use the event and component conventions of PottsContinuity-lean
at f458b19, Frozen/Defs.lean, free boundary. We do not import its proof that
the self-dual parameter is critical.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology

namespace StatMech.ThreeState.SquareBox
open Network SpinExhaustion

abbrev boxGraph (r : ℕ) := squareLattice.induce (box r : Set (ℤ × ℤ))
abbrev Bonds (r : ℕ) := (boxGraph r).edgeSet → Bool

/-- The Bernoulli parameter is the odds transform of the spin activity. -/
def selfDual : Set.Icc (0 : ℝ) 1 := rcParam (Real.sqrt 3) (Real.sqrt_nonneg _)

/-- Free law on unordered nearest-neighbour bonds, including isolated vertices. -/
def freeProb (r : ℕ) (P : Bonds r → Prop) : ℝ :=
  freeRCEventProb (fun ω ↦ Nat.card (openGraph (boxGraph r) ω).ConnectedComponent)
    selfDual ⟨3, by norm_num⟩ P

/-- Equality for every event, without an unknown normalization constant. -/
theorem freeProb_eq (k r : ℕ) (P : Bonds r → Prop) :
    freeProb r P = (unscaled k r).event 0 (P ∘ configEquiv (edgeEquiv r)) := by
  rw [SpinMesh.event, pow_zero, one_mul]
  exact ((net r).fk_three_expect_eq_freeRCEventProb (configEquiv (edgeEquiv r))
    (fun ω ↦ Nat.card (openGraph (boxGraph r) ω).ConnectedComponent)
    (card_configEquiv (edgeEquiv r))
    ((net r).count_eq_card_connectedComponent (boxGraph r) (edgeEquiv r) (edgeEquiv_val r)) P).symm

theorem linked_reachable {r : ℕ} (A : Finset (Edge r)) (x y : Vertex r) :
    (net r).Linked A x y ↔
      (openGraph (boxGraph r) (configEquiv (edgeEquiv r) A)).Reachable x y :=
  (net r).linked_iff_reachable (boxGraph r) (edgeEquiv r) (edgeEquiv_val r) A x y

/-- The arm exhaustion uses exactly the complement of an open Euclidean disk. -/
theorem freeProb_arm (R : ℝ) :
    Tendsto (fun r ↦ freeProb r fun ω ↦ ∃ y : Vertex r, R ≤ ‖squarePoint 0 y.val‖ ∧
      (openGraph (boxGraph r) ω).Reachable (armOrigin r) y) atTop (𝓝 (euclideanArm R)) := by
  refine (euclideanArm_tendsto R).congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [freeProb_eq 0, euclideanArmBox]
  apply congrArg ((unscaled 0 r).event 0)
  funext A
  simp only [armEvent, linked_reachable]
  rfl

/-- One path for every required pair, without forbidding extra mergers. -/
theorem freeProb_connections (k : ℕ) {n : ℕ} (B : Setoid (Fin n)) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ freeProb r fun ω ↦ ∀ i j, B i j →
      (openGraph (boxGraph r) ω).Reachable (site k r (x i)) (site k r (x j)))
      atTop (𝓝 (freeConn k n B x)) := by
  refine (freeConn_tendsto k B x).congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [freeProb_eq k, SpinMesh.connectionMass]
  have he : (unscaled k r).scale ^ n = 1 := one_pow n
  rw [SpinMesh.event, SpinMesh.event, he, pow_zero]
  congr 2
  funext A
  have h : (unscaled k r).connects B x A ↔ ∀ i j, B i j →
      (openGraph (boxGraph r) (configEquiv (edgeEquiv r) A)).Reachable
        (site k r (x i)) (site k r (x j)) := by
    exact ⟨fun h i j hij ↦ (linked_reachable A _ _).mp (h hij),
      fun h i j hij ↦ (linked_reachable A _ _).mpr (h i j hij)⟩
  exact if_congr h rfl rfl

end StatMech.ThreeState.SquareBox
