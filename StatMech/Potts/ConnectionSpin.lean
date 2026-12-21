module

public import StatMech.CFT.ConnectionCovariance
public import StatMech.Potts.ArmNormalization

/-!
# Moving FK marks and the normalized three-state field

The increasing events permit mergers between prescribed blocks. We invert only
after taking the volume limit, and commute the second limit with finite sums.
The three-point coefficient is recovered at a single triple by transitivity.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset

namespace StatMech.ThreeState

variable {n : ℕ}
attribute [local instance] markSetoidFintype markSetoidOrder

/-- Weighted Möbius inversion along a changing tuple, with no singleton input. -/
theorem tendsto_exact_moving {P : PartitionDensities} {Q : ℕ → PartitionDensities}
    {w : ℕ → ℝ} {y : ℕ → Fin n → ℂ} {x : Fin n → ℂ} (B : Setoid (Fin n))
    (hB : NoSingleton B) (h : ∀ C : Setoid (Fin n), NoSingleton C →
      Tendsto (fun j ↦ w j * Q j n C (y j)) atTop (𝓝 (P n C x))) :
    Tendsto (fun j ↦ w j * exactDensities (Q j) n B (y j)) atTop
      (𝓝 (exactDensities P n B x)) := by
  simp only [exactDensities, mul_sum]
  apply tendsto_finsetSum
  intro C hC
  simp_rw [mul_left_comm (w _) _ (Q _ _ _ _)]
  have hle : B ≤ C := by simpa only [Finset.mem_Ici] using hC
  exact (h C (hB.mono hle)).const_mul _

namespace SquareBox
open SpinExhaustion

/-- Limit of the increasing events in unscaled free boxes. -/
def FreeConnections (Q : ℕ → PartitionDensities) : Prop :=
  ∀ k {n : ℕ} (B : Setoid (Fin n)) (x : Fin n → ℂ),
    Tendsto (fun r ↦ (unscaled k r).connectionMass n B x) atTop (𝓝 (Q k n B x))

variable {Q : ℕ → PartitionDensities}

theorem FreeConnections.exact_limit (h : FreeConnections Q) (k : ℕ)
    (B : Setoid (Fin n)) (hB : NoSingleton B) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ (unscaled k r).partitionMass n B x) atTop
      (𝓝 (exactDensities (Q k) n B x)) := by
  simp only [SpinMesh.partitionMass_eq]
  simpa only [one_mul] using tendsto_exact_moving (Q := fun r ↦ (unscaled k r).connectionMass)
    (P := Q k) (w := fun _ ↦ 1) (y := fun _ ↦ x) (x := x) B hB
    (fun C _ ↦ by simpa only [one_mul] using h k C x)

theorem FreeConnections.spin (h : FreeConnections Q) (k : ℕ) (s : Fin n → Bool)
    (x : Fin n → ℂ) :
    volumeLimit (unscaled k) n s x = partitionSpin (exactDensities (Q k)) n s x := by
  apply tendsto_nhds_unique ((nested (fun _ ↦ 1) (fun _ ↦ zero_lt_one) k).tendsto s x)
  simp only [SpinMesh.moment_partitionSpin, partitionSpin]
  exact (tendsto_finsetSum _ fun B hB ↦ h.exact_limit k B (noSingleton_of_neutral hB) x).ofReal

/-- The point input concerns only increasing connection events. No spins,
exact patterns, amplitude constants or chiral data are supplied. -/
structure ConnectionScaling (Q : ℕ → PartitionDensities) (π : ℝ → ℝ)
    (P : PartitionDensities) : Prop where
  volume : FreeConnections Q
  point : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B →
    ∀ x, Function.Injective x → ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    ∀ p : ℕ → Fin n → ℤ × ℤ, Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x) →
    Tendsto (fun j ↦ (π (k j + 1 : ℝ))⁻¹ ^ n * Q (k j) n B (squarePoint (k j) ∘ p j))
      atTop (𝓝 (P n B x))
  positive : ∀ {n : ℕ} (x : Fin n → ℂ), Function.Injective x → NoSingleton (⊤ : Setoid (Fin n)) →
    0 < P n ⊤ x
  covariant : PartitionCovariant P

namespace ConnectionScaling

variable {π : ℝ → ℝ} {P : PartitionDensities} (h : ConnectionScaling Q π P)
include h

theorem spin_point (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (p : ℕ → Fin n → ℤ × ℤ)
    (hp : Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x)) :
    Tendsto (fun j ↦ (π (k j + 1 : ℝ))⁻¹ ^ n •
      volumeLimit (unscaled (k j)) n s (squarePoint (k j) ∘ p j)) atTop
      (𝓝 (partitionSpin (exactDensities P) n s x)) := by
  simp only [h.volume.spin, partitionSpin, Complex.real_smul, ← Complex.ofReal_mul, mul_sum]
  refine (tendsto_finsetSum _ fun B hB ↦ ?_).ofReal
  exact tendsto_exact_moving (Q := Q ∘ k) (P := P) (w := fun j ↦ (π (k j + 1 : ℝ))⁻¹ ^ n)
    (y := fun j ↦ squarePoint (k j) ∘ p j) B (noSingleton_of_neutral hB)
    (fun C hC ↦ h.point C hC x hx k hk p hp)

theorem exact_nonneg (hπ : ∀ r, 0 < r → 0 < π r) (B : Setoid (Fin n))
    (hB : NoSingleton B) {x : Fin n → ℂ} (hx : Function.Injective x) :
    0 ≤ exactDensities P n B x := by
  have hs : Tendsto (fun j ↦ squarePoint j ∘ (cell j ∘ x)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i ↦ squareSnap_tendsto (x i)
  apply ge_of_tendsto (tendsto_exact_moving (Q := Q) (P := P) (x := x)
    (w := fun j ↦ (π (j + 1 : ℝ))⁻¹ ^ n) (y := fun j ↦ squarePoint j ∘ (cell j ∘ x))
    B hB fun C hC ↦ h.point C hC x hx id tendsto_id (fun j ↦ cell j ∘ x) hs)
  filter_upwards with j
  have hpos := hπ (j + 1 : ℝ) (by positivity)
  apply mul_nonneg (by positivity)
  exact ge_of_tendsto (h.volume.exact_limit j B hB _) <|
    Eventually.of_forall fun r ↦ (unscaled j r).event_nonneg _ _

theorem neutral_pos (hπ : ∀ r, 0 < r → 0 < π r) (s : Fin n → Bool)
    (hs : ∑ i, clock (s i) = 0) {x : Fin n → ℂ} (hx : Function.Injective x) :
    0 < (partitionSpin (exactDensities P) n s x).re := by
  apply lt_of_lt_of_le _ (partitionSpin_lower s hs x fun B hB ↦ h.exact_nonneg hπ B hB hx)
  rw [exactDensities_top]
  exact h.positive x hx (noSingleton_of_neutral (top_mem_neutralPartitions hs))

/-- The full point input of Section 2 follows from FK densities. -/
def toArmInput (hπ : ∀ r, 0 < r → 0 < π r) (hu : ∀ r, 0 < r → π r ≤ 1) : ArmInput := by
  let F := partitionSpin (exactDensities P)
  let x := fun i : Fin 3 ↦ (i.val : ℂ)
  have hx : Function.Injective x := fun _ _ e ↦ Fin.ext (Nat.cast_injective (R := ℂ) e)
  have hc : MobiusCovariant F := PartitionCovariant.spin (PartitionCovariant.exactDensities h.covariant)
  refine ⟨π, hπ, hu, P 2 ⊤ ![0,1], (F 3 (fun _ ↦ true) x).re / threeFactor x,
    ?_, ?_, F, h.spin_point, ?_, MobiusCovariant.threeForm hc hx ?_, hc⟩
  · apply h.positive _ (Matrix.injective_pair_iff_ne.mpr zero_ne_one)
    exact noSingleton_of_neutral (top_mem_neutralPartitions (s := ![true,false]) (by
      rw [Fin.sum_univ_two]
      decide))
  · apply div_pos (h.neutral_pos hπ _ _ hx) (threeFactor_pos hx)
    rw [Fin.sum_univ_three]
    decide
  · simp only [F, partitionSpin_two, exactDensities_top]
  · simp only [F, partitionSpin, Complex.ofReal_re]

end ConnectionScaling
end SquareBox
end StatMech.ThreeState
