module

public import StatMech.Potts.UnitPair
public import StatMech.Potts.MeshCompactness
public import StatMech.CFT.MobiusForms

/-!
# One-arm point limits and the unit-pair convention

Section 2 of the three-state spin paper uses a field factor `1 / (√C₂ π(M))` at mesh
`1 / M`. Here `M = k + 1`. The T6 inputs concern the bare infinite-volume lattice
moments divided by one arm per insertion. The exact lattice unit-pair convention
and the paper convention give the same continuum hierarchy. The corresponding
three-point coefficient is `C₃ / C₂^(3/2)`.
-/
@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

/-- Point-limit inputs from T6 for the critical square lattice. Here `π` denotes the plane
one-arm probability to a Euclidean radius. The convergence statement allows moving lattice
sites and arbitrary sequences of mesh indices tending to infinity. -/
structure ArmInput where
  π : ℝ → ℝ
  π_pos : ∀ r, 0 < r → 0 < π r
  π_le_one : ∀ r, 0 < r → π r ≤ 1
  C₂ : ℝ
  C₃ : ℝ
  C₂_pos : 0 < C₂
  C₃_pos : 0 < C₃
  raw : Correlations
  point : ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
    ∀ p : ℕ → Fin n → ℤ × ℤ, Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x) →
    Tendsto (fun j ↦ ((π (k j + 1 : ℝ))⁻¹ ^ n) •
      volumeLimit (unscaled (k j)) n s (squarePoint (k j) ∘ p j)) atTop (𝓝 (raw n s x))
  pair : raw 2 ![true,false] ![0,1] = ↑C₂
  three : ThreeForm raw C₃
  mobius : MobiusCovariant raw

namespace ArmInput

variable (A : ArmInput)

/-- The point-spin hierarchy in the unit-pair convention. -/
def F : Correlations := normalize A.raw

def K : ℝ := A.C₃ / A.C₂ ^ ((3 : ℝ) / 2)

theorem K_pos : 0 < A.K :=
  div_pos A.C₃_pos (Real.rpow_pos_of_pos A.C₂_pos _)

theorem F_eq (n : ℕ) (s : Fin n → Bool) (x : Fin n → ℂ) :
    A.F n s x = (Real.sqrt A.C₂)⁻¹ ^ n • A.raw n s x := by
  rw [F, normalize, A.pair, Complex.ofReal_re]

theorem triple : ThreeForm A.F A.K := by
  intro x hx
  have hpow : A.C₂ ^ ((3 : ℝ) / 2) = Real.sqrt A.C₂ ^ 3 := by
    rw [Real.rpow_div_two_eq_sqrt _ A.C₂_pos.le]
    norm_cast
  rw [A.F_eq, A.three x hx, Complex.real_smul, ← Complex.ofReal_mul, K, hpow,
    inv_pow, div_eq_mul_inv, mul_left_comm, mul_assoc]

theorem covariant : MobiusCovariant A.F := by
  intro n s x hx m hd
  rw [A.F_eq, A.F_eq, A.mobius s x hx m hd, mul_smul_comm]

/-- One-arm normalization, before removing the two-point amplitude. -/
def armScale (k : ℕ) : ℝ := (A.π (k + 1 : ℝ))⁻¹

theorem armScale_pos (k : ℕ) : 0 < A.armScale k :=
  inv_pos.mpr (A.π_pos _ (by positivity))

private theorem snap_limit {n : ℕ} (x : Fin n → ℂ) :
    Tendsto (fun k ↦ squareSnap k ∘ x) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i ↦ squareSnap_tendsto (x i)

private theorem snap_volume (k : ℕ) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    volumeLimit (unscaled k) n s (squareSnap k ∘ x) = volumeLimit (unscaled k) n s x := by
  have hs (r : ℕ) : site k r ∘ (squareSnap k ∘ x) = site k r ∘ x :=
    funext fun i ↦ site_snap k r (x i)
  apply congrArg (limUnder atTop)
  funext r
  simp only [SpinMesh.moment, unscaled, mesh, hs]

/-- Specialize the lattice point limit to the lower-left-cell representatives. -/
theorem raw_limit :
    IteratedSpinLimit (mesh A.armScale A.armScale_pos)
      (fun k ↦ volumeLimit (mesh A.armScale A.armScale_pos k)) A.raw := by
  apply IteratedSpinLimit.of_nested (nested A.armScale A.armScale_pos)
  intro n s x hx
  have ht := A.point s x hx id tendsto_id (fun k ↦ cell k ∘ x) (snap_limit x)
  refine ht.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [volume_scale A.armScale A.armScale_pos]
  exact congrArg (fun z : ℂ ↦ A.armScale k ^ n • z) (snap_volume k s x)

/-- The exact lattice normalization by a unit pair has this same continuum limit. -/
theorem limit : IteratedSpinLimit normalized (fun k ↦ volumeLimit (normalized k)) A.F := by
  apply normalize_limit A.armScale A.armScale_pos A.raw_limit
  rw [A.pair, Complex.ofReal_re]
  exact A.C₂_pos

/-- Arbitrary lattice approximations imply off-diagonal continuity. For the `j`th tuple
choose a mesh fine enough to approximate both its locations and its limiting moment. -/
theorem raw_continuous : ContinuousSpins A.raw := by
  intro n s
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  let g (j k : ℕ) := A.armScale k ^ n • volumeLimit (unscaled k) n s (squareSnap k ∘ (y j).val)
  have h (j : ℕ) : ∃ k ≥ j, dist (squareSnap k ∘ (y j).val) (y j).val < 1 / (j + 1 : ℝ) ∧
      dist (g j k) (A.raw n s (y j).val) < 1 / (j + 1 : ℝ) := by
    have ht : Tendsto (g j) atTop (𝓝 (A.raw n s (y j).val)) :=
      A.point s _ (y j).property id tendsto_id (fun k ↦ cell k ∘ (y j).val) (snap_limit _)
    have he : 0 < 1 / (j + 1 : ℝ) := by positivity
    exact ((eventually_ge_atTop j).and
      ((Metric.tendsto_nhds.mp (snap_limit (y j).val) _ he).and
        (Metric.tendsto_nhds.mp ht _ he))).exists
  choose k hk using h
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun j ↦ (hk j).1) tendsto_id
  have hs : Tendsto (fun j ↦ squareSnap (k j) ∘ (y j).val) atTop (𝓝 x.val) := by
    apply ((continuous_subtype_val.tendsto x).comp hy).congr_dist
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg)
    intro j
    dsimp only
    rw [dist_comm]
    exact (hk j).2.1.le
  have ht : Tendsto (fun j ↦ g j (k j)) atTop (𝓝 (A.raw n s x.val)) :=
    A.point s _ x.property k hk' (fun j ↦ cell (k j) ∘ (y j).val) hs
  exact ht.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) (fun j ↦ (hk j).2.2.le))

theorem continuous : ContinuousSpins A.F := by
  intro n s
  rw [funext (A.F_eq n s)]
  exact (A.raw_continuous s).const_smul ((Real.sqrt A.C₂)⁻¹ ^ n)

/-- The field factor used in Section 2, with one-arm radius `M = k+1`. -/
def paperScale (k : ℕ) : ℝ := (Real.sqrt A.C₂ * A.π (k + 1 : ℝ))⁻¹

theorem paperScale_pos (k : ℕ) : 0 < A.paperScale k :=
  inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr A.C₂_pos) (A.π_pos _ (by positivity)))

theorem paper_limit :
    IteratedSpinLimit (mesh A.paperScale A.paperScale_pos)
      (fun k ↦ volumeLimit (mesh A.paperScale A.paperScale_pos k)) A.F := by
  apply IteratedSpinLimit.of_nested (nested A.paperScale A.paperScale_pos)
  intro n s x hx
  rw [A.F_eq]
  refine ((A.raw_limit.mesh s x hx).const_smul _).congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [volume_scale A.armScale A.armScale_pos, volume_scale A.paperScale A.paperScale_pos,
    smul_smul, ← mul_pow, paperScale, armScale, mul_inv]

/-- The two field factors are asymptotically equivalent, though the paper convention
need not have exact unit amplitude at each finite mesh. -/
theorem scale_ratio : Tendsto (fun k ↦ unitScale k / A.paperScale k) atTop (𝓝 1) := by
  have ht := A.paper_limit.mesh ![true,false] ![0,1] (Matrix.injective_pair_iff_ne.mpr zero_ne_one)
  rw [continuum_unit A.limit] at ht
  have hp := ((Complex.continuous_re.tendsto _).comp ht).sqrt
  rw [Complex.one_re, Real.sqrt_one] at hp
  have hi := hp.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine hi.congr' (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, volume_unit_re, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (A.paperScale_pos _).le, mul_inv_rev, div_eq_mul_inv, unitScale]

/-- The exact unit-pair convention preserves convergence along arbitrary lattice
approximations of a separated tuple. -/
theorem normalized_point {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) (hx : Function.Injective x)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (p : ℕ → Fin n → ℤ × ℤ)
    (hp : Tendsto (fun j ↦ squarePoint (k j) ∘ p j) atTop (𝓝 x)) :
    Tendsto (fun j ↦ volumeLimit (normalized (k j)) n s (squarePoint (k j) ∘ p j))
      atTop (𝓝 (A.F n s x)) := by
  have ht := (A.point s x hx k hk p hp).const_smul ((Real.sqrt A.C₂)⁻¹ ^ n)
  have hu := ((A.scale_ratio.comp hk).pow n).smul ht
  rw [one_pow, one_smul, ← A.F_eq] at hu
  refine hu.congr' (Eventually.of_forall fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [volume_scale unitScale unitScale_pos, smul_smul, smul_smul, ← mul_pow, ← mul_pow,
    mul_assoc, ← mul_inv, ← paperScale, div_mul_cancel₀ _ (A.paperScale_pos _).ne']

theorem finite : ∃ M : ℕ → SpinMesh, SpinLimit M A.F := by
  obtain ⟨R, _, hR⟩ := (exhaustion unitScale unitScale_pos).threshold A.limit
  exact ⟨_, hR R (Eventually.of_forall fun _ ↦ le_rfl)⟩

theorem laws : SpinLaws A.F := by
  obtain ⟨_, h⟩ := A.finite
  exact h.laws

theorem base : SpinBase A.F := by
  obtain ⟨_, h⟩ := A.finite
  exact h.mobius_base A.covariant (continuum_unit A.limit)

end ArmInput
end StatMech.ThreeState.SquareBox
