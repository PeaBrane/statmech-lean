module

public import StatMech.CFT.EndpointTransfer
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Detecting an annular transition on primary states

At position one the Ward commutator on two homogeneous states is a scalar
times their matrix coefficient. Transferring a negative mode from either
endpoint lowers the total level. The dense span argument uses continuity of
the annular insertion, without a continuity requirement on individual modes.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace StatMech

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Homogeneous generators at total descendant level n. The index X can
distinguish the two chiralities. Only the values of modes on the generators
are used. In particular, positive modes can yield linear combinations. -/
structure ModeTower (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  state : ℕ → Set H
  mode : X → ℤ → H → H
  weight : X → H → ℂ
  lower : ∀ χ k, 0 < k → ∀ n u, u ∈ state n →
    mode χ k u ∈ Submodule.span ℂ {v | ∃ m < n, v ∈ state m}
  raise : ∀ n, state (n + 1) ⊆ (Submodule.span ℂ
    {w | ∃ χ k, 0 < k ∧ ∃ m ≤ n, ∃ v ∈ state m, mode χ (-k) v = w} : Set H)

namespace ModeTower
variable (A B : ModeTower X H) (T : H →L[ℂ] H)

/-- Mode factors arising from the choice of a local coordinate. They
can differ at the two ends of an annulus. -/
structure Scale (X : Type*) where
  factor : X → ℤ → ℂ
  ne : ∀ χ k, factor χ k ≠ 0
  zero : ∀ χ, factor χ 0 = 1

/-- Rescale the input coordinate relative to the insertion point. In the
two chiralities z denotes the point and its complex conjugate respectively. -/
def Scale.ket (r : ℝ) (hr : 0 < r) (z : X → ℂ) (hz : ∀ χ, z χ ≠ 0) : Scale X where
  factor χ k := ((r : ℂ) / z χ) ^ k
  ne χ _ := zpow_ne_zero _ (div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (hz χ))
  zero _ := zpow_zero _

/-- At infinity p is the reciprocal outer radius. The first slot of the
matrix coefficient is conjugate linear. -/
def Scale.bra (p : ℝ) (hp : 0 < p) (z : X → ℂ) (hz : ∀ χ, z χ ≠ 0) : Scale X where
  factor χ k := (starRingEnd ℂ (((p : ℂ) * z χ) ^ k))
  ne χ k := by
    have he := zpow_ne_zero k (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (hz χ))
    intro e
    apply he
    simpa only [starRingEnd_self_apply, map_zero] using congrArg (starRingEnd ℂ) e
  zero _ := by simp

/-- Rescaling each mode preserves generation and lowering. There is no
need to invert a damping operator on the completed Hilbert space. -/
def rescale (f : Scale X) : ModeTower X H where
  state := A.state
  mode χ k v := f.factor χ k • A.mode χ k v
  weight := A.weight
  lower χ k hk n u hu := Submodule.smul_mem _ _ (A.lower χ k hk n u hu)
  raise n := by
    refine Set.Subset.trans (A.raise n) ?_
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_le.mpr
    rintro w ⟨χ,k,hk,m,hm,v,hv,rfl⟩
    apply (Submodule.smul_mem_iff _ (f.ne χ (-k))).mp
    exact Submodule.subset_span ⟨χ,k,hk,m,hm,v,hv,rfl⟩

/-- The part of the Hilbert space seen by finite descendants. -/
def sector : Submodule ℂ H :=
  (Submodule.span ℂ {v | ∃ n, v ∈ A.state n}).topologicalClosure

/-- Signed contour transfer at z = 1 after evaluating the derivative by
homogeneity. B is the outgoing tower, A the incoming one. -/
def Ward (h : ℂ) : Prop :=
  ∀ (χ : X) (k : ℤ) (n m : ℕ) (u v : H), u ∈ B.state n → v ∈ A.state m →
    ⟪B.mode χ (-k) u, T v⟫_ℂ - ⟪u, T (A.mode χ k v)⟫_ℂ =
      ((starRingEnd ℂ) (B.weight χ u) - A.weight χ v + k * h) * ⟪u, T v⟫_ℂ

/-- The zero mode acts diagonally on the chosen homogeneous generators. -/
def Homogeneous : Prop :=
  ∀ χ n u, u ∈ A.state n → A.mode χ 0 u = A.weight χ u • u

/-- The derivative term can depend on the two vectors and the chirality.
Its independence of the mode index is essential. -/
def Signed (h : ℂ) : Prop :=
  ∀ (χ : X) (n m : ℕ) (u v : H), u ∈ B.state n → v ∈ A.state m →
    ∃ d : ℂ, ∀ k : ℤ, ⟪B.mode χ (-k) u, T v⟫_ℂ - ⟪u, T (A.mode χ k v)⟫_ℂ =
      d + ((k : ℂ) + 1) * h * ⟪u, T v⟫_ℂ

private theorem on_span {s : Set H} {F : H →L[ℂ] ℂ} (hf : ∀ x ∈ s, F x = 0)
    {x : H} (hx : x ∈ Submodule.span ℂ s) : F x = 0 :=
  let hs : Submodule.span ℂ s ≤ LinearMap.ker F.toLinearMap :=
    Submodule.span_le.mpr fun ⦃x⦄ hx ↦ hf x hx
  hs hx

private theorem on_closed_span {s : Set H} {F : H →L[ℂ] ℂ} (hf : ∀ x ∈ s, F x = 0)
    {x : H} (hx : x ∈ (Submodule.span ℂ s).topologicalClosure) : F x = 0 :=
  let hs : Submodule.span ℂ s ≤ LinearMap.ker F.toLinearMap :=
    Submodule.span_le.mpr fun ⦃x⦄ hx ↦ hf x hx
  (Submodule.topologicalClosure_minimal _ hs F.isClosed_ker) hx

variable {A B T} {h : ℂ}

/-- Pass from the Ward equation in two disk coordinates to unit position.
The output mode increases energy by k, the input mode decreases it by k.
The common derivative term d includes the coordinate factor z. -/
theorem signed_of_coordinates {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {z : X → ℂ} (hz : ∀ χ, z χ ≠ 0)
    (hw : ∀ (χ : X) (n m : ℕ) (u v : H), u ∈ B.state n → v ∈ A.state m →
      ∃ d : ℂ, ∀ k : ℤ,
        (p : ℂ) ^ (-k) * ⟪B.mode χ (-k) u, T v⟫_ℂ -
        (r : ℂ) ^ k * ⟪u, T (A.mode χ k v)⟫_ℂ =
        (z χ) ^ k * (d + ((k : ℂ) + 1) * h * ⟪u, T v⟫_ℂ)) :
    (A.rescale (.ket r hr z hz)).Signed (B.rescale (.bra p hp z hz)) T h := by
  intro χ n m u v hu hv
  obtain ⟨d,hd⟩ := hw χ n m u v hu hv
  refine ⟨d, fun k ↦ ?_⟩
  simp only [rescale, Scale.ket, Scale.bra, inner_smul_left, map_smul, inner_smul_right,
    starRingEnd_self_apply, mul_zpow, inv_zpow, zpow_neg (z χ), div_eq_mul_inv]
  rw [← inv_mul_cancel_left₀ (zpow_ne_zero k (hz χ)) (d + _), ← hd k]
  ring

/-- Remove the two disk dilations on eigenvectors of total energies b and a. -/
def physical (p r b a : ℝ) (m : ℂ) : ℂ :=
  ((p ^ (-b) : ℝ) : ℂ) * ((r ^ (-a) : ℝ) : ℂ) * m

/-- Convert the physical signed Ward identity to a statement about the
bounded map T. The scalar derivative includes the factor z. Energy labels
refer to the original unshifted vectors. No uniform inverse is needed. -/
theorem signed_of_physical {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {z : X → ℂ} (hz : ∀ χ, z χ ≠ 0)
    (hw : ∀ (χ : X) (n m : ℕ) (u v : H), u ∈ B.state n → v ∈ A.state m →
      ∃ (b a : ℝ) (D : ℂ), ∀ k : ℤ,
        physical p r (b + k) a ⟪B.mode χ (-k) u, T v⟫_ℂ -
        physical p r b (a - k) ⟪u, T (A.mode χ k v)⟫_ℂ =
        (z χ) ^ k * (D + ((k : ℂ) + 1) * h * physical p r b a ⟪u, T v⟫_ℂ)) :
    (A.rescale (.ket r hr z hz)).Signed (B.rescale (.bra p hp z hz)) T h := by
  apply signed_of_coordinates hr hp hz
  intro χ n m u v hu hv
  obtain ⟨b,a,D,hd⟩ := hw χ n m u v hu hv
  let c := ((p ^ (-b) : ℝ) : ℂ) * ((r ^ (-a) : ℝ) : ℂ)
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne')
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne')
  refine ⟨D / c, fun k ↦ ?_⟩
  have he := hd k
  have eb : -(b + k) = -b + ((-k : ℤ) : ℝ) := by simp [add_comm]
  have ea : -(a - k) = -a + (k : ℝ) := by ring
  simp only [physical, eb, ea, Real.rpow_add hp, Real.rpow_add hr,
    Real.rpow_intCast, Complex.ofReal_mul, Complex.ofReal_zpow] at he
  apply mul_left_cancel₀ hc
  have hdiv : c * (D / c) = D := mul_div_cancel₀ D hc
  dsimp [c] at hdiv ⊢
  linear_combination he - (z χ) ^ k * hdiv

/-- Normalizing the radii does not change the zero mode. -/
theorem Homogeneous.rescale (ha : A.Homogeneous) (f : Scale X) :
    (A.rescale f).Homogeneous := by
  intro χ n u hu
  change f.factor χ 0 • A.mode χ 0 u = A.weight χ u • u
  rw [f.zero, one_smul, ha χ n u hu]

/-- Subtracting the zero mode eliminates the derivative. -/
theorem Signed.ward (hw : A.Signed B T h) (ha : A.Homogeneous) (hb : B.Homogeneous) :
    A.Ward B T h := by
  intro χ k n m u v hu hv
  obtain ⟨d,hd⟩ := hw χ n m u v hu hv
  have hz := hd 0
  rw [neg_zero, hb χ n u hu, ha χ m v hv, inner_smul_left, map_smul, inner_smul_right,
    Int.cast_zero] at hz
  linear_combination hd k - hz

/-- The primary matrix elements determine vanishing on every pair of
finite levels, with unrestricted multiplicities. -/
theorem Ward.vanish (hw : A.Ward B T h)
    (hp : ∀ u ∈ B.state 0, ∀ v ∈ A.state 0, ⟪u, T v⟫_ℂ = 0)
    {n m : ℕ} {u v : H} (hu : u ∈ B.state n) (hv : v ∈ A.state m) :
    ⟪u, T v⟫_ℂ = 0 := by
  induction l : n + m using Nat.strong_induction_on generalizing n m u v with
  | ind d ih =>
    rcases n with _ | n
    · rcases m with _ | m
      · exact hp _ hu _ hv
      refine on_span (F := (innerSL ℂ u).comp T) ?_ (A.raise m hv)
      rintro _ ⟨χ,k,hk,b,hb,w,hw',rfl⟩
      have hzero := ih (0 + b) (by omega) hu hw' rfl
      have hpos : B.mode χ k u = 0 := by
        have hl := B.lower χ k hk 0 u hu
        simpa using hl
      have ht := hw χ (-k) 0 b u w hu hw'
      rw [neg_neg, hpos, inner_zero_left, hzero, mul_zero, zero_sub, neg_eq_zero] at ht
      exact ht
    · apply inner_eq_zero_symm.mpr
      refine on_span (F := innerSL ℂ (T v)) ?_ (B.raise n hu)
      rintro _ ⟨χ,k,hk,b,hb,w,hw',rfl⟩
      apply inner_eq_zero_symm.mp
      have hzero := ih (b + m) (by omega) hw' hv rfl
      have hpos : ⟪w, T (A.mode χ k v)⟫_ℂ = 0 := by
        refine on_span (F := (innerSL ℂ w).comp T) ?_ (A.lower χ k hk m v hv)
        rintro y ⟨a,ha,hy⟩
        exact ih (b + a) (by omega) hw' hy rfl
      have ht := hw χ k b m w v hw' hv
      rw [hpos, sub_zero, hzero, mul_zero] at ht
      exact ht

/-- Passage to the completions uses boundedness of the insertion only. -/
theorem Ward.detect (hw : A.Ward B T h) {x : H}
    (hx : x ∈ A.sector) (hy : T x ∈ B.sector) (hn : T x ≠ 0) :
    ∃ u ∈ B.state 0, ∃ v ∈ A.state 0, ⟪u, T v⟫_ℂ ≠ 0 := by
  by_contra! hp
  apply hn
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine on_closed_span (F := innerSL ℂ (T x)) ?_ hy
  rintro u ⟨n,hu⟩
  apply inner_eq_zero_symm.mpr
  refine on_closed_span (F := (innerSL ℂ u).comp T) ?_ hx
  rintro v ⟨m,hv⟩
  exact hw.vanish hp hu hv

/-- Two bounded insertions obeying the same Ward law agree on the incoming
sector as soon as their primary matrix elements agree there. -/
theorem Ward.equal {U : H →L[ℂ] H} (ht : A.Ward B T h) (hu : A.Ward B U h)
    (hp : ∀ u ∈ B.state 0, ∀ v ∈ A.state 0, ⟪u, T v⟫_ℂ = ⟪u, U v⟫_ℂ)
    {x : H} (hx : x ∈ A.sector) (hT : T x ∈ B.sector) (hU : U x ∈ B.sector) :
    T x = U x := by
  have hw : A.Ward B (T - U) h := by
    intro χ k n m u v hv hw
    simp only [sub_apply, inner_sub_right]
    linear_combination ht χ k n m u v hv hw - hu χ k n m u v hv hw
  by_contra hne
  obtain ⟨u,hu',v,hv',hn⟩ :=
    hw.detect hx (B.sector.sub_mem hT hU) (sub_ne_zero.mpr hne)
  exact hn (by simp [inner_sub_right, hp u hu' v hv'])

end ModeTower
namespace ThreeState.Kac.Radial

variable {I : Type*} (R : Radial I H)

/-- The projected annular matrix on a fixed outgoing sector. -/
def block (hc : ∀ s, Continuous (R.insert s)) (s : I) (j : Labels) : H →L[ℂ] H :=
  (R.proj j).comp ⟨R.insert s, hc s⟩

/-- It suffices to test the primary vectors themselves. The projected
spin insertion can have arbitrary descendant multiplicities. -/
theorem detected_of_ward (P : Labels → ModeTower X H)
    (hc : ∀ s, Continuous (R.insert s)) (hs : ∀ i v, R.proj i v ∈ (P i).sector)
    (L R' : I → ModeTower.Scale X)
    (hw : ∀ s i j, ((P i).rescale (L s)).Ward ((P j).rescale (R' s))
      (R.block hc s j) (1 / 15))
    (hp : ∀ s i j, ∀ u ∈ (P j).state 0, ∀ v ∈ (P i).state 0,
      ⟪u, R.proj j (R.insert s v)⟫_ℂ ≠ 0 → Tests i.1 j.1 ∧ Tests i.2 j.2) :
    R.Detected := by
  intro s i j v hn
  obtain ⟨a,ha,b,hb,hne⟩ :=
    (hw s i j).detect (hs i v) (hs j (R.insert s (R.proj i v))) hn
  exact hp s i j a ha b hb hne

/-- Analytic inputs for the annular insertion. At level zero both chiral
three-point functionals evaluate to the actual matrix element. Each
functional supplies the contour identities for all three slots. -/
structure WardData (X : Type*) where
  P : Labels → ModeTower X H
  continuous : ∀ s, Continuous (R.insert s)
  cover : ∀ i v, R.proj i v ∈ (P i).sector
  homogeneous : ∀ i, (P i).Homogeneous
  incoming : I → ModeTower.Scale X
  outgoing : I → ModeTower.Scale X
  signed : ∀ s i j, ((P i).rescale (incoming s)).Signed ((P j).rescale (outgoing s))
    (R.block continuous s j) (1 / 15)
  primary : ∀ s i j, ∀ u ∈ (P j).state 0, ∀ v ∈ (P i).state 0,
    let m := ⟪u, R.proj j (R.insert s v)⟫_ℂ
    PrimaryCoefficient i.1 j.1 m ∧ PrimaryCoefficient i.2 j.2 m

variable {R}

/-- Ward transfer suffices for primary detection on the completed sectors. -/
theorem WardData.detected (D : R.WardData X) : R.Detected := by
  apply R.detected_of_ward D.P D.continuous D.cover D.incoming D.outgoing
    (fun s i j ↦ (D.signed s i j).ward ((D.homogeneous i).rescale _)
      ((D.homogeneous j).rescale _))
  intro s i j u hu v hv hn
  obtain ⟨hl,hr⟩ := D.primary s i j u hu v hv
  exact ⟨hl.tests hn,hr.tests hn⟩

/-- The necessary two-sided fusion rule from the annular Ward data.
No selection rule is assumed on descendants or on primary states. -/
theorem WardData.fusion (D : R.WardData X) (hd : R.Generated) (s : I)
    (i j : Labels) (v : H) (hn : R.proj j (R.insert s (R.proj i v)) ≠ 0) :
    ∃ a b c d : Fin 6, i = (emb a, emb b) ∧ j = (emb c, emb d) ∧
      (NeutralLabel a b ∨ ChargedLabel a b) ∧
      (NeutralLabel c d ∨ ChargedLabel c d) ∧
      admissible a c ∧ admissible b d :=
  R.fusion_graph hd D.detected s i j v hn

end ThreeState.Kac.Radial
end StatMech
