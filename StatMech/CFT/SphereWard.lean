module

public import StatMech.CFT.GradeTransfer
public import StatMech.CFT.SphereIdentification

/-!
# From the primary tensors to products between finite-energy states

The last step in §12 of the revised three-state Potts paper uses Ward contours
at three punctures. At a chosen puncture move a negative mode to the other two
punctures with a vector field vanishing at both. Its regular part at the chosen
puncture may contribute a zero mode. In coordinates 0, 1, ∞, the field
`z^(1-n) - z` works at zero. We only need that the Laurent coefficients in the
chosen coordinates are the same for both theories.

First propagate along one leg while the other two belong to sets invariant
under nonnegative modes. Starting with multiples of tops and then allowing
all states on each leg gives the full result without choosing descendant bases.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.GradeTransfer
open ProductSupport ProbeSewing

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

abbrev Tensor (H : Type*) := H → H → H → ℂ

def rotate (T : Tensor H) : Tensor H := fun x y z ↦ T z x y

/-- Signed Laurent coefficients for one choice of puncture. The natural index
at the other punctures starts at zero because the vector field vanishes there. -/
structure Residues where
  self : Bool → ℤ → ℂ
  next : Bool → ℤ → ℕ → ℂ
  last : Bool → ℤ → ℕ → ℂ

structure Leg (A : Frame H) (c : Residues) (T : Tensor H) : Prop where
  add : ∀ x x' y z, T (x + x') y z = T x y z + T x' y z
  smul : ∀ r : ℂ, ∀ x y z, T (r • x) y z = r * T x y z
  move : ∀ s m, m < 0 → ∀ x y z,
    HasSum (fun k : ℕ ↦ c.next s m k * T x ((A.action s).mode k y) z +
      c.last s m k * T x y ((A.action s).mode k z))
      (T ((A.action s).mode m x) y z - c.self s m * T ((A.action s).mode 0 x) y z)

structure Ward (A : Frame H) (c : Fin 3 → Residues) (T : Tensor H) : Prop where
  first : Leg A (c 0) T
  second : Leg A (c 1) (rotate T)
  third : Leg A (c 2) (rotate (rotate T))

variable {A : Frame H} {B : Frame K} {T : Tensor H} {U : Tensor K}

namespace Frame

def Stable (A : Frame H) (Y : Set H) : Prop :=
  ∀ s (k : ℕ) y, y ∈ Y → (A.action s).mode k y ∈ Y

def lines (A : Frame H) : Set H := {x | ∃ i r, x = (r : ℂ) • A.top i}

theorem stable_lines (A : Frame H) : A.Stable A.lines := by
  rintro s (_ | k) _ ⟨i, r, rfl⟩
  · exact ⟨i, r * weight i s, by rw [map_smul, Nat.cast_zero, (A.highest i s).energy,
      smul_smul]⟩
  · exact ⟨i, 0, by rw [map_smul, (A.highest i s).positive _ (by positivity),
      smul_zero, zero_smul]⟩

theorem stable_univ (A : Frame H) : A.Stable Set.univ := fun _ _ _ _ ↦ Set.mem_univ _

/-- To prove membership in a linear subspace it suffices to handle negative
modes on joint eigenvectors already in the subspace. -/
theorem by_eigenvectors (A : Frame H) (V : Submodule ℂ H)
    (top : ∀ i, A.top i ∈ V)
    (step : ∀ s m, m < 0 → ∀ x ∈ V,
      (∀ t, ∃ e : ℂ, (A.action t).mode 0 x = e • x) → (A.action s).mode m x ∈ V) :
    V = ⊤ := by
  let S : Set H := {x | x ∈ V ∧ ∀ t, ∃ e : ℂ, (A.action t).mode 0 x = e • x}
  have hw : Submodule.span ℂ S = ⊤ := by
    refine A.generated _ (fun i ↦ Submodule.subset_span
      ⟨top i, fun t ↦ ⟨_, (A.highest i t).energy⟩⟩) ?_
    intro s m hm x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      refine Submodule.subset_span ⟨step s m hm x h.1 h.2, ?_⟩
      intro t
      obtain ⟨e, he⟩ := h.2 t
      by_cases ht : t = s
      · subst t
        exact ⟨_, Virasoro.energy_shift he m⟩
      · exact ⟨e, by rw [A.commute t s ht, he, map_smul]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  exact top_unique (hw ▸ (show Submodule.span ℂ S ≤ V from
    Submodule.span_le.mpr fun _ h ↦ h.1))

end Frame

private theorem propagate {c : Residues} (ht : Leg A c T) (hu : Leg B c U)
    {Y Z : Set H} (hy : A.Stable Y) (hz : A.Stable Z)
    (base : ∀ i, ∀ y ∈ Y, ∀ z ∈ Z, T (A.top i) y z =
      U (B.top i) (A.identify B y) (A.identify B z)) :
    ∀ x, ∀ y ∈ Y, ∀ z ∈ Z, T x y z =
      U (A.identify B x) (A.identify B y) (A.identify B z) := by
  let V : Submodule ℂ H :=
    { carrier := {x | ∀ y ∈ Y, ∀ z ∈ Z, T x y z =
        U (A.identify B x) (A.identify B y) (A.identify B z)}
      zero_mem' := by
        intro y _ z _
        have h₁ : T 0 y z = 0 := by simpa using ht.smul 0 0 y z
        rw [map_zero, h₁]
        simpa using (hu.smul 0 0 (A.identify B y) (A.identify B z)).symm
      add_mem' := by
        intro x x' h h' y yy z zz
        rw [ht.add, map_add, hu.add, h y yy z zz, h' y yy z zz]
      smul_mem' := by
        intro r x h y yy z zz
        rw [ht.smul, map_smul, hu.smul, h y yy z zz] }
  have hv : V = ⊤ := by
    refine A.by_eigenvectors V ?_ ?_
    · intro i y yy z zz
      rw [A.identify_top, base i y yy z zz]
    intro s m hm x hx he y yy z zz
    change ∀ y ∈ Y, ∀ z ∈ Z, T x y z = _ at hx
    have h := ht.move s m hm x y z
    have h' := hu.move s m hm (A.identify B x) (A.identify B y) (A.identify B z)
    have hsum := h.unique (h'.congr_fun (fun k ↦ by
      rw [hx _ (hy s k y yy) z zz, hx _ yy _ (hz s k z zz), A.intertwines, A.intertwines]))
    obtain ⟨e, he⟩ := he s
    rw [← A.intertwines B s 0, he, ht.smul, map_smul, hu.smul, hx y yy z zz] at hsum
    rw [A.intertwines]
    exact sub_left_inj.mp hsum
  intro x
  exact (show x ∈ V by rw [hv]; exact Submodule.mem_top)

private theorem Ward.scale {c : Fin 3 → Residues} (h : Ward A c T) (r t : ℂ) (x y z : H) :
    T x (r • y) (t • z) = r * (t * T x y z) :=
  (h.second.smul r y (t • z) x).trans (congrArg (r * ·) (h.third.smul t z x y))

/-- Primary values determine all three-point matrix elements. The proof
moves negative modes off one leg at a time. -/
theorem Ward.extend {c : Fin 3 → Residues} (ht : Ward A c T) (hu : Ward B c U)
    (base : ∀ i j k, T (A.top i) (A.top j) (A.top k) = U (B.top i) (B.top j) (B.top k)) :
    ∀ x y z, T x y z = U (A.identify B x) (A.identify B y) (A.identify B z) := by
  have first := propagate ht.first hu.first A.stable_lines A.stable_lines (by
    rintro i _ ⟨j, r, rfl⟩ _ ⟨k, t, rfl⟩
    rw [map_smul, map_smul, A.identify_top, A.identify_top, ht.scale, hu.scale, base])
  have second := propagate ht.second hu.second A.stable_lines A.stable_univ (by
    intro j z hz x _
    simpa only [rotate, A.identify_top] using
      first x (A.top j) ⟨j, 1, (one_smul _ _).symm⟩ z hz)
  have third := propagate ht.third hu.third A.stable_univ A.stable_univ (by
    intro k x _ y _
    simpa only [rotate, A.identify_top] using
      second y (A.top k) ⟨k, 1, (one_smul _ _).symm⟩ x (Set.mem_univ _))
  exact fun x y z ↦ third z x (Set.mem_univ _) y (Set.mem_univ _)

abbrev Modes := List (Bool × ℤ)

/-- Grade shift seen by a bra test, for either chirality. -/
def shift (t : Bool) : Modes → ℂ
  | [] => 0
  | (s, m) :: w => (if t = s then (m : ℂ) else 0) + shift t w

def Frame.Grade (A : Frame H) (e : Bool → ℂ) (x : H) : Prop :=
  ∀ t, (A.action t).mode 0 x = e t • x

theorem Frame.Grade.mode {x : H} {e : Bool → ℂ} (h : A.Grade e x) (s : Bool) (m : ℤ) :
    A.Grade (fun t ↦ e t - if t = s then (m : ℂ) else 0) ((A.action s).mode m x) := by
  intro t
  by_cases ht : t = s
  · subst t
    simpa using Virasoro.energy_shift (h s) m
  · simp only [A.commute t s ht, h t, map_smul, ht, ↓reduceIte, sub_zero]

theorem Frame.Grade.word {x : H} {e : Bool → ℂ} (h : A.Grade e x) (w : Modes) :
    A.Grade (fun t ↦ e t - shift t w) (A.word w x) := by
  induction w generalizing e x with
  | nil => simpa [Frame.word, shift] using h
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    simpa only [Frame.word, LinearMap.comp_apply, shift, sub_add_eq_sub_sub]
      using ih (h.mode s m)

theorem Frame.test_energy (A : Frame H) (i : Label) (s : Bool) (x : H) :
    A.test i ((A.action s).mode 0 x) = weight i s * A.test i x := by
  have h := A.matched A x
  generalize A.identify A x = y at h
  induction h with
  | zero => simp
  | top j =>
    rw [(A.highest j s).energy, map_smul, smul_eq_mul, A.dual]
    split
    next he => rw [he]
    next => simp
  | add _ _ hu hv => rw [map_add, map_add, map_add, hu, hv, mul_add]
  | smul c _ hu => rw [map_smul, map_smul, map_smul, hu, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | lower t n hn =>
    rw [A.lower i t n hn, mul_zero]
    by_cases he : s = t
    · subst t
      rw [(A.action s).comm, ite_eq_right (by omega), zero_add, map_add, map_add, map_smul,
        A.lower i s n hn, A.lower i s n hn, map_zero, smul_zero, add_zero, add_zero]
    rw [A.commute s t he, A.lower i t n hn]

def reaches (e : Bool → ℂ) (i : Label) (w : Modes) : Prop :=
  ∀ t, e t - shift t w = weight i t

theorem Frame.Grade.vanish {x : H} {e : Bool → ℂ} (h : A.Grade e x)
    {i : Label} {w : Modes} (hm : ¬ reaches e i w) : A.test i (A.word w x) = 0 := by
  by_contra hn
  apply hm
  intro t
  have ht := A.test_energy i t (A.word w x)
  rw [h.word w t, map_smul, smul_eq_mul] at ht
  exact mul_right_cancel₀ hn ht

/-- Reverse the order and signs of modes on the incoming dual. -/
def Frame.bra (A : Frame H) (i : Label) : Modes → H
  | [] => A.top (ProductSupport.dual i)
  | (s, m) :: w => (A.action s).mode (-m) (A.bra i w)

theorem Frame.identify_bra (A : Frame H) (B : Frame K) (i : Label) (w : Modes) :
    A.identify B (A.bra i w) = B.bra i w := by
  induction w with
  | nil => exact A.identify_top B _
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    rw [bra, bra, A.intertwines, ih]

/-- Matrix elements at the specified grade only. Existence is a separate
question from identification of the product. -/
structure Output (A : Frame H) (T : Tensor H) (e : Bool → ℂ) (x y v : H) : Prop where
  grade : A.Grade e v
  read : ∀ i w, (∀ a ∈ w, 0 ≤ a.2) → reaches e i w →
    A.test i (A.word w v) = parity i * T x y (A.bra i w)

theorem Output.transfer {e : Bool → ℂ} {x y v : H} (h : Output A T e x y v)
    (he : ∀ x y z, T x y z = U (A.identify B x) (A.identify B y) (A.identify B z)) :
    Output B U e (A.identify B x) (A.identify B y) (A.identify B v) where
  grade := (A.grade_iff B e v).mpr h.grade
  read i w hw hm := by
    rw [← (A.matched B v).matrix i w, h.read i w hw hm, he, A.identify_bra]

theorem Output.unique {e : Bool → ℂ} {x y v v' : H}
    (h : Output A T e x y v) (h' : Output A T e x y v') : v = v' := by
  apply A.separate
  intro i w hw
  by_cases hm : reaches e i w
  · rw [h.read i w hw hm, h'.read i w hw hm]
  · rw [h.grade.vanish hm, h'.grade.vanish hm]

theorem output_iff {e : Bool → ℂ} {x y v : H}
    (he : ∀ x y z, T x y z = U (A.identify B x) (A.identify B y) (A.identify B z)) :
    Output A T e x y v ↔ Output B U e (A.identify B x) (A.identify B y) (A.identify B v) := by
  refine ⟨fun h ↦ h.transfer he, fun h ↦ ⟨(A.grade_iff B e v).mp h.grade, ?_⟩⟩
  intro i w hw hm
  rw [(A.matched B v).matrix i w, h.read i w hw hm, he, A.identify_bra]

/-- In these bases a normalized three-leg amplitude reads the value of the
trilinear form on tops. The contour identities specify its other values. -/
structure SphereTensor {P : Probes Label} {F : Correlations} (L : Realization P F)
    (A : Frame H) (c : Fin 3 → Residues) (T : Tensor H) : Prop where
  primary : ∀ i j k, T (A.top i) (A.top j) (A.top k) = L.primary 3 ![i, j, k]
  ward : Ward A c T

open SquareBox

/-- With a unit vacuum coefficient, the two three-point forms and their grade-wise product tests
agree on all finite-energy states. -/
theorem sphere_products_of_vacuum {P : Probes Label} {G : Correlations} {b : Bool → ℂ}
    (S : ArmInput) (hv : ReferenceGauge.UnitVacuum S.F) (h : SphereComparison S.F G S.K b)
    (L : Realization P S.F) (cuts : FourCuts P S.F)
    (R : Realization P (matchedSpins G S.K b)) {c : Fin 3 → Residues}
    (left : SphereTensor L A c T) (right : SphereTensor R B c U) :
    (∀ x y z, T x y z = U (A.identify B x) (A.identify B y) (A.identify B z)) ∧
      ∀ e x y v, Output A T e x y v ↔
        Output B U e (A.identify B x) (A.identify B y) (A.identify B v) := by
  have htop := ((S.sphere_identification_of_vacuum hv h L cuts).2 R).2.1
  have he := left.ward.extend right.ward (fun i j k ↦ by
    rw [left.primary, right.primary, htop])
  exact ⟨he, fun _ _ _ _ ↦ output_iff he⟩

/-- Conditional finite-energy comparison in the conventions of §12. Matching
the two scalar spin theories suffices for the identification on descendants.
The fields and their sphere Ward actions must be supplied on each side. -/
theorem sphere_products {P : Probes Label} {G : Correlations} {b : Bool → ℂ}
    (S : ArmInput) (upper : NeutralPairUpper S.F) (h : SphereComparison S.F G S.K b)
    (L : Realization P S.F) (cuts : FourCuts P S.F)
    (R : Realization P (matchedSpins G S.K b)) {c : Fin 3 → Residues}
    (left : SphereTensor L A c T) (right : SphereTensor R B c U) :
    (∀ x y z, T x y z = U (A.identify B x) (A.identify B y) (A.identify B z)) ∧
      ∀ e x y v, Output A T e x y v ↔
        Output B U e (A.identify B x) (A.identify B y) (A.identify B v) := by
  obtain ⟨_, hs⟩ := S.finite
  exact sphere_products_of_vacuum S (upper.unitVacuum hs (hs.pairScaling S.base)) h L cuts R
    left right

/-- With a unit vacuum coefficient, a reference output in a given grade gives the unique product
of the spin-generated states in that grade. -/
theorem product_of_reference_of_vacuum {P : Probes Label} {G : Correlations} {b : Bool → ℂ}
    (S : ArmInput) (hv : ReferenceGauge.UnitVacuum S.F) (h : SphereComparison S.F G S.K b)
    (L : Realization P S.F) (cuts : FourCuts P S.F)
    (R : Realization P (matchedSpins G S.K b)) {c : Fin 3 → Residues}
    (left : SphereTensor L A c T) (right : SphereTensor R B c U)
    {e : Bool → ℂ} {x y : H} {w : K}
    (hw : Output B U e (A.identify B x) (A.identify B y) w) :
    (∃! v, Output A T e x y v) ∧ ∀ v, Output A T e x y v → A.identify B v = w := by
  have he := (sphere_products_of_vacuum S hv h L cuts R left right).2 e x y
  have ho := (he ((A.identify B).symm w)).mpr (by simpa using hw)
  exact ⟨⟨_, ho, fun _ h' ↦ h'.unique ho⟩, fun v h' ↦ ((he v).mp h').unique hw⟩

/-- A reference output in a given grade constructs the unique product of the
spin-generated states in that grade. Only the reference needs an existence result. -/
theorem product_of_reference {P : Probes Label} {G : Correlations} {b : Bool → ℂ}
    (S : ArmInput) (upper : NeutralPairUpper S.F) (h : SphereComparison S.F G S.K b)
    (L : Realization P S.F) (cuts : FourCuts P S.F)
    (R : Realization P (matchedSpins G S.K b)) {c : Fin 3 → Residues}
    (left : SphereTensor L A c T) (right : SphereTensor R B c U)
    {e : Bool → ℂ} {x y : H} {w : K}
    (hw : Output B U e (A.identify B x) (A.identify B y) w) :
    (∃! v, Output A T e x y v) ∧ ∀ v, Output A T e x y v → A.identify B v = w := by
  obtain ⟨_, hs⟩ := S.finite
  exact product_of_reference_of_vacuum S (upper.unitVacuum hs (hs.pairScaling S.base)) h L cuts
    R left right hw

end StatMech.ThreeState.GradeTransfer
