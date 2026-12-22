module

public import StatMech.CFT.SphereWard
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a product vector in every joint grade

In §12 of the revised three-state comparison (`identification.tex`, lines 110–158),
incoming duals determine product vectors. Here we also prove existence from
the generated, reduced Virasoro frame.
A joint grade is finite dimensional, and reversing the modes constructs its perfect
bilinear pairing. This works on the irreducible quotient, even at a singular level.
The only property of the three-leg tensor needed for existence is linearity on
the third leg. The map comparison uses the four- and six-spin projections.
Constructing the frame and the physical tensor, and convergence of the sum
over grades, are separate questions.
-/
@[expose] public section
noncomputable section
namespace StatMech.ThreeState.GradeTransfer

open ProductSupport

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

private theorem weight_dual (i : Label) (s : Bool) : weight (dual i) s = weight i s := by
  rw [weight, weight, (dual_data i).1, (dual_data i).2.1]

namespace Frame

variable (A : Frame H)

/-- Generate vector-functional pairs before proving that the functional is
independent of the presentation of the vector by descendants. -/
private inductive Paired : H → (H →ₗ[ℂ] ℂ) → Prop
  | zero : Paired 0 0
  | top (i : Label) : Paired (A.top i) (parity i • A.test (ProductSupport.dual i))
  | add {x y f g} : Paired x f → Paired y g → Paired (x + y) (f + g)
  | smul (r : ℂ) {x f} : Paired x f → Paired (r • x) (r • f)
  | lower (s : Bool) (n : ℤ) (hn : n < 0) {x f} : Paired x f →
      Paired ((A.action s).mode n x) (f.comp ((A.action s).mode (-n)))

private theorem paired_total (x : H) : ∃ f, A.Paired x f := by
  let W : Submodule ℂ H :=
    { carrier := {y | ∃ f, A.Paired y f}
      zero_mem' := ⟨0, .zero⟩
      add_mem' := by
        rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩
        exact ⟨_, .add hf hg⟩
      smul_mem' := by
        rintro r _ ⟨_, hf⟩
        exact ⟨_, .smul r hf⟩ }
  have hW : W = ⊤ := by
    refine A.generated W (fun i ↦ ⟨_, .top i⟩) ?_
    rintro s n hn _ ⟨_, hf⟩
    exact ⟨_, .lower s n hn hf⟩
  change x ∈ W
  rw [hW]
  exact Submodule.mem_top

variable {A} {x y : H} {f g : H →ₗ[ℂ] ℂ}

private theorem Paired.eval_top (h : A.Paired x f) (i : Label) :
    f (A.top i) = parity i * A.test (ProductSupport.dual i) x := by
  induction h with
  | zero => simp
  | top j =>
    rw [LinearMap.smul_apply, smul_eq_mul, A.dual, A.dual]
    by_cases he : ProductSupport.dual j = i
    · subst i
      simp
    have hn : ProductSupport.dual i ≠ j := fun e ↦ he (by rw [← e, dual_dual])
    simp [he, hn]
  | add _ _ hf hg => rw [LinearMap.add_apply, hf, hg, map_add, mul_add]
  | smul r _ hf =>
    rw [LinearMap.smul_apply, hf, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | lower s n hn =>
    rw [LinearMap.comp_apply, (A.highest i s).positive _ (by omega), map_zero,
      A.lower _ s n hn, mul_zero]

/-- The transpose reverses the commutator, and the sign reversal on mode
indices restores the original central charge. -/
private theorem transpose_comm (R : Virasoro H (4 / 5)) (f : H →ₗ[ℂ] ℂ) (m n : ℤ) :
    (f.comp (R.mode (-n))).comp (R.mode (-m)) =
      (f.comp (R.mode (-m))).comp (R.mode (-n)) +
      ((m : ℂ) - n) • f.comp (R.mode (-(m + n))) +
      if m + n = 0 then (((m : ℂ) ^ 3 - m) * (4 / 5) / 12) • f else 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [R.comm, show -n + -m = -(m + n) by omega, Int.cast_neg, Int.cast_neg,
    show -(n : ℂ) - -m = (m : ℂ) - n by ring, map_add, map_add, map_smul]
  by_cases he : m + n = 0
  · rw [ite_eq_left (by omega : -(m + n) = 0), ite_eq_left he, map_smul, LinearMap.smul_apply,
      show -(n : ℂ) = m by exact_mod_cast (show -n = m by omega)]
  rw [ite_eq_right (by omega : -(m + n) ≠ 0), ite_eq_right he, map_zero, LinearMap.zero_apply]

private theorem Paired.mode (h : A.Paired x f) (s : Bool) (m : ℤ) :
    A.Paired ((A.action s).mode m x) (f.comp ((A.action s).mode (-m))) := by
  induction h generalizing s m with
  | zero =>
    rw [map_zero, LinearMap.zero_comp]
    exact .zero
  | top i =>
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · exact .lower s m hm (.top i)
    · rw [(A.highest i s).energy, neg_zero]
      convert Paired.smul (weight i s) (Paired.top (A := A) i) using 1
      ext y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, A.test_energy,
        weight_dual, mul_left_comm (parity i)]
    have hz : (parity i • A.test (ProductSupport.dual i)).comp ((A.action s).mode (-m)) = 0 := by
      ext y
      rw [LinearMap.comp_apply, LinearMap.smul_apply, A.lower _ _ _ (by omega), smul_zero]
      rfl
    rw [hz, (A.highest i s).positive m hm]
    exact .zero
  | add _ _ hf hg =>
    rw [map_add, LinearMap.add_comp]
    exact .add (hf s m) (hg s m)
  | smul r _ hf =>
    rw [map_smul, LinearMap.smul_comp]
    exact .smul r (hf s m)
  | lower t n hn h ih =>
    by_cases he : s = t
    · subst t
      rw [(A.action s).comm, transpose_comm]
      refine .add (.add (.lower s n hn (ih s m)) (.smul _ (ih s (m + n)))) ?_
      split
      · exact .smul _ h
      · exact .zero
    rw [A.commute s t he]
    convert Paired.lower t n hn (ih s m) using 1
    ext y
    simp only [LinearMap.comp_apply, A.commute s t he]

private theorem Paired.symmetry (h : A.Paired x f) (k : A.Paired y g) : f y = g x := by
  induction h generalizing y g with
  | zero => simp
  | top i => exact (k.eval_top i).symm
  | add _ _ hf hg => rw [LinearMap.add_apply, hf k, hg k, map_add]
  | smul r _ hf => rw [LinearMap.smul_apply, hf k, map_smul]
  | lower s n hn h ih =>
    simpa only [LinearMap.comp_apply, neg_neg] using ih (k.mode s (-n))

private theorem Paired.unique (h : A.Paired x f) (k : A.Paired x g) : f = g := by
  ext y
  obtain ⟨_, hy⟩ := A.paired_total y
  exact (h.symmetry hy).trans (k.symmetry hy).symm

private theorem Paired.bra_eval (h : A.Paired x f) (i : Label) (w : Modes) :
    f (A.bra i w) = parity i * A.test i (A.word w x) := by
  induction w generalizing x f with
  | nil =>
    simpa only [bra, word, LinearMap.id_apply, parity_dual, dual_dual] using
      h.eval_top (ProductSupport.dual i)
  | cons a w ih => exact ih (h.mode a.1 a.2)

variable (A)

/-- A symmetric contragredient pairing in the signed incoming convention.
The formula includes arbitrary words, with no independence assumption on them. -/
theorem exists_pairing :
    ∃ p : H →ₗ[ℂ] H →ₗ[ℂ] ℂ, (∀ x y, p x y = p y x) ∧
      ∀ x i w, p x (A.bra i w) = parity i * A.test i (A.word w x) := by
  choose f hf using A.paired_total
  let p : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y ↦ (hf _).unique (.add (hf x) (hf y))
      map_smul' := fun r x ↦ (hf _).unique (.smul r (hf x)) }
  exact ⟨p, fun x y ↦ (hf x).symmetry (hf y), fun x i w ↦ (hf x).bra_eval i w⟩

/-- Joint eigenspace for the two commuting zero modes. -/
def jointGrade (e : Bool → ℂ) : Submodule ℂ H where
  carrier := {x | A.Grade e x}
  zero_mem' := by intro t; rw [map_zero, smul_zero]
  add_mem' := by
    intro x y hx hy t
    rw [map_add, hx t, hy t, smul_add]
  smul_mem' := by
    intro r x hx t
    rw [map_smul, hx t, smul_comm]

private theorem shift_nonneg (t : Bool) (w : Modes) (hw : ∀ a ∈ w, 0 ≤ a.2) :
    0 ≤ (shift t w).re := by
  induction w with
  | nil => simp [shift]
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    have hm : 0 ≤ m := hw _ List.mem_cons_self
    rw [shift, Complex.add_re]
    refine add_nonneg ?_ (ih (fun b hb ↦ hw b (List.mem_cons_of_mem _ hb)))
    split <;> simp [hm]

private theorem weight_nonneg (i : Label) (t : Bool) : 0 ≤ (weight i t).re := by
  have ht : ∀ j, 0 ≤ scaledWeight j := by decide
  simp only [weight, Complex.div_ofNat_re, Complex.intCast_re]
  exact div_nonneg (by exact_mod_cast ht _) (by norm_num)

private def energy (e : Bool → ℂ) : ℝ := (e true).re + (e false).re

private theorem Grade.zero_of_negative {A : Frame H} {e : Bool → ℂ} {x : H}
    (hx : A.Grade e x) (he : energy e < 0) : x = 0 := by
  apply A.separate
  intro i w hw
  rw [map_zero, map_zero]
  apply hx.vanish
  intro hr
  have hn (t : Bool) : 0 ≤ (e t).re := by
    rw [sub_eq_iff_eq_add.mp (hr t), Complex.add_re]
    exact add_nonneg (weight_nonneg i t) (shift_nonneg t w hw)
  exact he.not_ge (add_nonneg (hn true) (hn false))

private def lowered (e : Bool → ℂ) (s : Bool) (m : ℤ) : Bool → ℂ :=
  fun t ↦ e t - if t = s then (m : ℂ) else 0

private theorem energy_lowered (e : Bool → ℂ) (s : Bool) (m : ℤ) :
    energy (lowered e s m) = energy e - m := by
  cases s <;> simp [energy, lowered] <;> ring

private def lowerMap (e : Bool → ℂ) (s : Bool) (m : ℤ) :
    A.jointGrade e →ₗ[ℂ] A.jointGrade (lowered e s m) :=
  (((A.action s).mode m).comp (A.jointGrade e).subtype).codRestrict _
    (fun x ↦ Grade.mode (A := A) (e := e) (x := x.val) x.property s m)

private theorem grade_ext {e : Bool → ℂ} {x y : A.jointGrade e}
    (ht : ∀ i, A.test i x = A.test i y)
    (hp : ∀ s m, 0 < m → (A.action s).mode m x = (A.action s).mode m y) : x = y := by
  apply Subtype.ext
  apply A.separate
  intro i w hw
  induction w with
  | nil => exact ht i
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    have hm : 0 ≤ m := hw _ List.mem_cons_self
    simp only [word, LinearMap.comp_apply]
    rcases hm.eq_or_lt with he | he
    · subst m
      rw [x.property s, y.property s, map_smul, map_smul, map_smul, map_smul,
        ih (fun b hb ↦ hw b (List.mem_cons_of_mem _ hb))]
    rw [hp s m he]

private theorem finite_below (n : ℕ) (e : Bool → ℂ) (he : energy e < n) :
    FiniteDimensional ℂ (A.jointGrade e) := by
  induction n generalizing e with
  | zero =>
    rw [Nat.cast_zero] at he
    refine FiniteDimensional.of_injective (0 : A.jointGrade e →ₗ[ℂ] ℂ) ?_
    intro x y _
    have hz (z : A.jointGrade e) : z.val = 0 :=
      Grade.zero_of_negative (A := A) z.property he
    exact Subtype.ext ((hz x).trans (hz y).symm)
  | succ n ih =>
    rw [Nat.cast_succ] at he
    have hfd (s : Bool) (k : Fin n) :
        FiniteDimensional ℂ (A.jointGrade (lowered e s (k.val + 1))) := by
      apply ih
      rw [energy_lowered, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k.val]
    let tests : A.jointGrade e →ₗ[ℂ] (Label → ℂ) :=
      LinearMap.pi fun i ↦ (A.test i).comp (A.jointGrade e).subtype
    let modes : A.jointGrade e →ₗ[ℂ]
        ∀ s, ∀ k : Fin n, A.jointGrade (lowered e s (k.val + 1)) :=
      LinearMap.pi fun s ↦ LinearMap.pi fun k ↦ A.lowerMap e s (k.val + 1)
    refine FiniteDimensional.of_injective (tests.prod modes) ?_
    intro x y h
    refine A.grade_ext (fun i ↦ congrFun (congrArg Prod.fst h) i) ?_
    intro s m hm
    by_cases hmn : m ≤ n
    · let k : Fin n := ⟨(m - 1).toNat, by omega⟩
      have hk : m = (k.val : ℤ) + 1 := by dsimp [k]; omega
      rw [hk]
      exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.snd h) s) k)
    have hneg : energy (lowered e s m) < 0 := by
      rw [energy_lowered]
      have hlt : (n : ℝ) + 1 ≤ m := by
        exact_mod_cast (show (n : ℤ) + 1 ≤ m by omega)
      linarith
    have hz (z : A.jointGrade e) : (A.action s).mode m z.val = 0 :=
      Grade.zero_of_negative (A := A) (A.lowerMap e s m z).property hneg
    exact (hz x).trans (hz y).symm

/-- Finitely many positive modes and the top coordinates separate the grade.
Each positive mode takes values in a strictly lower grade. -/
theorem finite_jointGrade (e : Bool → ℂ) : FiniteDimensional ℂ (A.jointGrade e) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (energy e)
  exact A.finite_below n e hn

/-- A reversed word on the incoming top has the grade it tests. -/
theorem bra_grade {e : Bool → ℂ} {i : Label} {w : Modes} (hr : reaches e i w) :
    A.Grade e (A.bra i w) := by
  induction w generalizing e with
  | nil =>
    intro t
    have ht : e t = weight i t := by simpa [shift] using hr t
    rw [bra, (A.highest _ t).energy, weight_dual, ht]
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    have hd : reaches (lowered e s m) i w := by
      intro t
      simpa only [shift, sub_add_eq_sub_sub, lowered] using hr t
    intro t
    have he : lowered e s m t - (if t = s then ((-m : ℤ) : ℂ) else 0) = e t := by
      unfold lowered
      split <;> simp
    rw [bra, (ih hd).mode s (-m) t]
    simp only [he]

/-- On each grade, every linear functional on incoming states is represented
by a ket. The signed dual applies also to the currents of odd spin. -/
theorem represent (e : Bool → ℂ) (f : H →ₗ[ℂ] ℂ) :
    ∃ v : A.jointGrade e, ∀ i w, reaches e i w →
      A.test i (A.word w v) = parity i * f (A.bra i w) := by
  obtain ⟨p, _, hp⟩ := A.exists_pairing
  let V := A.jointGrade e
  let q : V →ₗ[ℂ] Module.Dual ℂ V := V.subtype.dualMap.comp (p.comp V.subtype)
  have hinj : Function.Injective q := by
    intro x y hxy
    apply Subtype.ext
    apply A.separate
    intro i w _
    by_cases hr : reaches e i w
    · have hb : p x (A.bra i w) = p y (A.bra i w) :=
        DFunLike.congr_fun hxy (⟨_, A.bra_grade hr⟩ : V)
      rw [hp, hp] at hb
      exact mul_left_cancel₀ (parity_ne i) hb
    rw [Grade.vanish (A := A) (e := e) x.property hr, Grade.vanish (A := A) (e := e) y.property hr]
  have hfd : FiniteDimensional ℂ V := A.finite_jointGrade e
  have he : Module.finrank ℂ V = Module.finrank ℂ (Module.Dual ℂ V) :=
    Subspace.dual_finrank_eq.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  obtain ⟨v, hv⟩ := hs (f.comp V.subtype)
  refine ⟨v, ?_⟩
  intro i w hr
  have hb : p v (A.bra i w) = f (A.bra i w) :=
    DFunLike.congr_fun hv (⟨_, A.bra_grade hr⟩ : V)
  rw [← hb, hp, ← mul_assoc, parity_sq, one_mul]

end Frame

variable {A : Frame H} {B : Frame K} {T : Tensor H} {U : Tensor K} {c : Fin 3 → Residues}

/-- The third-leg linearity of a Ward tensor suffices to construct the unique
output vector in each joint grade, including grades outside the spectrum. -/
theorem Ward.existsUnique_output (ht : Ward A c T) (e : Bool → ℂ) (x y : H) :
    ∃! v, Output A T e x y v := by
  let f : H →ₗ[ℂ] ℂ :=
    { toFun := T x y
      map_add' := fun z z' ↦ ht.third.add z z' x y
      map_smul' := fun r z ↦ ht.third.smul r z x y }
  obtain ⟨v, hv⟩ := A.represent e f
  have ho : Output A T e x y v := ⟨v.property, fun i w _ ↦ hv i w⟩
  exact ⟨v, ho, fun _ h ↦ h.unique ho⟩

private theorem Output.add {e : Bool → ℂ} {x y v x' y' v' a b : H}
    (h : Output A T e x y v) (h' : Output A T e x' y' v')
    (ht : ∀ z, T a b z = T x y z + T x' y' z) : Output A T e a b (v + v') := by
  refine ⟨(A.jointGrade e).add_mem h.grade h'.grade, ?_⟩
  intro i w hw hr
  rw [map_add, map_add, h.read i w hw hr, h'.read i w hw hr, ht, mul_add]

private theorem Output.smul {e : Bool → ℂ} {x y v a b : H} (h : Output A T e x y v)
    (r : ℂ) (ht : ∀ z, T a b z = r * T x y z) : Output A T e a b (r • v) := by
  refine ⟨(A.jointGrade e).smul_mem r h.grade, ?_⟩
  intro i w hw hr
  rw [map_smul, map_smul, smul_eq_mul, h.read i w hw hr, ht, mul_left_comm]

/-- The representatives assemble into one bilinear map on all finite-energy
inputs. Each grade has its own map, without any summation over the grades. -/
theorem Ward.existsUnique_product (ht : Ward A c T) (e : Bool → ℂ) :
    ∃! p : H →ₗ[ℂ] H →ₗ[ℂ] A.jointGrade e, ∀ x y, Output A T e x y (p x y) := by
  choose v hv using (fun x y ↦ (ht.existsUnique_output e x y).exists)
  let p : H →ₗ[ℂ] H →ₗ[ℂ] A.jointGrade e :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨v x y, (hv x y).grade⟩
          map_add' := fun y y' ↦ Subtype.ext ((hv x (y + y')).unique
            ((hv x y).add (hv x y') (fun z ↦ ht.second.add y y' z x)))
          map_smul' := fun r y ↦ Subtype.ext ((hv x (r • y)).unique
            ((hv x y).smul r (fun z ↦ ht.second.smul r y z x))) }
      map_add' := fun x x' ↦ LinearMap.ext fun y ↦ Subtype.ext ((hv (x + x') y).unique
        ((hv x y).add (hv x' y) (ht.first.add x x' y)))
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext ((hv (r • x) y).unique
        ((hv x y).smul r (ht.first.smul r x y))) }
  refine ⟨p, hv, ?_⟩
  intro q hq
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ Subtype.ext ((hq x y).unique (hv x y))

open ProbeSewing

/-- Four- and six-spin agreement alone suffice for the finite-grade products,
given both Ward realizations in common probe charts and nonzero reflected norms.
Neither side needs a pre-existing output vector. -/
theorem products_of_four_six {P : Probes Label} {F G : Correlations}
    {L : Realization P F} {R : Realization P G}
    (left : SphereTensor L A c T) (right : SphereTensor R B c U)
    (hn : ∀ i, L.norm i ≠ 0) (h₄ : Agree F G 4) (h₆ : Agree F G 6)
    (e : Bool → ℂ) (x y : H) :
    ∃! v, Output A T e x y v ∧
      Output B U e (A.identify B x) (A.identify B y) (A.identify B v) := by
  have he := left.ward.extend right.ward (fun i j k ↦ by
    rw [left.primary, right.primary, L.primary_eq_at R h₄ h₆ hn])
  obtain ⟨v, hv, hu⟩ := left.ward.existsUnique_output e x y
  exact ⟨v, ⟨hv, hv.transfer he⟩, fun w hw ↦ hu w hw.1⟩

open SquareBox

/-- With a unit vacuum coefficient and a nonzero reflected entry per label, the grade-wise
product maps of the two sides exist and are intertwined. -/
theorem square_products_of_vacuum {P : Probes Label} {G : Correlations} {b : Bool → ℂ}
    (S : ArmInput) (hv : ReferenceGauge.UnitVacuum S.F) (h : SphereComparison S.F G S.K b)
    {L : Realization P S.F} {R : Realization P (matchedSpins G S.K b)}
    (metric : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ (P.metric i).Reads S.F a)
    (left : SphereTensor L A c T) (right : SphereTensor R B c U) (e : Bool → ℂ) :
    ∃ p : H →ₗ[ℂ] H →ₗ[ℂ] A.jointGrade e, ∃ q : K →ₗ[ℂ] K →ₗ[ℂ] B.jointGrade e,
      (∀ x y, Output A T e x y (p x y)) ∧ (∀ x y, Output B U e x y (q x y)) ∧
      ∀ x y, A.identify B (p x y) = q (A.identify B x) (A.identify B y) := by
  have hn (i : Label) : L.norm i ≠ 0 := by
    obtain ⟨a, ha, hm⟩ := metric i
    have he := hm.eq (L.reflected i) (fun _ _ _ ↦ rfl)
    intro hz
    exact ha (by simpa [hz] using he)
  have hag := (S.spin_identification_of_vacuum hv h).2
  obtain ⟨p, hp, _⟩ := left.ward.existsUnique_product e
  obtain ⟨q, hq, _⟩ := right.ward.existsUnique_product e
  refine ⟨p, q, hp, hq, ?_⟩
  intro x y
  obtain ⟨v, ⟨ho, hw⟩, _⟩ := products_of_four_six left right hn (hag 4) (hag 6) e x y
  rw [(hp x y).unique ho]
  exact hw.unique (hq _ _)

/-- Conditional comparison of actual grade maps, with the point-spin, frame
and Ward inputs of §12. A nonzero reflected entry per label suffices here.
The eight-spin crossing condition on cuts is unnecessary for identification. -/
theorem square_products {P : Probes Label} {G : Correlations} {b : Bool → ℂ}
    (S : ArmInput) (upper : NeutralPairUpper S.F) (h : SphereComparison S.F G S.K b)
    {L : Realization P S.F} {R : Realization P (matchedSpins G S.K b)}
    (metric : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ (P.metric i).Reads S.F a)
    (left : SphereTensor L A c T) (right : SphereTensor R B c U) (e : Bool → ℂ) :
    ∃ p : H →ₗ[ℂ] H →ₗ[ℂ] A.jointGrade e, ∃ q : K →ₗ[ℂ] K →ₗ[ℂ] B.jointGrade e,
      (∀ x y, Output A T e x y (p x y)) ∧ (∀ x y, Output B U e x y (q x y)) ∧
      ∀ x y, A.identify B (p x y) = q (A.identify B x) (A.identify B y) := by
  obtain ⟨_, hs⟩ := S.finite
  exact square_products_of_vacuum S (upper.unitVacuum hs (hs.pairScaling S.base)) h metric
    left right e

end StatMech.ThreeState.GradeTransfer
