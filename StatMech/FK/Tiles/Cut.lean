module

public import StatMech.FK.Tiles.Mirror
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Cauchy-Schwarz inequality at an axis cut

A cut of the torus along an axis gives two halves. The arrows which cross it are the only common
data of the two sides. So the value of a glued diagram is an inner product of two vectors, and
the vector of a mirror image is the conjugated one.

* `norm_value_join_sq_le`: Step 2 of
  [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534) for one cut.
* `le_value_join_reflect`: Proposition 3 there. A lower bound for a function gives the same lower
  bound, squared, for the leaf made of its half and the mirror image.

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
open scoped ComplexOrder ComplexConjugate
namespace StatMech.Tiles

variable {M : ℕ}

namespace Diagram

variable [NeZero M] (lam : ℝ) (r : ℕ) (D : Diagram M)

/-! ### The vector of a half -/

variable (axis : Bool) (k : ZMod M)

/-- Neither walls nor marked steps are on the cut. -/
def Bare : Prop := ∀ f, OnCut axis k f → D.wall f = false ∧ D.source f = none

abbrev HalfFlag := {f : Flag M // Half axis k f.1}

/-- The weight of the arrows `u` in one half. -/
def halfWeight (u : HalfFlag axis k → Bool) : ℂ :=
  if ∀ (f : HalfFlag axis k) (h : Half axis k (opp f.1).1), D.FitsAt f.1 (u f) (u ⟨opp f.1, h⟩) then
    (∏ t : {t : Tile M // Half axis k t}, tileWeight 1 lam fun d ↦ u ⟨(t.1, d), t.2⟩) *
      ∏ f : HalfFlag axis k, D.sideWeight lam f.1 (u f) else 0

/-- The arrows on the cut. -/
def cutArrows (u : HalfFlag axis k → Bool) (f : {f : HalfFlag axis k // ¬Half axis k (opp f.1).1}) :
    Bool := u f.1

/-- The sum over the arrows in one half, for given arrows `g` on the cut. -/
def halfValue (g : {f : HalfFlag axis k // ¬Half axis k (opp f.1).1} → Bool) : ℂ :=
  ∑ u, if cutArrows axis k u = g then D.halfWeight lam axis k u else 0

/-- The arrows on both halves. Those of the second one are read in the mirror, and reversed. -/
def splitArrows (heven : Even M) :
    (Flag M → Bool) ≃ (HalfFlag axis k → Bool) × (HalfFlag axis k → Bool) where
  toFun c := (fun f ↦ c f.1, fun f ↦ !c (mirror axis k f.1))
  invFun u f := if h : Half axis k f.1 then u.1 ⟨f, h⟩ else !u.2 ⟨mirror axis k f, by
    rw [mirror_eq]
    exact (half_mirrorTile heven ..).2 h⟩
  left_inv c := by
    funext f
    by_cases h : Half axis k f.1
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, mirror_mirror, Bool.not_not]
  right_inv u := by
    have h (f : HalfFlag axis k) : ¬Half axis k (mirror axis k f.1).1 := by
      rw [mirror_eq, half_mirrorTile heven, not_not]
      exact f.2
    refine Prod.ext (funext fun f ↦ ?_) (funext fun f ↦ ?_)
    · simp only [dite_eq_left f.2]
    · simp only [dite_eq_right (h f), mirror_mirror, Bool.not_not]

variable {axis k}

omit [NeZero M] in
private theorem join_of_half {A B : Diagram M} {f : Flag M} (h : Half axis k f.1) :
    (join axis k A B).wall f = A.wall f ∧ (join axis k A B).base f = A.base f ∧
      (join axis k A B).high f = A.high f ∧ (join axis k A B).string f = A.string f ∧
      (join axis k A B).source f = A.source f :=
  ⟨ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h⟩

omit [NeZero M] in
private theorem join_of_not_half {A B : Diagram M} {f : Flag M} (h : ¬Half axis k f.1) :
    (join axis k A B).wall f = B.wall f ∧ (join axis k A B).base f = B.base f ∧
      (join axis k A B).high f = B.high f ∧ (join axis k A B).string f = B.string f ∧
      (join axis k A B).source f = B.source f :=
  ⟨ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h⟩

omit [NeZero M] in
/-- The factor of a side in the mirror image, with all arrows reversed. -/
theorem sideWeight_reflect (f : Flag M) (b : Bool) :
    (D.reflect axis k).sideWeight lam (mirror axis k f) (!b) = conj (D.sideWeight lam f b) := by
  have hs : sign (!b) = -sign b := by cases b <;> simp [sign]
  simp only [sideWeight, phase, reflect, mirror_mirror, hs]
  cases D.wall f
  · cases D.source f <;>
      simp only [Bool.false_eq_true, ite_false, Option.map_none, Option.map_some,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal] <;>
      congr 1 <;> push_cast <;> ring
  · simp only [ite_true, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    push_cast
    ring

omit [NeZero M] in
theorem fitsAt_reflect (f : Flag M) (b b' : Bool) :
    (D.reflect axis k).FitsAt (mirror axis k f) (!b) (!b') ↔ D.FitsAt f b b' := by
  simp only [FitsAt, reflect, mirror_mirror]
  cases D.source f <;> cases b <;> cases b' <;> simp

private theorem sum_match {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (e : α → γ) (a b : α → ℂ) :
    ∑ u, ∑ v, (if e u = e v then a u * conj (b v) else 0) =
      ∑ g, (∑ u, if e u = g then a u else 0) * conj (∑ u, if e u = g then b u else 0) := by
  simp only [map_sum, sum_mul_sum]
  symm
  refine sum_comm.trans (sum_congr rfl fun u _ ↦ sum_comm.trans (sum_congr rfl fun v _ ↦ ?_))
  rw [Fintype.sum_eq_single (e u) fun g hg ↦ by rw [ite_eq_right (Ne.symm hg), zero_mul],
    ite_eq_left rfl]
  by_cases h : e u = e v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero, mul_zero]

/-- **A cut gives an inner product.** -/
theorem value_join_reflect (heven : Even M) {A C : Diagram M} (hA : A.Bare axis k)
    (hC : C.Bare axis k) : (join axis k A (C.reflect axis k)).value lam =
      ∑ g, A.halfValue lam axis k g * conj (C.halfValue lam axis k g) := by
  simp only [halfValue]
  rw [← sum_match (cutArrows axis k) (A.halfWeight lam axis k) (C.halfWeight lam axis k),
    ← Fintype.sum_prod_type', value,
    ← (splitArrows axis k heven).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun ⟨u, v⟩ ↦ ?_
  set c := (splitArrows axis k heven).symm (u, v) with hc
  have hm (f : HalfFlag axis k) : ¬Half axis k (mirror axis k f.1).1 := by
    rw [mirror_eq, half_mirrorTile heven, not_not]
    exact f.2
  have hu (f : HalfFlag axis k) : c f.1 = u f :=
    congrFun (congrArg Prod.fst ((splitArrows axis k heven).apply_symm_apply (u, v))) f
  have hv (f : HalfFlag axis k) : c (mirror axis k f.1) = !v f := by
    have := congrFun (congrArg Prod.snd ((splitArrows axis k heven).apply_symm_apply (u, v))) f
    rw [← show (!c (mirror axis k f.1)) = v f from this, Bool.not_not]
  have hside (b : Bool) (f : HalfFlag axis k) :
      (join axis k A (C.reflect axis k)).sideWeight lam f.1 b = A.sideWeight lam f.1 b := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := join_of_half (A := A) (B := C.reflect axis k) f.2
    exact sideWeight_congr h1 h2 h3 h4 h5 b
  have hside' (b : Bool) (f : HalfFlag axis k) :
      (join axis k A (C.reflect axis k)).sideWeight lam (mirror axis k f.1) (!b) =
        conj (C.sideWeight lam f.1 b) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := join_of_not_half (A := A) (B := C.reflect axis k) (hm f)
    rw [sideWeight_congr h1 h2 h3 h4 h5, sideWeight_reflect]
  let eT : {t : Tile M // Half axis k t} ≃ {t : Tile M // ¬Half axis k t} :=
    { toFun := fun t ↦ ⟨mirrorTile axis k t.1, by rw [half_mirrorTile heven, not_not]; exact t.2⟩
      invFun := fun t ↦ ⟨mirrorTile axis k t.1, (half_mirrorTile heven ..).2 t.2⟩
      left_inv := fun t ↦ Subtype.ext (mirrorTile_mirrorTile ..)
      right_inv := fun t ↦ Subtype.ext (mirrorTile_mirrorTile ..) }
  let eF : HalfFlag axis k ≃ {f : Flag M // ¬Half axis k f.1} :=
    { toFun := fun f ↦ ⟨mirror axis k f.1, hm f⟩
      invFun := fun f ↦ ⟨mirror axis k f.1, by
        rw [mirror_eq]
        exact (half_mirrorTile heven ..).2 f.2⟩
      left_inv := fun f ↦ Subtype.ext (mirror_mirror ..)
      right_inv := fun f ↦ Subtype.ext (mirror_mirror ..) }
  have hT : (∏ t : Tile M, tileWeight 1 lam fun d ↦ c (t, d)) =
      (∏ t : {t : Tile M // Half axis k t}, tileWeight 1 lam fun d ↦ u ⟨(t.1, d), t.2⟩) *
        conj (∏ t : {t : Tile M // Half axis k t}, tileWeight 1 lam fun d ↦ v ⟨(t.1, d), t.2⟩) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (Half axis k), map_prod]
    congr 1
    · refine Fintype.prod_congr _ _ fun t ↦ congrArg _ (funext fun d ↦ hu ⟨(t.1, d), t.2⟩)
    · refine (Fintype.prod_equiv eT _ _ fun t ↦ ?_).symm
      rw [← tileWeight_flip lam axis]
      refine congrArg _ (funext fun d ↦ ?_)
      rw [← hv ⟨(t.1, flipDir axis d), t.2⟩, mirror_eq, flipDir_flipDir]
      rfl
  have hF : (∏ f, (join axis k A (C.reflect axis k)).sideWeight lam f (c f)) =
      (∏ f : HalfFlag axis k, A.sideWeight lam f.1 (u f)) *
        conj (∏ f : HalfFlag axis k, C.sideWeight lam f.1 (v f)) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype fun f : Flag M ↦ Half axis k f.1, map_prod]
    congr 1
    · refine Fintype.prod_congr _ _ fun f ↦ ?_
      rw [hu, hside]
    · refine (Fintype.prod_equiv eF _ _ fun f ↦ ?_).symm
      rw [← hside', ← hv]
      rfl
  have hfit : (join axis k A (C.reflect axis k)).Fits c ↔
      cutArrows axis k u = cutArrows axis k v ∧
      (∀ (f : HalfFlag axis k) (h : Half axis k (opp f.1).1),
        A.FitsAt f.1 (u f) (u ⟨opp f.1, h⟩)) ∧
      ∀ (f : HalfFlag axis k) (h : Half axis k (opp f.1).1),
        C.FitsAt f.1 (v f) (v ⟨opp f.1, h⟩) := by
    have key1 (f : HalfFlag axis k) (h : Half axis k (opp f.1).1) :
        (join axis k A (C.reflect axis k)).FitsAt f.1 (c f.1) (c (opp f.1)) ↔
          A.FitsAt f.1 (u f) (u ⟨opp f.1, h⟩) := by
      obtain ⟨h1, -, -, -, h5⟩ := join_of_half (A := A) (B := C.reflect axis k) f.2
      rw [fitsAt_congr h1 h5, hu, ← hu ⟨opp f.1, h⟩]
    have key2 (f : HalfFlag axis k) (h : Half axis k (opp f.1).1) :
        (join axis k A (C.reflect axis k)).FitsAt (mirror axis k f.1) (c (mirror axis k f.1))
          (c (opp (mirror axis k f.1))) ↔ C.FitsAt f.1 (v f) (v ⟨opp f.1, h⟩) := by
      obtain ⟨h1, -, -, -, h5⟩ := join_of_not_half (A := A) (B := C.reflect axis k) (hm f)
      rw [fitsAt_congr h1 h5, ← mirror_opp, hv, hv ⟨opp f.1, h⟩, fitsAt_reflect]
    have key3 (f : HalfFlag axis k) (h : ¬Half axis k (opp f.1).1) :
        (u f = v f ↔ c (opp f.1) = !c f.1) := by
      rw [← mirror_eq_opp heven f.2 h, hv, hu]
      cases u f <;> cases v f <;> simp
    have bare (f : Flag M) (h : OnCut axis k f) :
        (join axis k A (C.reflect axis k)).wall f = false ∧
          (join axis k A (C.reflect axis k)).source f = none := by
      by_cases hf : Half axis k f.1
      · obtain ⟨h1, -, -, -, h5⟩ := join_of_half (A := A) (B := C.reflect axis k) hf
        rw [h1, h5]
        exact hA f h
      · obtain ⟨h1, -, -, -, h5⟩ := join_of_not_half (A := A) (B := C.reflect axis k) hf
        obtain ⟨h6, h7⟩ := hC _ ((onCut_mirror heven).2 h)
        rw [h1, h5]
        exact ⟨h6, by simp only [reflect, h7, Option.map_none]⟩
    have fits_cut (f : Flag M) (h : OnCut axis k f) :
        (join axis k A (C.reflect axis k)).FitsAt f (c f) (c (opp f)) ↔ c (opp f) = !c f := by
      obtain ⟨h1, h2⟩ := bare f h
      simp only [FitsAt, h1, h2, true_imp_iff]
    rw [fits_iff]
    constructor
    · intro H
      refine ⟨funext fun f ↦ ?_, fun f h ↦ (key1 f h).1 (H _), fun f h ↦ (key2 f h).1 (H _)⟩
      exact (key3 f.1 f.2).2 ((fits_cut _ fun h ↦ f.2 (h.1 f.1.2)).1 (H _))
    · rintro ⟨H0, H1, H2⟩ f
      by_cases hf : Half axis k f.1 <;> by_cases hf' : Half axis k (opp f).1
      · exact (key1 ⟨f, hf⟩ hf').2 (H1 _ _)
      · exact (fits_cut _ fun h ↦ hf' (h.1 hf)).2
          ((key3 ⟨f, hf⟩ hf').1 (congrFun H0 ⟨⟨f, hf⟩, hf'⟩))
      · have hf2 : ¬Half axis k (opp (opp f)).1 := by rwa [opp_opp]
        have := (key3 ⟨opp f, hf'⟩ hf2).1 (congrFun H0 ⟨⟨opp f, hf'⟩, hf2⟩)
        refine (fits_cut _ fun h ↦ hf (h.2 hf')).2 ?_
        rw [opp_opp] at this
        rw [this, Bool.not_not]
      · have h1 : Half axis k (mirror axis k f).1 := by
          rw [mirror_eq]
          exact (half_mirrorTile heven ..).2 hf
        have h2 : Half axis k (opp (mirror axis k f)).1 := by
          rw [← mirror_opp, mirror_eq]
          exact (half_mirrorTile heven ..).2 hf'
        have := (key2 ⟨mirror axis k f, h1⟩ h2).2 (H2 _ _)
        rwa [mirror_mirror] at this
  rw [hT, hF]
  simp only [hfit, halfWeight]
  by_cases h0 : cutArrows axis k u = cutArrows axis k v
  · by_cases h1 : ∀ (f : HalfFlag axis k) (h : Half axis k (opp f.1).1),
        A.FitsAt f.1 (u f) (u ⟨opp f.1, h⟩)
    · by_cases h2 : ∀ (f : HalfFlag axis k) (h : Half axis k (opp f.1).1),
          C.FitsAt f.1 (v f) (v ⟨opp f.1, h⟩)
      · rw [ite_eq_left ⟨h0, h1, h2⟩, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, map_mul]
        ring
      · rw [ite_eq_right fun h ↦ h2 h.2.2, ite_eq_left h0, ite_eq_right h2, map_zero, mul_zero]
    · rw [ite_eq_right fun h ↦ h1 h.2.1, ite_eq_left h0, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right fun h ↦ h0 h.1, ite_eq_right h0]

/-! ### Linear combinations -/

/-- The vector of a half, for a linear combination. -/
def Comb.halfValue (axis : Bool) (k : ZMod M) (A : Comb M)
    (g : {f : HalfFlag axis k // ¬Half axis k (opp f.1).1} → Bool) : ℂ :=
  (A.map fun p ↦ p.1 * p.2.halfValue lam axis k g).sum

theorem Comb.value_join_reflect (heven : Even M) {A C : Comb M} (hA : ∀ p ∈ A, p.2.Bare axis k)
    (hC : ∀ p ∈ C, p.2.Bare axis k) : (A.join axis k (C.reflect axis k)).value lam =
      ∑ g, A.halfValue lam axis k g * conj (C.halfValue lam axis k g) := by
  induction A with
  | nil => simp [Comb.value, Comb.join, Comb.halfValue]
  | cons p A ih =>
    have h1 (C : Comb M) (hC : ∀ p ∈ C, p.2.Bare axis k) :
        (((C.reflect axis k).map fun q ↦ (p.1 * q.1, Diagram.join axis k p.2 q.2)).map
          fun q ↦ q.1 * q.2.value lam).sum =
          ∑ g, p.1 * p.2.halfValue lam axis k g * conj (Comb.halfValue lam axis k C g) := by
      induction C with
      | nil => simp [Comb.reflect, Comb.halfValue]
      | cons q C ih =>
        have ih := ih fun p hp ↦ hC p (List.mem_cons_of_mem _ hp)
        have hq := hC q List.mem_cons_self
        simp only [Comb.reflect, List.map_cons, List.sum_cons, Comb.halfValue, map_add, mul_add,
          sum_add_distrib] at ih ⊢
        rw [ih, Diagram.value_join_reflect lam heven (hA p List.mem_cons_self) hq, mul_sum]
        congr 1
        refine sum_congr rfl fun g _ ↦ ?_
        rw [map_mul]
        ring
    have ih := ih fun p hp ↦ hA p (List.mem_cons_of_mem _ hp)
    have h2 : Comb.join axis k (p :: A) (C.reflect axis k) =
        ((C.reflect axis k).map fun q ↦ (p.1 * q.1, Diagram.join axis k p.2 q.2)) ++
          Comb.join axis k A (C.reflect axis k) := by
      simp [Comb.join, List.product_cons, Function.comp_def]
    rw [h2, Comb.value, List.map_append, List.sum_append, h1 C hC]
    rw [Comb.value] at ih
    rw [ih, ← sum_add_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [Comb.halfValue, List.map_cons, List.sum_cons]
    ring

omit [NeZero M] in
theorem Comb.reflect_reflect (B : Comb M) : (B.reflect axis k).reflect axis k = B := by
  simp only [Comb.reflect, List.map_map]
  refine (List.map_congr_left fun p _ ↦ ?_).trans (List.map_id _)
  simp [Diagram.reflect_reflect]

theorem Bare.reflect (heven : Even M) {D : Diagram M} (h : D.Bare axis k) :
    (D.reflect axis k).Bare axis k := fun f hf ↦ by
  obtain ⟨h1, h2⟩ := h _ ((onCut_mirror heven).2 hf)
  exact ⟨h1, by simp only [Diagram.reflect, h2, Option.map_none]⟩

omit [NeZero M] in
theorem Clear.bare {r : ℕ} {D : Diagram M} (h : D.Clear r axis k) : D.Bare axis k := fun f hf ↦
  h.flag f f hf ⟨0, 0, by positivity, by positivity, by simp [move]⟩

variable (axis k)

/-- **The Cauchy-Schwarz inequality at a cut.** Both factors on the right are nonnegative. -/
theorem norm_value_join_sq_le (_h₀ : 0 < lam) (_h₁ : lam < π / 2) (axis : Bool) (k : ZMod M)
    (heven : Even M) {A B : Comb M} (hA : ∀ p ∈ A, p.2.Clear r axis k)
    (hB : ∀ p ∈ B, p.2.Clear r axis k) :
    0 ≤ (A.join axis k (A.reflect axis k)).value lam ∧
      0 ≤ ((B.reflect axis k).join axis k B).value lam ∧
      ‖(A.join axis k B).value lam‖ ^ 2 ≤ ‖(A.join axis k (A.reflect axis k)).value lam‖ *
        ‖((B.reflect axis k).join axis k B).value lam‖ := by
  have hA' (p) (hp : p ∈ A) := (hA p hp).bare
  have hB' : ∀ p ∈ B.reflect axis k, p.2.Bare axis k := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hB q hq).bare.reflect heven
  have sq (C : Comb M) (hC : ∀ p ∈ C, p.2.Bare axis k) :
      (C.join axis k (C.reflect axis k)).value lam =
        ((∑ g, ‖C.halfValue lam axis k g‖ ^ 2 : ℝ) : ℂ) := by
    rw [Comb.value_join_reflect lam heven hC hC]
    push_cast
    exact sum_congr rfl fun g _ ↦ Complex.mul_conj' _
  have h1 := sq A hA'
  have h2 := sq _ hB'
  have h3 := Comb.value_join_reflect lam heven hA' hB'
  rw [Comb.reflect_reflect] at h2 h3
  have p1 : 0 ≤ ∑ g, ‖A.halfValue lam axis k g‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have p2 : 0 ≤ ∑ g, ‖(B.reflect axis k).halfValue lam axis k g‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  rw [h1, h2, h3, Complex.norm_of_nonneg p1, Complex.norm_of_nonneg p2]
  refine ⟨Complex.zero_le_real.2 p1, Complex.zero_le_real.2 p2, ?_⟩
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, RCLike.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### The function itself has no such bound -/

private theorem product_singleton {α β : Type*} (l : List α) (b : β) :
    l ×ˢ [b] = l.map fun a ↦ (a, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.product_cons, ih]; rfl

omit [NeZero M] in
theorem clear_empty : (empty M).Clear r axis k where
  string _ _ := rfl
  flag _ _ _ _ := ⟨rfl, rfl⟩
  point v _ _ _ h := h.1 (by simp [charge, empty])

/-- **Proposition 3.** If all data of `A` are in one half and its value is at least `c B` in units
of the empty torus, then the leaf which consists of this half and its mirror image is at least
`c² B²`. In particular a bound `x B²` for this leaf needs `x ≥ c²`. -/
theorem le_value_join_reflect (h₀ : 0 < lam) (h₁ : lam < π / 2) (axis : Bool) (k : ZMod M)
    (heven : Even M) {A : Comb M} (hA : ∀ p ∈ A, p.2.Clear r axis k)
    (hhalf : ∀ p ∈ A, join axis k p.2 (empty M) = p.2) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h : c * B * ‖(empty M).value lam‖ ≤ ‖A.value lam‖) :
    c ^ 2 * B ^ 2 * ‖(empty M).value lam‖ ≤ ‖(A.join axis k (A.reflect axis k)).value lam‖ := by
  have hE : ∀ p ∈ ([(1, empty M)] : Comb M), p.2.Clear r axis k := by
    intro p hp
    obtain rfl := List.mem_singleton.1 hp
    exact clear_empty r axis k
  have key := (norm_value_join_sq_le lam r h₀ h₁ axis k heven hA hE).2.2
  have e1 : (A.join axis k [(1, empty M)]).value lam = A.value lam := by
    have : A.join axis k [(1, empty M)] = A := by
      rw [Comb.join, product_singleton, List.map_map]
      refine (List.map_congr_left fun p hp ↦ ?_).trans (List.map_id _)
      exact Prod.ext (mul_one _) (hhalf p hp)
    rw [this]
  have e2 : (Comb.join axis k (Comb.reflect axis k [(1, empty M)]) [(1, empty M)]).value lam =
      (empty M).value lam := by
    have : join axis k ((empty M).reflect axis k) (empty M) = empty M := by
      simp [join, reflect, empty, Pi.zero_def]
    simp [Comb.value, Comb.join, Comb.reflect, List.product_cons, this]
  rw [e1, e2] at key
  have h2 : (c * B * ‖(empty M).value lam‖) ^ 2 ≤ ‖A.value lam‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  obtain h0 | h0 := (norm_nonneg ((empty M).value lam)).eq_or_lt
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right (le_trans ?_ (h2.trans key)) h0
    exact le_of_eq (by ring)

end Diagram
end StatMech.Tiles
