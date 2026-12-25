module

public import StatMech.FK.Continuity.Relabel
public import Mathlib.Data.ZMod.Basic

/-!
# Couplings of finite range on tori

A translation-invariant coupling of finite range on `ℤ^d` is wrapped around the torus `(ℤ/N)^d`.
If `N` is large, then the law on the torus dominates the free law on a given box, and an arm from
the box to its outside on the torus is at most as likely as in the wired box. The law on the torus
is a finite law that is invariant under translations. It replaces the infinite-volume measure.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped NNReal
namespace StatMech.Network

-- Equality of vertices is decided classically, as in the general statements on boxes.
attribute [-instance] Fintype.decidablePiFintype

variable {d : ℕ}

/-- The couplings `J` on `ℤ^d` are invariant under translations, and the finite symmetric set `F`
contains all differences of coupled vertices. -/
structure FiniteRange (J : Sym2 (Fin d → ℤ) → ℝ≥0) (F : Finset (Fin d → ℤ)) : Prop where
  inv : ∀ a x y, J s(x + a, y + a) = J s(x, y)
  supp : ∀ y, J s(0, y) ≠ 0 → y ∈ F
  neg : ∀ u ∈ F, -u ∈ F

/-- The projection from `ℤ^d` to the torus. -/
def proj (N : ℕ) (x : Fin d → ℤ) : Fin d → ZMod N := fun i ↦ (x i : ZMod N)

/-- The couplings on the torus. The coupling of two vertices is the sum over all steps in `F` from
one to the other. -/
def wrap (J : Sym2 (Fin d → ℤ) → ℝ≥0) (F : Finset (Fin d → ℤ)) (N : ℕ)
    (e : Sym2 (Fin d → ZMod N)) : ℝ≥0 :=
  ∑ u ∈ F with proj N u = (Quot.out e).2 - (Quot.out e).1, J s(0, u)

section Proj
variable {N : ℕ}

theorem proj_add (x y : Fin d → ℤ) : proj N (x + y) = proj N x + proj N y :=
  funext fun i ↦ Int.cast_add (x i) (y i)

theorem proj_neg (x : Fin d → ℤ) : proj N (-x) = -proj N x := funext fun i ↦ Int.cast_neg (x i)

theorem proj_sub (x y : Fin d → ℤ) : proj N (x - y) = proj N x - proj N y :=
  funext fun i ↦ Int.cast_sub (x i) (y i)

theorem proj_surjective : Function.Surjective (proj N : (Fin d → ℤ) → Fin d → ZMod N) := fun a ↦
  ⟨fun i ↦ (ZMod.intCast_surjective (a i)).choose,
    funext fun i ↦ (ZMod.intCast_surjective (a i)).choose_spec⟩

/-- Vertices whose coordinates differ by less than `N` have different projections. -/
theorem proj_inj {x y : Fin d → ℤ} (h : proj N x = proj N y) (hN : ∀ i, |x i - y i| < N) :
    x = y := by
  funext i
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) N).mp (congrFun h i)
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_sub_comm]; exact hN i)
  omega

/-- The projection is injective on a finite set if `N` is large. -/
theorem eventually_injOn (S : Finset (Fin d → ℤ)) : ∀ᶠ N : ℕ in atTop,
    Set.InjOn (proj N) (S : Set (Fin d → ℤ)) := by
  set M := S.sup fun x ↦ univ.sup fun i ↦ (x i).natAbs
  have hM : ∀ x ∈ S, ∀ i, (x i).natAbs ≤ M := fun x hx i ↦
    (le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)).trans
      (le_sup (f := fun x : Fin d → ℤ ↦ univ.sup fun i ↦ (x i).natAbs) hx)
  refine eventually_atTop.mpr ⟨2 * M + 1, fun N hN x hx y hy h ↦ proj_inj h fun i ↦ ?_⟩
  have h₁ := hM x (mem_coe.mp hx) i
  have h₂ := hM y (mem_coe.mp hy) i
  rw [abs_lt]
  omega

end Proj

namespace FiniteRange

variable {J : Sym2 (Fin d → ℤ) → ℝ≥0} {F : Finset (Fin d → ℤ)} (hF : FiniteRange J F) {N : ℕ}
include hF

theorem eq_zero (x y : Fin d → ℤ) : J s(x, y) = J s(0, y - x) := by
  rw [← hF.inv x 0 (y - x), zero_add, sub_add_cancel]

theorem mem_of_ne {x y : Fin d → ℤ} (h : J s(x, y) ≠ 0) : y - x ∈ F :=
  hF.supp _ (hF.eq_zero x y ▸ h)

theorem neg_eq (u : Fin d → ℤ) : J s(0, -u) = J s(0, u) := by
  rw [← hF.inv u 0 (-u), zero_add, neg_add_cancel, Sym2.eq_swap]

theorem smul (β : ℝ≥0) : FiniteRange (β • J) F where
  inv a x y := congrArg (β * ·) (hF.inv a x y)
  supp y h := hF.supp y (right_ne_zero_of_mul h)
  neg := hF.neg

theorem hasSum (x : Fin d → ℤ) :
    HasSum (fun y ↦ (J s(x, y) : ℝ)) (∑ u ∈ F, (J s(0, u) : ℝ)) := by
  have h : HasSum (fun u ↦ (J s(0, u) : ℝ)) (∑ u ∈ F, (J s(0, u) : ℝ)) :=
    hasSum_sum_of_ne_finset_zero fun u hu ↦ by
      rw [NNReal.coe_eq_zero]
      exact not_not.mp fun h ↦ hu (hF.supp u h)
  refine ((Equiv.subRight x).hasSum_iff.mpr h).congr_fun ?_
  exact fun y ↦ by rw [hF.eq_zero]; rfl

theorem summable (x : Fin d → ℤ) : Summable fun y ↦ (J s(x, y) : ℝ) := (hF.hasSum x).summable

/-- The coupling on the torus in terms of the two vertices. -/
theorem wrap_mk (a b : Fin d → ZMod N) :
    wrap J F N s(a, b) = ∑ u ∈ F with proj N u = b - a, J s(0, u) := by
  have hswap : ∀ a b : Fin d → ZMod N, ∑ u ∈ F with proj N u = b - a, J s(0, u) =
      ∑ u ∈ F with proj N u = a - b, J s(0, u) := by
    intro a b
    refine sum_nbij' (fun u ↦ -u) (fun u ↦ -u) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      (fun u _ ↦ neg_neg u) (fun u _ ↦ neg_neg u) fun u _ ↦ (hF.neg_eq u).symm
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hF.neg u h₁, by rw [proj_neg, h₂, neg_sub]⟩
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hF.neg u h₁, by rw [proj_neg, h₂, neg_sub]⟩
  rcases Sym2.eq_iff.mp (ends_eq s(a, b)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [wrap, h₁, h₂]
  · rw [wrap, h₁, h₂, hswap]

/-- The couplings on the torus are invariant under translations. -/
theorem wrap_add (a b c : Fin d → ZMod N) :
    wrap J F N s(a + c, b + c) = wrap J F N s(a, b) := by
  rw [hF.wrap_mk, hF.wrap_mk, add_sub_add_right_eq_sub]

theorem le_wrap (x y : Fin d → ℤ) : J s(x, y) ≤ wrap J F N s(proj N x, proj N y) := by
  by_cases h : J s(x, y) = 0
  · rw [h]
    exact zero_le
  rw [hF.wrap_mk, hF.eq_zero]
  exact single_le_sum (f := fun u ↦ J s(0, u)) (fun _ _ ↦ zero_le)
    (mem_filter.mpr ⟨hF.mem_of_ne h, proj_sub y x⟩)

variable {Λ S : Finset (Fin d → ℤ)} (hS : Set.InjOn (proj N) (S : Set (Fin d → ℤ)))
  (hΛ : Λ ⊆ S) (hΛF : ∀ x ∈ Λ, ∀ u ∈ F, x + u ∈ S)
include hS hΛ hΛF

/-- On a large torus the couplings inside a box do not change. -/
theorem wrap_eq {x y : Fin d → ℤ} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    wrap J F N s(proj N x, proj N y) = J s(x, y) := by
  have h : ∀ u ∈ F, proj N u = proj N y - proj N x ↔ u = y - x := fun u hu ↦ by
    rw [eq_sub_iff_add_eq, ← proj_add, eq_sub_iff_add_eq, add_comm u x]
    exact ⟨fun h ↦ hS (hΛF x hx u hu) (hΛ hy) h, congrArg _⟩
  rw [hF.wrap_mk, hF.eq_zero x y, sum_filter]
  by_cases hF' : y - x ∈ F
  · rw [sum_eq_single_of_mem _ hF' fun u hu hne ↦ ite_eq_right (mt (h u hu).mp hne),
      ite_eq_left ((h _ hF').mpr rfl)]
  · rw [sum_eq_zero fun u hu ↦ ite_eq_right fun h' ↦ hF' ((h u hu).mp h' ▸ hu)]
    exact (not_not.mp fun h ↦ hF' (hF.supp _ h)).symm

/-- On a large torus the sum of the couplings to the outside of a box does not change. -/
theorem tsum_wrap [NeZero N] {x : Fin d → ℤ} (hx : x ∈ Λ) :
    ∑' b : {b // b ∉ Λ.image (proj N)}, (wrap J F N s(proj N x, b.val) : ℝ) =
      ∑' z : {z // z ∉ Λ}, (J s(x, z.val) : ℝ) := by
  have h₁ := (hF.summable x).sum_add_tsum_subtype_compl Λ
  have h₂ := (hasSum_fintype fun b ↦ (wrap J F N s(proj N x, b) : ℝ)).summable
    |>.sum_add_tsum_subtype_compl (Λ.image (proj N))
  have h₃ : ∑' b, (wrap J F N s(proj N x, b) : ℝ) = ∑ u ∈ F, (J s(0, u) : ℝ) := by
    rw [tsum_fintype]
    simp only [hF.wrap_mk, NNReal.coe_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [eq_sub_iff_add_eq]
    rw [← NNReal.coe_sum, sum_ite_eq, ite_eq_left (mem_univ _)]
  have h₄ : ∑ b ∈ Λ.image (proj N), (wrap J F N s(proj N x, b) : ℝ) =
      ∑ y ∈ Λ, (J s(x, y) : ℝ) := by
    rw [sum_image fun y hy z hz h ↦ hS (hΛ hy) (hΛ hz) h]
    exact sum_congr rfl fun y hy ↦ by rw [hF.wrap_eq hS hΛ hΛF hx hy]
  rw [h₃, h₄] at h₂
  rw [(hF.hasSum x).tsum_eq] at h₁
  linarith

/-- On a large torus, an arm to the outside of a box is at most as likely as in the wired box. -/
theorem chance_arm_le [NeZero N] {q : ℝ} (hq : 1 ≤ q) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    chance (pairLaw (wrap J F N) q (zero_lt_one.trans_le hq))
      (fun A ↦ ∃ z ∉ Λ.image (proj N), (pairNet _).Linked A (proj N x) z) ≤
        wiredArm J q (zero_lt_one.trans_le hq) x Λ := by
  rw [← wiredArm_image (J' := wrap J F N) (hS.mono hΛ) (fun x hx y hy ↦ hF.wrap_eq hS hΛ hΛF hx hy)
    (fun x hx ↦ hF.tsum_wrap hS hΛ hΛF hx) (zero_lt_one.trans_le hq) hx]
  exact chance_pair_le_wiredArm _ hq (mem_image_of_mem _ hx)

omit hS hΛ hΛF

/-- The free law on a box is dominated by the law on every torus into which the box fits. -/
theorem chance_box_le [NeZero N] {q : ℝ} (hq : 1 ≤ q)
    (hΛN : Set.InjOn (proj N) (Λ : Set (Fin d → ℤ)))
    {P : Finset (Sym2 (Fin d → ZMod N)) → Prop} (hP : Monotone P) :
    chance (freeBox J q (zero_lt_one.trans_le hq) Λ) (fun A ↦ P (boxImage (proj N) Λ A)) ≤
      chance (pairLaw (wrap J F N) q (zero_lt_one.trans_le hq)) P :=
  chance_box_le_pair hΛN (fun x _ y _ ↦ hF.le_wrap x y) hq hP

/-- The wired law is invariant under translations. -/
theorem wiredArm_add {q : ℝ} (hq : 0 < q) {Λ : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (a : Fin d → ℤ) (hx : x ∈ Λ) :
    wiredArm J q hq (x + a) (Λ.image (· + a)) = wiredArm J q hq x Λ := by
  refine wiredArm_image (ψ := (· + a)) (add_left_injective a).injOn
    (fun x _ y _ ↦ hF.inv a x y) (fun x _ ↦ ?_) hq hx
  have h₁ := (hF.summable x).sum_add_tsum_subtype_compl Λ
  have h₂ := (hF.summable (x + a)).sum_add_tsum_subtype_compl (Λ.image (· + a))
  rw [sum_image (add_left_injective a).injOn, sum_congr rfl fun y _ ↦
    congrArg NNReal.toReal (hF.inv a x y), (hF.hasSum _).tsum_eq] at h₂
  rw [(hF.hasSum x).tsum_eq] at h₁
  linarith

/-- The probability of an infinite cluster is the same at all vertices. -/
theorem wiredTheta_add {q : ℝ} (hq : 0 < q) (x a : Fin d → ℤ) :
    wiredTheta J q hq (x + a) = wiredTheta J q hq x := by
  have hle : ∀ x a : Fin d → ℤ, wiredTheta J q hq (x + a) ≤ wiredTheta J q hq x := by
    intro x a
    have : Nonempty {Λ : Finset (Fin d → ℤ) // x ∈ Λ} := ⟨⟨{x}, mem_singleton_self x⟩⟩
    refine le_ciInf fun Λ ↦ ?_
    rw [← hF.wiredArm_add hq a Λ.property]
    exact ciInf_le (f := fun Λ : {Λ : Finset (Fin d → ℤ) // x + a ∈ Λ} ↦
      wiredArm J q hq (x + a) Λ.val) ⟨0, Set.forall_mem_range.mpr fun Λ ↦ chance_nonneg _ _⟩
        ⟨Λ.val.image (· + a), mem_image_of_mem _ Λ.property⟩
  refine (hle x a).antisymm ?_
  have := hle (x + a) (-a)
  rwa [add_neg_cancel_right] at this

end FiniteRange

end StatMech.Network
