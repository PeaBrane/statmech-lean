module

public import StatMech.FK.Continuity.Nearest
public import StatMech.Percolation.LongRange.Directions

/-!
# The critical point is positive and finite

For `q ≥ 1` and `d ≥ 2`, let the couplings on `ℤ^d` be translation invariant, of finite range, and
connect the lattice. Then the critical inverse temperature of the wired random-cluster measure is
positive and finite, and there is an infinite cluster with positive probability at every larger
inverse temperature. The case of nearest neighbors is `wiredCritical_nearest_pos`.

The proof compares with independent percolation. Couplings that connect the lattice charge two
linearly independent vectors, and the bonds along these vectors contain a planar percolation.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
open Peapods.LongRange
namespace StatMech.Network

variable {d : ℕ} {J : Sym2 (Fin d → ℤ) → ℝ≥0} {F : Finset (Fin d → ℤ)} {q : ℝ}

/-- Couplings that are invariant under translations and have finite range, as a kernel. -/
def rangeKernel (hF : FiniteRange J F) : Kernel d where
  J x := J s(x, 0)
  nonneg _ := NNReal.coe_nonneg _
  even x := by
    rw [← hF.inv x (-x) 0, neg_add_cancel, zero_add, Sym2.eq_swap]
  summable := by
    refine summable_of_hasFiniteSupport (F.finite_toSet.subset fun x hx ↦
      mem_coe.mpr (hF.supp x fun h ↦ hx ?_))
    rw [Sym2.eq_swap] at h
    exact NNReal.coe_eq_zero.mpr h

theorem FiniteRange.smul_eq (hF : FiniteRange J F) (β : ℝ≥0) :
    β • J = kernelCoupling (rangeKernel hF) β := by
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    refine NNReal.eq ?_
    rw [coe_kernelCoupling _ β.coe_nonneg, Kernel.pairWeight_mk]
    change (β : ℝ) * J s(x, y) = β * J s(x - y, 0)
    rw [← hF.inv (-y) x y, add_neg_cancel, sub_eq_add_neg]

theorem FiniteRange.wiredTheta_one (hF : FiniteRange J F) (β : ℝ≥0) :
    wiredTheta (β • J) 1 zero_lt_one 0 = (rangeKernel hF).theta β := by
  rw [hF.smul_eq]
  exact StatMech.Network.wiredTheta_one _ β.coe_nonneg

/-- Couplings that connect the lattice charge two linearly independent vectors. -/
theorem exists_independent (hd : 2 ≤ d) (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) :
    ∃ v w : Fin d → ℤ, Independent v w ∧ 0 < J s(v, 0) ∧ 0 < J s(w, 0) := by
  by_contra! hno
  -- All charged vectors lie on one line, so the whole lattice does.
  have hline (v : Fin d → ℤ) (hv : 0 < J s(v, 0)) (i j : Fin d) (z : Fin d → ℤ) :
      z i * v j = z j * v i := by
    have h₁ (w : Fin d → ℤ) (hw : 0 < J s(w, 0)) : w i * v j = w j * v i := by
      by_contra h₂
      refine (hno v w (fun a b hab ↦ ?_) hv).not_gt hw
      have h₃ : a * v i + b * w i = 0 := congrFun hab i
      have h₄ : a * v j + b * w j = 0 := congrFun hab j
      have h₅ : w i * v j - w j * v i ≠ 0 := sub_ne_zero.mpr h₂
      constructor
      · refine (mul_eq_zero.mp (?_ : a * (w i * v j - w j * v i) = 0)).resolve_right h₅
        linear_combination w i * h₄ - w j * h₃
      · refine (mul_eq_zero.mp (?_ : b * (w i * v j - w j * v i) = 0)).resolve_right h₅
        linear_combination v j * h₃ - v i * h₄
    induction hconn 0 z with
    | refl => simp
    | @tail a b _ hab ih =>
      have h₂ := h₁ (b - a) (by
        rwa [← hinv a, sub_add_cancel, zero_add, Sym2.eq_swap])
      rw [Pi.sub_apply, Pi.sub_apply] at h₂
      linear_combination ih + h₂
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ zero_ne_one (Fin.mk.inj h)
  -- The first step of a path from the origin is a charged vector that is not zero.
  obtain ⟨v, hv, hv₀⟩ : ∃ v : Fin d → ℤ, 0 < J s(v, 0) ∧ v ≠ 0 := by
    by_contra! h₀
    have h₁ (z : Fin d → ℤ) : z = 0 := by
      induction hconn 0 z with
      | refl => rfl
      | @tail a b _ hab ih =>
        rw [ih, Sym2.eq_swap] at hab
        exact h₀ b hab
    exact one_ne_zero (congrFun (h₁ 1) i₀)
  refine hv₀ (funext fun j ↦ ?_)
  obtain ⟨i, hij⟩ : ∃ i, i ≠ j := by
    by_cases h : i₀ = j
    · exact ⟨i₁, h ▸ hne.symm⟩
    · exact ⟨i₀, h⟩
  have h := hline v hv i j (Pi.single i 1)
  rwa [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, one_mul, zero_mul] at h

theorem wiredTheta_mono {V : Type*} {J J' : Sym2 V → ℝ≥0} (h : J ≤ J')
    (hs : ∀ x, Summable fun y ↦ (J' s(x, y) : ℝ)) (hq : 1 ≤ q) (x : V) :
    wiredTheta J q (zero_lt_one.trans_le hq) x ≤ wiredTheta J' q (zero_lt_one.trans_le hq) x := by
  refine ciInf_mono ⟨0, Set.forall_mem_range.mpr fun _ ↦ chance_nonneg _ _⟩ fun Λ ↦
    chance_fk_mono _ _ (fun e ↦ ?_) hq (monotone_toOutside x Λ.val)
  rcases e with e | y
  · exact sub_le_sub_right (Real.exp_le_exp.mpr (NNReal.coe_le_coe.mpr (h e))) 1
  · refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    have h₁ := (hs y).subtype fun z ↦ z ∉ Λ.val
    exact Summable.tsum_le_tsum (fun z ↦ NNReal.coe_le_coe.mpr (h _))
      (h₁.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) fun z ↦ NNReal.coe_le_coe.mpr (h _)) h₁

/-- **The critical point is finite**: the wired measure has an infinite cluster at some `β`. -/
theorem exists_wiredTheta_pos (hd : 2 ≤ d) (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (x : Fin d → ℤ) :
    ∃ β : ℝ≥0, 0 < wiredTheta (β • J) q (zero_lt_one.trans_le hq) x := by
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  obtain ⟨v, w, h, hv, hw⟩ := exists_independent hd hinv hconn
  obtain ⟨β, hβ, hθ⟩ := (rangeKernel hF).exists_supercritical_of_independent h
    (NNReal.coe_pos.mpr hv) (NNReal.coe_pos.mpr hw)
  lift β to ℝ≥0 using hβ
  lift q to ℝ≥0 using zero_le_one.trans hq
  refine ⟨q * β, ?_⟩
  have h₁ := (hF.smul (q * β)).wiredTheta_add (zero_lt_one.trans_le hq) 0 x
  rw [zero_add] at h₁
  rw [h₁, mul_smul]
  rw [← hF.wiredTheta_one] at hθ
  exact hθ.trans_le (wiredTheta_one_le hq 0)

/-- **The critical point is positive.** -/
theorem wiredCritical_pos (hd : 2 ≤ d) (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    (x : Fin d → ℤ) : 0 < wiredCritical J q (zero_lt_one.trans_le hq) x := by
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  obtain ⟨v, w, h, hv, hw⟩ := exists_independent hd hinv hconn
  have hv : 0 < (rangeKernel hF).J v := NNReal.coe_pos.mpr hv
  have hc := (rangeKernel hF).critical_pos
    ((rangeKernel hF).exists_supercritical_of_independent h hv (NNReal.coe_pos.mpr hw))
    ((rangeKernel hF).summable.tsum_pos (rangeKernel hF).nonneg _ hv)
  refine (Real.toNNReal_pos.mpr hc).trans_le
    (le_csInf (exists_wiredTheta_pos hd hinv hfin hconn hq x) fun β hβ ↦ ?_)
  refine Real.toNNReal_le_iff_le_coe.mpr ((rangeKernel hF).critical_le β.coe_nonneg ?_)
  have h₁ := (hF.smul β).wiredTheta_add (zero_lt_one.trans_le hq) 0 x
  rw [zero_add] at h₁
  rw [← hF.wiredTheta_one]
  exact (h₁ ▸ hβ : 0 < wiredTheta (β • J) q _ 0).trans_le (wiredTheta_le_one hq 0)

/-- Above the critical point the wired measure has an infinite cluster. Below it there is none, by
the definition of `wiredCritical`. -/
theorem wiredTheta_pos_of_critical_lt (hd : 2 ≤ d)
    (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y)) (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q)
    {x : Fin d → ℤ} {β : ℝ≥0} (h : wiredCritical J q (zero_lt_one.trans_le hq) x < β) :
    0 < wiredTheta (β • J) q (zero_lt_one.trans_le hq) x := by
  obtain ⟨F, hF⟩ := exists_finiteRange hinv hfin
  have hne : {β : ℝ≥0 | 0 < wiredTheta (β • J) q (zero_lt_one.trans_le hq) x}.Nonempty :=
    exists_wiredTheta_pos hd hinv hfin hconn hq x
  obtain ⟨β', hβ', h₁⟩ := exists_lt_of_csInf_lt hne h
  exact lt_of_lt_of_le hβ' (wiredTheta_mono
    (fun e ↦ mul_le_mul_of_nonneg_right h₁.le (zero_le (a := J e))) (hF.smul β).summable hq x)

end StatMech.Network
