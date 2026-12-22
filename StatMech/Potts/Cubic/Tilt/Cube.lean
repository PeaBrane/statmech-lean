module

public import StatMech.Potts.Cubic.Torus
public import StatMech.Potts.Cubic.Tilt.OneSite
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Set

/-!
# The one-site bound in a cube of the periodic lattice

Bonds that become loops after wiring contribute a constant factor, so they can be removed.
A cube of radius `l` embeds in the periodic cube when `2 * l` is less than the side, and
wiring its complement leaves the wired cube of the integer lattice plus loops.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Cubic.Tilt

section Loops

variable {U E E' : Type*} (H : Network U E) (K : Network U E') (i : E' ↪ E)

/-- The open bonds of the smaller network. -/
def pull (A : Finset E) : Finset E' := A.preimage i i.injective.injOn

variable {H K i} (hs : ∀ e, H.src (i e) = K.src e) (ht : ∀ e, H.dst (i e) = K.dst e)
  (hl : ∀ e, (∀ e', i e' ≠ e) → H.src e = H.dst e)

include hs ht hl

theorem linked_pull (A : Finset E) (x y : U) :
    H.Linked A x y ↔ K.Linked (pull i A) x y := by
  constructor
  · refine H.eq_of_compatible A (σ := K.block (pull i A)) fun e he ↦ ?_
    by_cases h : ∃ e', i e' = e
    · obtain ⟨e', rfl⟩ := h
      rw [hs, ht]
      exact K.edge_linked _ (mem_preimage.mpr he)
    · rw [hl e (not_exists.mp h)]
  · refine K.eq_of_compatible _ (σ := H.block A) fun e he ↦ ?_
    rw [← hs, ← ht]
    exact H.edge_linked A (mem_preimage.mp he)

theorem count_pull [Fintype U] (A : Finset E) : H.count A = K.count (pull i A) := by
  refine Fintype.card_congr (Quotient.congrRight fun x y ↦ ?_)
  exact Quotient.eq.symm.trans ((linked_pull hs ht hl A x y).trans Quotient.eq)

/-- Removing loops leaves the law of the other bonds unchanged. -/
theorem expect_pull [Fintype U] [Fintype E] [Fintype E'] (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (q : ℝ) (hq : 0 < q) (f : Finset E' → ℝ) :
    (H.fk v hv q hq).expect (fun A ↦ f (pull i A)) =
      (K.fk (fun e ↦ v (i e)) (fun e ↦ hv (i e)) q hq).expect f := by
  let L := ↥((Set.range i)ᶜ)
  let e : E' ⊕ L ≃ E :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range i))
  have e₁ (a : E') : e (.inl a) = i a := rfl
  have e₂ (a : L) : e (.inr a) = a := rfl
  let φ : Finset E' × Finset L ≃ Finset E := Finset.sumEquiv.symm.toEquiv.trans e.finsetCongr
  have hφ (p : Finset E' × Finset L) : φ p = (p.1.disjSum p.2).map e.toEmbedding := rfl
  have h₁ (p : Finset E' × Finset L) : pull i (φ p) = p.1 := by
    ext a
    rw [pull, mem_preimage, hφ, ← e₁, mem_map_equiv, Equiv.symm_apply_apply, inl_mem_disjSum]
  have h₂ (p : Finset E' × Finset L) : (H.fk v hv q hq).mass (φ p) =
      (K.fk (fun e ↦ v (i e)) (fun e ↦ hv (i e)) q hq).mass p.1 *
        ∏ a ∈ p.2, v a := by
    change Network.bondMass v (φ p) * q ^ H.count (φ p) =
      Network.bondMass (fun e ↦ v (i e)) p.1 * q ^ K.count p.1 * _
    rw [count_pull hs ht hl, h₁, Network.bondMass, hφ, prod_map, prod_disjSum]
    simp only [Equiv.coe_toEmbedding, e₁, e₂, Network.bondMass]
    ring
  let c : ℝ := ∑ S : Finset L, ∏ a ∈ S, v a
  have hsum (g : Finset E' → ℝ) : ∑ A, (H.fk v hv q hq).mass A * g (pull i A) =
      c * ∑ B, (K.fk (fun e ↦ v (i e)) (fun e ↦ hv (i e)) q hq).mass B * g B := by
    rw [← φ.sum_comp, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    simp only [h₁, h₂, c, sum_mul]
    exact sum_congr rfl fun S _ ↦ by ring
  have htot := hsum fun _ ↦ 1
  simp only [mul_one] at htot
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at htot
    exact (H.fk v hv q hq).pos.ne' htot
  unfold Weight.expect Weight.total
  simp only [smul_eq_mul]
  rw [hsum, htot, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

end Loops

variable {d N : ℕ}

/-- Reduce an integer vector modulo the side of the periodic cube. -/
def cast (N : ℕ) (z : Site d) : Torus d N := fun i ↦ (z i : ZMod N)

theorem cast_add_dir (z : Site d) (i : Fin d) : cast N (z + dir i) = cast N z + shift N i := by
  funext k
  by_cases h : k = i
  · subst h
    simp [cast, dir, shift]
  · simp [cast, dir, shift, h]

theorem cast_injOn {l : ℕ} (h : 2 * l < N) : Set.InjOn (cast (d := d) N) (box d l) := by
  intro a ha b hb hab
  funext i
  have h₁ := mem_box.mp ha i
  have h₂ := mem_box.mp hb i
  have h₃ : ((a i : ℤ) : ZMod N) = (b i : ℤ) := congrFun hab i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h₃
  have := Int.eq_zero_of_abs_lt_dvd h₃ (by rw [abs_lt]; omega)
  omega

theorem inner_subset (d l : ℕ) : inner d l ⊆ box d l := filter_subset _ _

theorem mem_inner {l : ℕ} {x : Site d} : x ∈ inner d l ↔ ∀ i, (x i).natAbs < l := by
  rw [inner, mem_filter, mem_box, and_iff_right_iff_imp]
  exact fun h i ↦ (h i).le

theorem zero_mem_inner {l : ℕ} (hl : 0 < l) : (0 : Site d) ∈ inner d l :=
  mem_inner.mpr fun _ ↦ by simpa using hl

/-- The interior of the cube of radius `l` centred at `o`, inside the periodic cube. -/
def place {l : ℕ} (h : 2 * l < N) (o : Torus d N) : inner d l ↪ Torus d N where
  toFun z := o + cast N z.1
  inj' a b hab := Subtype.ext
    (cast_injOn h (inner_subset d l a.2) (inner_subset d l b.2) (add_left_cancel hab))

/-- The bonds of the cube of radius `l` centred at `o`, inside the periodic cube. -/
def placeBond {l : ℕ} (h : 2 * l < N) (o : Torus d N) : bonds d l ↪ Fin d × Torus d N where
  toFun e := (e.1.1, o + cast N e.1.2)
  inj' a b hab := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hab
    exact Subtype.ext (Prod.ext h₁
      (cast_injOn h (mem_bonds.mp a.2).1 (mem_bonds.mp b.2).1 (add_left_cancel h₂)))

theorem place_collapse {l : ℕ} (h : 2 * l < N) (o : Torus d N) {z : Site d} (hz : z ∈ box d l) :
    Function.partialInv (place h o) (o + cast N z) = collapse d l z := by
  by_cases hi : z ∈ inner d l
  · rw [collapse, dite_eq_left hi]
    exact inv_apply (place h o) ⟨z, hi⟩
  · rw [collapse, dite_eq_right hi]
    refine inv_none _ fun w hw ↦ hi ?_
    rw [← cast_injOn h (inner_subset d l w.2) hz (add_left_cancel hw)]
    exact w.2

variable {l : ℕ} (h : 2 * l < N) (o : Torus d N)

theorem place_src (e : bonds d l) :
    (wired (torusNet d N) (place h o)).src (placeBond h o e) = (wiredNet d l).src e :=
  place_collapse h o (mem_bonds.mp e.2).1

theorem place_dst (e : bonds d l) :
    (wired (torusNet d N) (place h o)).dst (placeBond h o e) = (wiredNet d l).dst e := by
  change Function.partialInv (place h o) (o + cast N e.1.2 + shift N e.1.1) = _
  rw [add_assoc, ← cast_add_dir]
  exact place_collapse h o (mem_bonds.mp e.2).2

theorem dir_natAbs (i k : Fin d) : (dir i k).natAbs ≤ 1 := by
  by_cases h : k = i
  · subst h
    simp [dir]
  · simp [dir, h]

/-- A bond of the periodic cube outside the box has both ends off the interior. -/
theorem place_loop (e : Fin d × Torus d N) (he : ∀ b, placeBond h o b ≠ e) :
    (wired (torusNet d N) (place h o)).src e = (wired (torusNet d N) (place h o)).dst e := by
  have near (z : Site d) (hz : z ∈ inner d l) (s : ℤ) (hs : s.natAbs ≤ 1) :
      z + s • dir e.1 ∈ box d l := mem_box.mpr fun k ↦ by
    have h₁ := mem_inner.mp hz k
    have h₂ : (s * dir e.1 k).natAbs ≤ 1 := by
      rw [Int.natAbs_mul]
      exact mul_le_one' hs (dir_natAbs e.1 k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  have h₁ : ∀ w, place h o w ≠ e.2 := by
    intro w hw
    refine he ⟨(e.1, w.1), mem_bonds.mpr ⟨inner_subset d l w.2, ?_⟩⟩ (Prod.ext rfl hw)
    simpa using near w.1 w.2 1 (by simp)
  have h₂ : ∀ w, place h o w ≠ e.2 + shift N e.1 := by
    intro w hw
    refine he ⟨(e.1, w.1 - dir e.1), mem_bonds.mpr ⟨?_, ?_⟩⟩ (Prod.ext rfl ?_)
    · simpa [sub_eq_add_neg] using near w.1 w.2 (-1) (by simp)
    · simpa using inner_subset d l w.2
    · have hc := cast_add_dir (N := N) (w.1 - dir e.1) e.1
      rw [sub_add_cancel] at hc
      change o + cast N w.1 = _ at hw
      rw [hc, ← add_assoc] at hw
      exact add_right_cancel hw
  exact (inv_none _ h₁).trans (inv_none _ h₂).symm

variable [NeZero N] {q : ℕ} [NeZero q] {β : ℝ}

/-- Wiring the complement of a cube in the periodic lattice gives the wired cube. -/
theorem bound_eq (hl : 0 < l) :
    bound (torusNet d N) (place h o) (fun _ ↦ act β) (Fin q) (fun _ ↦ act_nonneg β)
      ⟨0, zero_mem_inner hl⟩ = 1 / q + (1 - 1 / q) * wiredArm d q β l := by
  have h₁ := expect_pull (place_src h o) (place_dst h o) (place_loop h o)
    (fun _ ↦ act β) (fun _ ↦ act_nonneg β) q (Nat.cast_pos.mpr (NeZero.pos q))
    (fun A ↦ if (wiredNet d l).Linked A (some ⟨0, zero_mem_inner hl⟩) none then (1 : ℝ) else 0)
  simp only [← linked_pull (place_src h o) (place_dst h o) (place_loop h o)] at h₁
  have h₂ : collapse d l 0 = some ⟨0, zero_mem_inner hl⟩ := dite_eq_left _
  unfold bound wiredArm wiredLaw
  simp only [Fintype.card_fin, one_div, h₂]
  rw [h₁]

include h in
/-- One spin of the periodic Potts model can be removed from an exponential moment, provided
the remaining factor does not depend on the spins of the open cube around it. -/
theorem expect_exp_site (hl : 0 < l) {c : ℝ} (hc : 0 ≤ c) (F : (Torus d N → Fin q) → ℝ)
    (h₀ : ∀ σ, 0 ≤ F σ)
    (hF : ∀ τ σ, (∀ y, (∀ z ∈ inner d l, o + cast N z ≠ y) → σ y = τ y) → F σ = F τ) :
    (torusSpin d N q β).expect (fun σ ↦ Real.exp (c * first σ o) * F σ) ≤
      (1 + (Real.exp c - 1) * (1 / q + (1 - 1 / q) * wiredArm d q β l)) *
        (torusSpin d N q β).expect F := by
  have h₁ := expect_color_le (torusNet d N) (place h o) (fun _ ↦ act β) (fun _ ↦ act_nonneg β)
    ⟨0, zero_mem_inner hl⟩ (0 : Fin q) F h₀
    (fun τ σ hτ ↦ hF τ σ fun y hy ↦ hτ y fun w ↦ hy w.1 w.2)
  rw [bound_eq h o hl] at h₁
  have ho : place h o ⟨0, zero_mem_inner hl⟩ = o := by
    change o + cast N 0 = o
    funext k
    simp [cast]
  rw [ho] at h₁
  have h₁ : (torusSpin d N q β).expect (fun σ ↦ first σ o * F σ) ≤
      (1 / q + (1 - 1 / q) * wiredArm d q β l) * (torusSpin d N q β).expect F := by
    unfold first torusSpin
    convert h₁
  have h₂ (σ : Torus d N → Fin q) : Real.exp (c * first σ o) * F σ =
      F σ + (Real.exp c - 1) • (first σ o * F σ) := by
    unfold first
    split <;> simp
    ring
  simp_rw [h₂]
  rw [Weight.expect_add, Weight.expect_smul, smul_eq_mul, add_mul, one_mul, mul_assoc]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (Real.one_le_exp hc))) _

end StatMech.Cubic.Tilt
