module

public import StatMech.RandomCurrent.Ghost
import StatMech.Finite.Product

/-!
Transport a pair of sources along an interior path, as in Aizenman, Duminil-Copin and
Sidoravicius (3.8)–(3.10). Integrating over the edge before changing its parity gives
a factor `tanh (J e)` for every edge and works for any increasing event of the support.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

/-- Toggling the second parity pays for opening the edge uniformly over the first parity. -/
theorem joint_tanh_le {t : ℝ} (ht : 0 ≤ t) (p r : Bit) :
    Real.tanh t * (joint t true p r true + joint t true p r false) ≤
      joint t true p (r + 1) true := by
  have bit : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, div_le_iff₀ (Real.cosh_pos t)]
  rcases bit r with rfl | rfl
  · simp [joint, single, mul_assoc, mul_left_comm, mul_comm]
  rcases bit p with rfl | rfl
  · simp [joint, single, bit_add_self, ← sq, ← Real.sinh_sq, mul_left_comm, mul_comm]
  have h : Real.sinh t * Real.sinh t ≤ Real.cosh t * Real.cosh t := by
    rw [← sq, ← sq, Real.cosh_sq]
    exact le_add_of_nonneg_right zero_le_one
  simpa [joint, single, bit_add_self, mul_assoc] using
    mul_le_mul_of_nonneg_left h (Real.sinh_nonneg_iff.mpr ht)

private theorem tanh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos _).le

variable {V E : Type*} [Fintype E] [DecidableEq E] {J : E → ℝ} {I : Finset E} {e : E}

private theorem jointMass_update_le (hJ : ∀ f, 0 ≤ J f) (he : e ∈ I)
    (p r : E → Bit) (b : E → Bool) :
    Real.tanh (J e) * (jointMass J I p r (Function.update b e true) +
      jointMass J I p r (Function.update b e false)) ≤
      jointMass J I p (r + Pi.single e 1) (Function.update b e true) := by
  let z := ∏ f ∈ univ.erase e, joint (J f) (decide (f ∈ I)) (p f) (r f) (b f)
  have hz : 0 ≤ z := prod_nonneg fun f _ ↦ joint_nonneg (hJ f) _ _ _ _
  have factor (s : E → Bit) (hs : ∀ f, f ≠ e → s f = r f) (v : Bool) :
      jointMass J I p s (Function.update b e v) = joint (J e) true (p e) (s e) v * z := by
    unfold jointMass
    rw [← mul_prod_erase univ _ (mem_univ e), Function.update_self, decide_eq_true he]
    congr 1
    refine prod_congr rfl fun f hf ↦ ?_
    have hne := (mem_erase.mp hf).1
    rw [hs f hne, Function.update_of_ne hne]
  rw [factor r (fun _ _ ↦ rfl), factor r (fun _ _ ↦ rfl),
    factor _ (fun f hf ↦ by simp [hf]), Pi.add_apply, Pi.single_eq_same,
    ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (joint_tanh_le (hJ e) _ _) hz

variable (G : Network V E)

private theorem sector_update_le (hJ : ∀ f, 0 ≤ J f) (he : e ∈ I)
    (a c : (V → Bit) → Bit) (b : E → Bool) :
    Real.tanh (J e) * (sector G J I a c (Function.update b e true) +
      sector G J I a c (Function.update b e false)) ≤
      sector G J I a (c + pair (G.src e) (G.dst e)) (Function.update b e true) := by
  unfold sector
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  let w := fun r ↦ if flux G p = a ∧ flux G r = c + pair (G.src e) (G.dst e) then
    jointMass J I p r (Function.update b e true) else 0
  have hsum : ∑ r, w (r + Pi.single e 1) = ∑ r, w r :=
    Equiv.sum_comp (Equiv.addRight (Pi.single e 1)) w
  rw [← sum_add_distrib, mul_sum, ← hsum]
  refine sum_le_sum fun r _ ↦ ?_
  simp only [w, flux_add, flux_single, add_left_inj]
  split
  · exact jointMass_update_le hJ he p r b
  · simp

private theorem two_mul_sum_update (e : E) (w : (E → Bool) → ℝ) :
    2 * (∑ b, w b) = ∑ b, (w (Function.update b e true) + w (Function.update b e false)) := by
  have h := Equiv.sum_comp (spareSwap Bool e) (fun x ↦ w x.1)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, two_mul] at h ⊢
  exact h.symm

/-- Any increasing event of the full support can be transported across one interior edge. -/
theorem tanh_mul_increasing_le (hJ : ∀ f, 0 ≤ J f) (he : e ∈ I)
    (a c : (V → Bit) → Bit) {P : (E → Bool) → Prop} (hP : Monotone P) :
    Real.tanh (J e) * (∑ b, if P b then sector G J I a c b else 0) ≤
      ∑ b, if P b then sector G J I a (c + pair (G.src e) (G.dst e)) b else 0 := by
  let w := fun d b ↦ if P b then sector G J I a d b else 0
  have hw (d b) : 0 ≤ w d b := by
    unfold w
    split
    · exact sector_nonneg G hJ _ _ _ _
    · exact le_rfl
  have hw' (d b) : w d b ≤ sector G J I a d b := by
    unfold w
    split
    · exact le_rfl
    · exact sector_nonneg G hJ _ _ _ _
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 from zero_lt_two)).mp
  rw [mul_left_comm, two_mul_sum_update e (w c),
    two_mul_sum_update e (w (c + pair (G.src e) (G.dst e))), mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  refine le_add_of_le_of_nonneg ?_ (hw _ _)
  by_cases hb : P (Function.update b e true)
  · refine (mul_le_mul_of_nonneg_left (add_le_add (hw' _ _) (hw' _ _))
      (tanh_nonneg_of_nonneg (hJ e))).trans ?_
    simpa only [w, hb, ite_true] using sector_update_le G hJ he a c b
  have hb' : ¬ P (Function.update b e false) := by
    intro h
    apply hb
    refine hP ?_ h
    intro f
    by_cases hf : f = e
    · simp [hf]
    · simp [hf]
  simp [w, hb, hb']

/-- Iterating the comparison along an arbitrary finite set of interior edges. -/
theorem prod_tanh_mul_increasing_le (hJ : ∀ f, 0 ≤ J f) {S : Finset E} (hs : S ⊆ I)
    (a c : (V → Bit) → Bit) {P : (E → Bool) → Prop} (hP : Monotone P) :
    (∏ e ∈ S, Real.tanh (J e)) * (∑ b, if P b then sector G J I a c b else 0) ≤
      ∑ b, if P b then sector G J I a (c + ∑ e ∈ S, pair (G.src e) (G.dst e)) b else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    obtain ⟨heI, hSI⟩ := insert_subset_iff.mp hs
    rw [prod_insert he, sum_insert he, add_comm (pair _ _), ← add_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hSI) (tanh_nonneg_of_nonneg (hJ e))).trans
      (tanh_mul_increasing_le G hJ heI _ _ hP)

/-- A connecting path provides the mod-two edge set needed by the transport estimate. -/
theorem exists_pair_sum_of_linked {x y : V} (h : G.Linked I x y) :
    ∃ S ⊆ I, ∑ e ∈ S, pair (G.src e) (G.dst e) = pair x y := by
  obtain ⟨p, hp, hs⟩ := exists_flux_of_linked G I h
  refine ⟨univ.filter fun e ↦ p e = 1, ?_, ?_⟩
  · intro f hf
    by_contra hn
    have he := (mem_filter.mp hf).2
    rw [hs f hn] at he
    exact zero_ne_one he
  rw [← hp]
  funext σ
  rw [Finset.sum_apply σ _ (fun e ↦ pair (G.src e) (G.dst e)), sum_filter]
  unfold flux
  refine sum_congr rfl fun e _ ↦ ?_
  have bit : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases bit (p e) with h | h <;> simp [h, pair]

/-- The disconnected part of the two-source sector is bounded by the sourceless
ghost connection. The hypothesis on `S` holds for every path between the source vertices. -/
theorem path_mul_disconnected_le (δ : V) (hJ : ∀ f, 0 ≤ J f)
    (hδ : ∀ f, f ∉ I → G.src f = δ ∨ G.dst f = δ)
    {x y : V} {S : Finset E} (hs : S ⊆ I)
    (hp : ∑ f ∈ S, pair (G.src f) (G.dst f) = pair x y) :
    (∏ f ∈ S, Real.tanh (J f)) *
      (∑ b, if G.Linked (bonds I b) x y then 0 else sector G J I 0 (pair x y) b) ≤
      ∑ b, if G.Linked (bonds univ b) x δ then sector G J I 0 0 b else 0 := by
  have hP : Monotone (fun b ↦ G.Linked (bonds univ b) x δ) := by
    intro b c hbc h
    refine G.linked_mono _ ?_ h
    intro f hf
    obtain ⟨hf, hb⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hf, Bool.le_iff_imp.mp (hbc f) hb⟩
  have ht := prod_tanh_mul_increasing_le G hJ hs 0 (pair x y) hP
  rw [hp, pair_add_self] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) ?_) ht
  · intro b _
    have h0 := sector_nonneg G hJ I 0 (pair x y) b
    by_cases hsep : G.Linked (bonds I b) x y
    · simp only [hsep, ite_true]
      split <;> first | exact le_rfl | exact h0
    by_cases h : sector G J I 0 (pair x y) b = 0
    · simp [h]
    simp [hsep, (linked_ghost_of_sector G δ hδ h hsep).1]
  · exact prod_nonneg fun f _ ↦ tanh_nonneg_of_nonneg (hJ f)

end StatMech.RandomCurrent
