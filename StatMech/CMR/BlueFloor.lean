module

public import StatMech.CMR.Annealed

/-!
# Off-star comparison for fair ±1 disorder

Pair the two choices of an incident sign with every other sign fixed. The
partition functions can differ by a factor at most exp(2β), so the *inverse
squares* can differ by exp(4β). Summing this pair before changing a replica
edge product keeps the comparison cost quadratic in β at each incident edge.
This gives the binary-disorder overlap and bond floors of the
Machta–Newman–Stein comparison in Appendix H of arXiv:2609.22301.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace StatMech.CMR

namespace BlueFloor

private theorem cosh_ratio (β : ℝ) :
    cosh (4 * β) / cosh (2 * β) =
      (exp (2 * β) ^ 4 + 1) / (exp (2 * β) * (exp (2 * β) ^ 2 + 1)) := by
  have ht := exp_pos (2 * β)
  rw [cosh_eq, cosh_eq, exp_neg, exp_neg, show 4 * β = 2 * β + 2 * β by ring, exp_add]
  field_simp

theorem ratio_one_le (β : ℝ) : 1 ≤ cosh (4 * β) / cosh (2 * β) := by
  rw [cosh_ratio]
  generalize ht : exp (2 * β) = t
  have ht' : 0 < t := ht ▸ exp_pos _
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ t ^ 2 + t + 1 by positivity)]

private theorem compare_aligned (t u w : ℝ) (ht : 1 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : u ≤ t ^ 2 * w) (hwu : w ≤ t ^ 2 * u) :
    t * u + t⁻¹ * w ≤ (t ^ 4 + 1) / (t * (t ^ 2 + 1)) * (u + w) ∧
    u + w ≤ (t ^ 4 + 1) / (t * (t ^ 2 + 1)) * (t * u + t⁻¹ * w) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 ≤ t ^ 2 - 1 := by nlinarith
  constructor
  · field_simp
    linarith only [mul_nonneg ht1 (sub_nonneg.mpr huw)]
  · calc
      _ ≤ (t ^ 2 + 1) / (2 * t) * (t * u + t⁻¹ * w) := by
        field_simp
        linarith only [mul_nonneg ht1 (sub_nonneg.mpr hwu)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        field_simp
        linarith only [sq_nonneg (t ^ 2 - 1)]

private def factor (β : ℝ) (a b s : Bool) : ℝ := edgeWeight β s a * edgeWeight β s b

private theorem aligned (β : ℝ) (a : Bool) :
    factor β a a a = exp (2 * β) ∧ factor β a a (!a) = (exp (2 * β))⁻¹ := by
  cases a <;> constructor <;>
    norm_num [factor, edgeWeight, spin, Tilt.sign, ← exp_neg, ← exp_add] <;> ring_nf

private theorem unaligned (β : ℝ) (a b s : Bool) (hne : a ≠ b) : factor β a b s = 1 := by
  cases a <;> cases b <;> cases s <;>
    norm_num [factor, edgeWeight, spin, Tilt.sign, ← exp_add] at *

private theorem factor_bound (β : ℝ) (hβ : 0 ≤ β) (a b c : Bool)
    (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : u ≤ exp (2 * β) ^ 2 * w) (hwu : w ≤ exp (2 * β) ^ 2 * u) :
    factor β a b a * u + factor β a b (!a) * w ≤
      cosh (4 * β) / cosh (2 * β) * (factor β a c a * u + factor β a c (!a) * w) := by
  have h := compare_aligned _ u w (one_le_exp_iff.mpr (by positivity)) hu hw huw hwu
  rw [← cosh_ratio] at h
  have same (z : ℝ) (hz : 0 ≤ z) := le_mul_of_one_le_left hz (ratio_one_le β)
  by_cases hb : a = b <;> by_cases hc : a = c
  · rw [← hb, ← hc, (aligned β a).1, (aligned β a).2]
    exact same _ (by positivity)
  · rw [← hb, (aligned β a).1, (aligned β a).2, unaligned β a c a hc,
      unaligned β a c (!a) hc, one_mul, one_mul]
    exact h.1
  · rw [← hc, (aligned β a).1, (aligned β a).2, unaligned β a b a hb,
      unaligned β a b (!a) hb, one_mul, one_mul]
    exact h.2
  · rw [unaligned β a b a hb, unaligned β a b (!a) hb, unaligned β a c a hc,
      unaligned β a c (!a) hc]
    exact same _ (by positivity)

private theorem factor_open (β : ℝ) (hβ : 0 ≤ β) (a : Bool)
    (u w : ℝ) (hwu : w ≤ exp (2 * β) ^ 2 * u) :
    (1 - exp (-4 * β)) / 2 * (factor β a a a * u + factor β a a (!a) * w) ≤
      factor β a a a * u * blue β a a a + factor β a a (!a) * w * blue β (!a) a a := by
  have h : (exp (2 * β))⁻¹ * w ≤ exp (2 * β) * u := by
    rw [inv_mul_le_iff₀ (exp_pos _), ← mul_assoc, ← sq]
    exact hwu
  have hp : 0 ≤ 1 - exp (-4 * β) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hn : a ≠ (!a) := by cases a <;> decide
  simp only [(aligned β a).1, (aligned β a).2, blue, hn, and_self, ite_true, ite_false, mul_zero,
    add_zero]
  linarith only [mul_le_mul_of_nonneg_left h hp]

private theorem sum_pair_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (s : Bool)
    (f g : (ι → Bool) → ℝ)
    (h : ∀ x, f (Function.update x i s) + f (Function.update x i (!s)) ≤
      g (Function.update x i s) + g (Function.update x i (!s))) :
    ∑ x, f x ≤ ∑ x, g x := by
  let flip (x : ι → Bool) := Function.update x i (!(x i))
  have hinv : Function.Involutive flip := by
    intro x
    simp [flip]
  have swap (u : (ι → Bool) → ℝ) (x : ι → Bool) :
      u (Function.update x i s) + u (Function.update x i (!s)) = u x + u (flip x) := by
    by_cases hx : s = x i
    · simp [hx, flip]
    · have hx' : s = !(x i) := by cases s <;> cases hxi : x i <;> simp_all
      simp [hx', flip, add_comm]
  have aux : ∑ x, (f x + f (flip x)) ≤ ∑ x, (g x + g (flip x)) := by
    apply sum_le_sum
    intro x _
    rw [← swap, ← swap]
    exact h x
  have hs (u : (ι → Bool) → ℝ) : ∑ x, u (flip x) = ∑ x, u x :=
    Equiv.sum_comp (hinv.toPerm flip) u
  rw [sum_add_distrib, sum_add_distrib, hs, hs] at aux
  linarith

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Network V E) (β : ℝ)

/-- During interpolation, endpoint products need not arise from actual spins. -/
private def hybrid (a b : E → Bool) (H : (E → Bool) → ℝ) (η : E → Bool) : ℝ :=
  (∏ i, factor β (a i) (b i) (η i)) / partitionSum G β η ^ 2 * H η

private def vertexProducts (σ : V → Bool) (e : E) := σ (G.src e) ^^ σ (G.dst e)

omit [DecidableEq E] in
private theorem hybrid_eq (σ τ : V → Bool) (H : (E → Bool) → ℝ) (η : E → Bool) :
    hybrid G β (vertexProducts G σ) (vertexProducts G τ) H η =
      pairMass G β η σ τ * H η := by
  simp only [hybrid, factor, prod_mul_distrib, vertexProducts, pairMass, boltzmann]

private def residual (e : E) (a b : E → Bool) (H : (E → Bool) → ℝ) (η : E → Bool)
    (s : Bool) : ℝ :=
  (∏ i ∈ univ.erase e, factor β (a i) (b i) (η i)) * H η /
    partitionSum G β (Function.update η e s) ^ 2

private theorem residual_nonneg (e : E) (a b : E → Bool) (H : (E → Bool) → ℝ)
    (hH : ∀ η, 0 ≤ H η) (η : E → Bool) (s : Bool) :
    0 ≤ residual G β e a b H η s :=
  div_nonneg (mul_nonneg (prod_nonneg fun _ _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le)
    (hH _)) (sq_nonneg _)

private theorem hybrid_factor (e : E) (a b c : E → Bool) (H : (E → Bool) → ℝ)
    (hbc : ∀ i, i ≠ e → b i = c i)
    (hH : ∀ η η', (∀ i, i ≠ e → η i = η' i) → H η = H η') (η : E → Bool) (s : Bool) :
    hybrid G β a c H (Function.update η e s) =
      factor β (a e) (c e) s * residual G β e a b H η s := by
  have hp : (∏ i ∈ univ.erase e, factor β (a i) (c i) (Function.update η e s i)) =
      ∏ i ∈ univ.erase e, factor β (a i) (b i) (η i) := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hne := (mem_erase.mp hi).1
    rw [hbc i hne, Function.update_of_ne hne]
  rw [hybrid, ← mul_prod_erase _ _ (mem_univ e), Function.update_self, hp, hH _ η
    (fun _ h ↦ Function.update_of_ne h _ _), residual]
  ring

private theorem residual_le (hβ : 0 ≤ β) (e : E) (a b : E → Bool) (H : (E → Bool) → ℝ)
    (hH : ∀ η, 0 ≤ H η) (η : E → Bool) (s t : Bool) :
    residual G β e a b H η s ≤ exp (2 * β) ^ 2 * residual G β e a b H η t := by
  have hZ := partitionSum_le_of_eq_off G β hβ {e} (Function.update η e t)
    (Function.update η e s) (by
      intro i hi
      simp only [mem_singleton] at hi
      rw [Function.update_of_ne hi, Function.update_of_ne hi])
  rw [card_singleton, Nat.cast_one, mul_one] at hZ
  have hsq := pow_le_pow_left₀ (partitionSum_pos G β _).le hZ 2
  rw [mul_pow] at hsq
  rw [residual, residual, ← mul_div_assoc, div_le_div_iff₀
    (pow_pos (partitionSum_pos G β _) _) (pow_pos (partitionSum_pos G β _) _), mul_comm
    (exp _ ^ 2), mul_assoc _ (exp _ ^ 2)]
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg
    (prod_nonneg fun _ _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le) (hH η))

private theorem single_edge_le (hβ : 0 ≤ β) (e : E) (a b c : E → Bool)
    (H : (E → Bool) → ℝ) (hH : ∀ η, 0 ≤ H η) (hbc : ∀ i, i ≠ e → b i = c i)
    (ho : ∀ η η', (∀ i, i ≠ e → η i = η' i) → H η = H η') :
    ∑ η, hybrid G β a b H η ≤ cosh (4 * β) / cosh (2 * β) * ∑ η, hybrid G β a c H η := by
  rw [mul_sum]
  apply sum_pair_le e (a e)
  intro η
  rw [hybrid_factor G β e a b b H (fun _ _ ↦ rfl) ho,
    hybrid_factor G β e a b b H (fun _ _ ↦ rfl) ho,
    hybrid_factor G β e a b c H hbc ho, hybrid_factor G β e a b c H hbc ho, ← mul_add]
  exact factor_bound β hβ _ _ _ _ _ (residual_nonneg G β _ _ _ H hH _ _)
    (residual_nonneg G β _ _ _ H hH _ _) (residual_le G β hβ _ _ _ H hH _ _ _)
    (residual_le G β hβ _ _ _ H hH _ _ _)

private theorem hybrid_le (hβ : 0 ≤ β) (S : Finset E) (a b c : E → Bool)
    (H : (E → Bool) → ℝ) (hH : ∀ η, 0 ≤ H η) (hbc : ∀ i, i ∉ S → b i = c i)
    (ho : ∀ η η', (∀ i, i ∉ S → η i = η' i) → H η = H η') :
    ∑ η, hybrid G β a b H η ≤
      (cosh (4 * β) / cosh (2 * β)) ^ S.card * ∑ η, hybrid G β a c H η := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    have hb : b = c := funext fun i ↦ hbc i (notMem_empty _)
    simp [hb]
  | @insert e S he ih =>
    let d := Function.update b e (c e)
    have hbd : ∀ i, i ≠ e → b i = d i := fun _ h ↦ (Function.update_of_ne h _ _).symm
    have hdc : ∀ i, i ∉ S → d i = c i := by
      intro i hi
      by_cases h : i = e
      · simp [h, d]
      rw [← hbd i h]
      exact hbc i (by simp [h, hi])
    have h1 := single_edge_le G β hβ e a b d H hH hbd
      (fun η η' h ↦ ho η η' fun i hi ↦ h i (fun h' ↦ hi (mem_insert.mpr (.inl h'))))
    have h2 := ih d hdc
      (fun η η' h ↦ ho η η' fun i hi ↦ h i (fun h' ↦ hi (mem_insert_of_mem h')))
    rw [card_insert_of_notMem he, pow_succ', mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans (ratio_one_le β)))

private theorem single_edge_open (hβ : 0 ≤ β) (e : E) (a b : E → Bool)
    (H : (E → Bool) → ℝ) (hH : ∀ η, 0 ≤ H η) (he : a e = b e)
    (ho : ∀ η η', (∀ i, i ≠ e → η i = η' i) → H η = H η') :
    (1 - exp (-4 * β)) / 2 * ∑ η, hybrid G β a b H η ≤
      ∑ η, hybrid G β a b H η * blue β (η e) (a e) (b e) := by
  rw [mul_sum]
  apply sum_pair_le e (a e)
  intro η
  simp only [hybrid_factor G β e a b b H (fun _ _ ↦ rfl) ho, Function.update_self, ← he]
  rw [← mul_add]
  exact factor_open β hβ _ _ _ (residual_le G β hβ _ _ _ H hH _ _ _)

private theorem split_scalar {L R x x' y y' : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hy : 0 ≤ y') (hx : x' ≤ R * x) (hxy : L * x ≤ y) :
    L / (1 + R) * x + L / (1 + R) * x' ≤ y + y' := by
  rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    L * (x + x') ≤ L * (x + R * x) := mul_le_mul_of_nonneg_left (by gcongr) hL
    _ = L * x * (1 + R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hxy.trans (le_add_of_nonneg_right hy)) (by positivity)

private theorem split_floor (hβ : 0 ≤ β) (v : V)
    (F : (V → Bool) → (V → Bool) → (E → Bool) → ℝ) (hF : ∀ σ τ η, 0 ≤ F σ τ η)
    (ho : ∀ σ τ τ' η η', (∀ x, x ≠ v → τ x = τ' x) →
      (∀ a, G.src a ≠ v → G.dst a ≠ v → η a = η' a) → F σ τ η = F σ τ' η')
    (L : ℝ) (hL : 0 ≤ L) (P : (V → Bool) → (V → Bool) → Prop)
    (Y : (V → Bool) → (V → Bool) → ℝ) (hY : ∀ σ τ, 0 ≤ Y σ τ)
    (hcover : ∀ σ τ, P σ (Function.update τ v false) ∨ P σ (Function.update τ v true))
    (hgood : ∀ σ τ, P σ τ → L * (∑ η, pairMass G β η σ τ * F σ τ η) ≤ Y σ τ) :
    L / (1 + (cosh (4 * β) / cosh (2 * β)) ^
      (univ.filter fun a ↦ G.src a = v ∨ G.dst a = v).card) *
      (∑ σ, ∑ τ, ∑ η, pairMass G β η σ τ * F σ τ η) ≤ ∑ σ, ∑ τ, Y σ τ := by
  rw [mul_sum]
  refine sum_le_sum fun σ _ ↦ ?_
  let S := univ.filter fun a ↦ G.src a = v ∨ G.dst a = v
  have outside (i : E) : i ∉ S ↔ G.src i ≠ v ∧ G.dst i ≠ v := by simp [S]
  let R := (cosh (4 * β) / cosh (2 * β)) ^ S.card
  have hR : 0 ≤ R := pow_nonneg (zero_le_one.trans (ratio_one_le β)) _
  have compare (τ τ' : V → Bool) (ht : ∀ x, x ≠ v → τ x = τ' x) :
      ∑ η, pairMass G β η σ τ * F σ τ η ≤ R * ∑ η, pairMass G β η σ τ' * F σ τ' η := by
    have h := hybrid_le G β hβ S (vertexProducts G σ) (vertexProducts G τ) (vertexProducts G τ')
      (F σ τ) (hF σ τ) (by
        intro i hi
        obtain ⟨hs, hd⟩ := (outside i).mp hi
        rw [vertexProducts, vertexProducts, ht _ hs, ht _ hd])
      (fun η η' h ↦ ho σ τ τ η η' (fun _ _ ↦ rfl)
        fun i hs hd ↦ h i ((outside i).mpr ⟨hs, hd⟩))
    simp only [hybrid_eq] at h
    have hf : F σ τ = F σ τ' :=
      funext fun η ↦ ho σ τ τ' η η ht (fun _ _ _ ↦ rfl)
    convert h using 1
    rw [hf]
  rw [mul_sum]
  apply sum_pair_le v false
  intro τ
  have hcmp (s t : Bool) := compare (Function.update τ v s) (Function.update τ v t)
    (by intro x hx; simp [hx])
  rcases hcover σ τ with h | h
  · exact split_scalar hL hR (hY _ _) (hcmp true false) (hgood _ _ h)
  rw [add_comm, add_comm (Y _ _)]
  exact split_scalar hL hR (hY _ _) (hcmp false true) (hgood _ _ h)

end BlueFloor

open BlueFloor

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Network V E) (β : ℝ) (hβ : 0 ≤ β) (v : V)
  (s : Bool) (e : E) (hne : G.src e ≠ G.dst e) (he : G.src e = v ∨ G.dst e = v)
  (F : (V → Bool) → (V → Bool) → (E → Bool) → ℝ) (hF : ∀ σ τ η, 0 ≤ F σ τ η)
  (ho : ∀ σ τ τ' η η', (∀ x, x ≠ v → τ x = τ' x) →
    (∀ a, G.src a ≠ v → G.dst a ≠ v → η a = η' a) → F σ τ η = F σ τ' η')

include hβ hF ho

/-- The overlap at a fresh vertex has either specified sign with probability
at least the stated floor, even with a test revealing the first replica. -/
theorem pairMass_label_floor :
    1 / (1 + (cosh (4 * β) / cosh (2 * β)) ^
      (univ.filter fun a ↦ G.src a = v ∨ G.dst a = v).card) *
      (∑ σ, ∑ τ, ∑ η, pairMass G β η σ τ * F σ τ η) ≤
    ∑ σ, ∑ τ, ∑ η, if (σ v ^^ τ v) = s then pairMass G β η σ τ * F σ τ η else 0 := by
  apply split_floor G β hβ v F hF ho 1 zero_le_one (fun σ τ ↦ (σ v ^^ τ v) = s)
  · intro σ τ
    apply sum_nonneg
    intro η _
    split
    · exact mul_nonneg (pairMass_nonneg G β _ _ _) (hF _ _ _)
    · exact le_rfl
  · intro σ τ
    simp only [Function.update_self]
    cases σ v <;> cases s <;> decide
  · intro σ τ h
    simp only [h, ite_true, one_mul, le_refl]

include hne he in
/-- A tested edge into a fresh vertex opens with probability at least the
product of the label floor and the conditional bond floor. -/
theorem pairMass_open_floor :
    (1 - exp (-4 * β)) / 2 / (1 + (cosh (4 * β) / cosh (2 * β)) ^
      (univ.filter fun a ↦ G.src a = v ∨ G.dst a = v).card) *
      (∑ σ, ∑ τ, ∑ η, pairMass G β η σ τ * F σ τ η) ≤
    ∑ σ, ∑ τ, ∑ η, pairMass G β η σ τ * F σ τ η * openProb G (fun _ ↦ β) η σ τ e := by
  have hp : 0 ≤ 1 - exp (-4 * β) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  apply split_floor G β hβ v F hF ho _ (by positivity)
    (fun σ τ ↦ vertexProducts G σ e = vertexProducts G τ e)
  · intro σ τ
    exact sum_nonneg fun η _ ↦ mul_nonneg (mul_nonneg (pairMass_nonneg G β _ _ _) (hF _ _ _))
      (blue_range hβ _ _ _).1
  · intro σ τ
    rcases he with hs | hd
    · have hd : G.dst e ≠ v := hs ▸ Ne.symm hne
      simp only [vertexProducts, hs, Function.update_self, Function.update_of_ne hd]
      cases σ v <;> cases σ (G.dst e) <;> cases τ (G.dst e) <;> decide
    · have hs : G.src e ≠ v := hd ▸ hne
      simp only [vertexProducts, hd, Function.update_self, Function.update_of_ne hs]
      cases σ v <;> cases σ (G.src e) <;> cases τ (G.src e) <;> decide
  · intro σ τ h
    have htest : ∀ η η', (∀ i, i ≠ e → η i = η' i) → F σ τ η = F σ τ η' := by
      intro η η' ha
      refine ho σ τ τ η η' (fun _ _ ↦ rfl) fun i hs hd ↦ ha i ?_
      rintro rfl
      exact he.elim hs hd
    have hcmp := single_edge_open G β hβ e _ _ (F σ τ) (hF _ _) h htest
    simp only [hybrid_eq] at hcmp
    exact hcmp

end StatMech.CMR
