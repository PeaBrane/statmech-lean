module

public import StatMech.RandomCurrent.Box
public import StatMech.RandomCurrent.Energy
public import StatMech.RandomCurrent.FarPair
public import StatMech.RandomCurrent.Segment

/-! Walks in a translated cubic box. Moving a coordinate toward its target reduces
the lattice distance at each step. Thus two sites in the translated cube can be
compared at a cost depending only on the smaller side length. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.RandomCurrent.Box

variable {k n : ℕ} {β : ℝ} {u : Vertex k → Vertex n} {v : Fin 3 → ℕ}
  {W : Finset (Edge n ⊕ Vertex n)}

private def lengthBound (a b : Vertex k) : ℕ :=
  ∑ i, ((a i).val - (b i).val + ((b i).val - (a i).val))

private theorem lengthBound_le (a b : Vertex k) : lengthBound a b ≤ 3 * k := by
  calc
    _ ≤ ∑ _ : Fin 3, k := sum_le_sum fun i _ ↦ by omega
    _ = 3 * k := by simp

private theorem shift_step (hu : ∀ x i, (u x i).val = v i + (x i).val)
    {x y : Vertex k} {i : Fin 3} (hi : (y i).val = (x i).val + 1)
    (he : ∀ j, j ≠ i → y j = x j) : step i (u x) = u y := by
  funext j
  apply Fin.ext
  by_cases hj : j = i
  · subst j
    have h : (u y i).val = (u x i).val + 1 := by rw [hu, hu, hi, add_assoc]
    rw [step_of_lt (show (u x i).val + 1 < n by rw [← h]; exact (u y i).isLt), h]
  · rw [step_of_ne _ hj, hu, hu, he j hj]

private theorem closer (hu : ∀ x i, (u x i).val = v i + (x i).val)
    (hW : ∀ i x, Sum.inl (i, u x) ∈ W) {a b : Vertex k} (hab : a ≠ b) :
    ∃ c, lengthBound c b < lengthBound a b ∧ ∃ e ∈ W,
      (fullGraph n).src e = some (u a) ∧ (fullGraph n).dst e = some (u c) ∨
      (fullGraph n).src e = some (u c) ∧ (fullGraph n).dst e = some (u a) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  obtain ⟨w, hw, hlt⟩ : ∃ w : Fin k,
      (w.val = (a i).val + 1 ∨ (a i).val = w.val + 1) ∧
      w.val - (b i).val + ((b i).val - w.val) <
        (a i).val - (b i).val + ((b i).val - (a i).val) := by
    by_cases h : a i < b i
    · exact ⟨⟨(a i).val + 1, by omega⟩, Or.inl rfl, by simp only; omega⟩
    · exact ⟨⟨(a i).val - 1, by omega⟩, Or.inr (by simp only; omega), by simp only; omega⟩
  let c := Function.update a i w
  have hci : c i = w := Function.update_self ..
  have hc : ∀ j, j ≠ i → c j = a j := fun _ hj ↦ Function.update_of_ne hj _ _
  refine ⟨c, ?_, ?_⟩
  · apply sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j
        rw [hci]
        exact hlt.le
      · rw [hc j hj]
    · exact ⟨i, mem_univ _, by rw [hci]; exact hlt⟩
  · rcases hw with h | h
    · refine ⟨_, hW i a, Or.inl ⟨rfl, ?_⟩⟩
      exact congrArg some (shift_step hu (x := a) (y := c) (i := i) (by rw [hci, h]) hc)
    · refine ⟨_, hW i c, Or.inr ⟨rfl, ?_⟩⟩
      exact congrArg some (shift_step hu (x := c) (y := a) (i := i) (by rw [hci, h])
        (fun j hj ↦ (hc j hj).symm))

/-- A walk of at most `3 * k` steps between any two sites in the shifted cube.
Only the edges with initial vertices in this cube need to be available. -/
theorem exists_shift_walk (hu : ∀ x i, (u x i).val = v i + (x i).val)
    (hW : ∀ i x, Sum.inl (i, u x) ∈ W) (a b : Vertex k) :
    ∃ l ≤ 3 * k, ∃ p : ℕ → Option (Vertex n), p 0 = some (u a) ∧ p l = some (u b) ∧
      ∀ j, j < l → ∃ e ∈ W,
        (fullGraph n).src e = p j ∧ (fullGraph n).dst e = p (j + 1) ∨
        (fullGraph n).src e = p (j + 1) ∧ (fullGraph n).dst e = p j := by
  suffices ∃ l ≤ lengthBound a b, ∃ p : ℕ → Option (Vertex n),
      p 0 = some (u a) ∧ p l = some (u b) ∧ ∀ j, j < l → ∃ e ∈ W,
        (fullGraph n).src e = p j ∧ (fullGraph n).dst e = p (j + 1) ∨
        (fullGraph n).src e = p (j + 1) ∧ (fullGraph n).dst e = p j by
    obtain ⟨l, hl, hp⟩ := this
    exact ⟨l, hl.trans (lengthBound_le a b), hp⟩
  induction hd : lengthBound a b using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    by_cases hab : a = b
    · subst a
      exact ⟨0, Nat.zero_le _, fun _ ↦ some (u b), rfl, rfl, fun j hj ↦ by omega⟩
    obtain ⟨c, hlt, hstep⟩ := closer hu hW hab
    obtain ⟨l, hl, p, hp, hb, hw⟩ := ih _ (hlt.trans_eq hd) c rfl
    let q : ℕ → Option (Vertex n) := fun j ↦ Nat.casesOn j (some (u a)) p
    refine ⟨l + 1, by omega, q, rfl, hb, ?_⟩
    rintro (_ | j) hj
    · rw [← hp] at hstep
      exact hstep
    · exact hw j (Nat.lt_of_succ_lt_succ hj)

private theorem shift_tanh_pos (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

/-- The two-cluster event in a shifted cube is controlled by the sum of its edge events. -/
theorem split_on_shift_le (hβ : 0 < β) (hu : ∀ x i, (u x i).val = v i + (x i).val)
    (hW : ∀ i x, Sum.inl (i, u x) ∈ W) (a b : Vertex k) :
    splitProb (fullGraph n) (fullCoupling n β) (interior n) none (some (u a)) (some (u b)) ≤
      (1 + 1 / Real.tanh β ^ 2) ^ (3 * k + 1) *
        ∑ e ∈ W, splitProb (fullGraph n) (fullCoupling n β) (interior n) none
          ((fullGraph n).src e) ((fullGraph n).dst e) := by
  have hJ := fullCoupling_nonneg (n := n) hβ.le
  have hpt : 0 < Real.tanh β ^ 2 := pow_pos (shift_tanh_pos hβ) 2
  have hc := one_div_nonneg.mpr hpt.le
  have hh : ∀ i x, Sum.inl (i, u x) ∈ W ∩ interior n :=
    fun i x ↦ mem_inter.mpr ⟨hW i x, inl_mem_interior _⟩
  obtain ⟨l, hl, p, ha, hb, hw⟩ := exists_shift_walk hu hh a b
  have cost : ∀ e ∈ W ∩ interior n,
      1 ≤ 1 / Real.tanh β ^ 2 * Real.tanh (fullCoupling n β e) ^ 2 := by
    intro e he
    rw [fullCoupling_interior β (mem_inter.mp he).2, one_div_mul_cancel hpt.ne']
  have h := splitProb_walk_le (fullGraph n) hJ none (inter_subset_right (s₁ := W)) p
    (fun j hj ↦ hw j (Nat.lt_of_succ_lt_succ hj)) hc cost (Nat.zero_le l) (Nat.lt_succ_self l)
  rw [ha, hb] at h
  have ht : 1 ≤ 1 + 1 / Real.tanh β ^ 2 := le_add_of_nonneg_right hc
  refine h.trans (mul_le_mul (pow_le_pow_right₀ ht (Nat.succ_le_succ hl)) ?_ ?_
    (pow_nonneg (zero_le_one.trans ht) _))
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ ↦
      splitProb_nonneg _ hJ _ _ _ _
  · exact sum_nonneg fun _ _ ↦ splitProb_nonneg _ hJ _ _ _ _

/-- A switching set joining a pair in the translated cube uses at most `3 * k` edges. -/
theorem exists_shift_path_card (hu : ∀ x i, (u x i).val = v i + (x i).val)
    (hW : ∀ i x, Sum.inl (i, u x) ∈ W) (a b : Vertex k) :
    ∃ S ⊆ W, S.card ≤ 3 * k ∧
      (∑ f ∈ S, pair ((fullGraph n).src f) ((fullGraph n).dst f)) =
        pair (some (u a)) (some (u b)) := by
  obtain ⟨l, hl, p, ha, hb, hw⟩ := exists_shift_walk hu hW a b
  obtain ⟨A, hA, hc, h⟩ := exists_segment_bonds (fullGraph n) p (F := W) (Nat.zero_le l)
    (fun j _ hj ↦ by
      obtain ⟨e, he, hor⟩ := hw j hj
      exact ⟨e, he, hor.imp_right And.symm⟩)
  rw [ha, hb] at h
  obtain ⟨S, hS, hp⟩ := exists_pair_sum_of_linked (fullGraph n) h
  exact ⟨S, hS.trans hA, (card_le_card hS).trans (by omega), hp⟩

/-- Comparison of the plus-free correlation gap at two sites in a translated cube
with the probability of a connection to the ghost from the first site. -/
theorem gap_on_shift_le (hβ : 0 < β) (hu : ∀ x i, (u x i).val = v i + (x i).val)
    (a b : Vertex k) :
    Real.tanh β ^ (3 * k) * (plus β (u a) (u b) - free β (u a) (u b)) ≤
      ghostProb (fullGraph n) (fullCoupling n β) (interior n) none (some (u a)) := by
  have hJ := fullCoupling_nonneg (n := n) hβ.le
  have hδ : ∀ f, f ∉ interior n → (fullGraph n).src f = none ∨ (fullGraph n).dst f = none := by
    rintro (e | x) he
    · exact False.elim (he (inl_mem_interior e))
    · exact Or.inr rfl
  obtain ⟨l, hl, p, ha, hb, hw⟩ := exists_shift_walk hu (fun i x ↦ inl_mem_interior (i, u x)) a b
  obtain ⟨S, hS, hp, ht⟩ := exists_segment_path (fullGraph n) p (J := fullCoupling n β)
    (Subset.refl (interior n)) (shift_tanh_pos hβ) (Real.tanh_lt_one β).le
    (fun e he ↦ by rw [fullCoupling_interior β he]) (Nat.zero_le l) (show l - 0 ≤ 3 * k by omega)
    (fun j _ hj ↦ by
      obtain ⟨e, he, hor⟩ := hw j hj
      exact ⟨e, he, hor.imp_right And.symm⟩)
  rw [ha, hb] at hp
  rw [← corr_mask_eq_free, plus]
  exact (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (corr_mono_mask _ hJ _ _))).trans
    (path_mul_corr_gap_le _ none hJ hδ hS hp)

end StatMech.RandomCurrent.Box
