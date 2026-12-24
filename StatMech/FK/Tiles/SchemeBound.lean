module

public import StatMech.FK.Tiles.Totals

/-!
# The value of a scheme of reflections and extractions

* `Diagram.Uniform`: the terms of a combination are regular, with coefficients at most `1`, and have
  the same sums over marks and distant points, here and in the mirror image.
* `Diagram.Uniform.cut`, `Diagram.Uniform.extract`: a step of a scheme keeps this property.
* `Diagram.Scheme.norm_value_le`: the value of a combination, from bounds for the leaves of its
  scheme. The costs of the marks are averaged over a diagram and its mirror image, as in Steps 2 and
  6 of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).

Nothing here proves the loop theorem of the preprint.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {lam : ℝ} {r : ℕ} {axis : Bool} {k : ZMod M} {g h g₀ : ℝ → ℝ} {N A B : Comb M}
  {u u' : ℝ}

/-- The terms are regular, with coefficients at most `1`, and have the same sums. -/
def Uniform (lam : ℝ) (r : ℕ) (g h : ℝ → ℝ) (N : Comb M) (u u' : ℝ) : Prop :=
  ∀ p ∈ N, (p.2.Regular r ∧ ‖p.1‖ ≤ 1) ∧ p.2.total lam g h = u ∧
    p.2.total lam (fun x ↦ g (-x)) (fun x ↦ h (-x)) = u'

/-! ### A cut -/

omit [NeZero M] in
theorem mem_join_iff {p : ℂ × Diagram M} : p ∈ A.join axis k B ↔
    ∃ a ∈ A, ∃ b ∈ B, p = (a.1 * b.1, join axis k a.2 b.2) := by
  simp only [Comb.join, List.mem_map, List.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, a', b, b', ⟨ha, hb⟩, rfl⟩
    exact ⟨a, a', ha, b, b', hb, rfl⟩
  · rintro ⟨a, a', ha, b, b', hb, rfl⟩
    exact ⟨a, a', b, b', ⟨ha, hb⟩, rfl⟩

omit [NeZero M] in
theorem mem_reflect_iff {p : ℂ × Diagram M} : p ∈ A.reflect axis k ↔
    ∃ a ∈ A, p = (starRingEnd ℂ a.1, a.2.reflect axis k) := by
  simp only [Comb.reflect, List.mem_map, eq_comm]

omit [NeZero M] in
theorem join_join_left (A B C : Diagram M) :
    join axis k (join axis k A B) C = join axis k A C := by
  simp only [join]
  congr 1 <;> funext f <;> split_ifs <;> rfl

omit [NeZero M] in
theorem join_join_right (A B C : Diagram M) :
    join axis k A (join axis k B C) = join axis k A C := by
  simp only [join]
  congr 1 <;> funext f <;> split_ifs <;> rfl

theorem join_reflect_congr (heven : Even M) (A B C : Diagram M) :
    join axis k A ((join axis k B C).reflect axis k) = join axis k A (B.reflect axis k) ∧
      join axis k ((join axis k B C).reflect axis k) A = join axis k (C.reflect axis k) A := by
  have half : ∀ f : Flag M, Half axis k (mirror axis k f).1 ↔ ¬Half axis k f.1 := fun f ↦ by
    rw [mirror_eq]; exact half_mirrorTile heven ..
  constructor <;> simp only [join, reflect, half] <;> congr 1 <;> funext f <;>
    by_cases hf : Half axis k f.1 <;> simp [hf]

omit [NeZero M] in
theorem Agree.join_left {A A' : Diagram M} (h : A.Agree r axis k A') (B : Diagram M) :
    (join axis k A B).Agree r axis k (join axis k A' B) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by simp only [join, h₁], by simp only [join, h₂], by simp only [join, h₃], ?_⟩
  intro f g hg hn
  simp only [join, h₄ f g hg hn]

omit [NeZero M] in
theorem Agree.join_right {B B' : Diagram M} (h : B.Agree r axis k B') (A : Diagram M) :
    (join axis k A B).Agree r axis k (join axis k A B') := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by simp only [join, h₁], by simp only [join, h₂], by simp only [join, h₃], ?_⟩
  intro f g hg hn
  simp only [join, h₄ f g hg hn]

/-- **A cut** gives two combinations with the same sums in all terms, and mirror images do not
change them. -/
theorem Uniform.cut (hU : Uniform lam r g h N u u') (hN : N.Perm (A.join axis k B)) (hne : N ≠ [])
    (hk : ∀ p ∈ N ++ A ++ B, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p.2.Agree r axis k q.2)
    (hB : ∀ p ∈ B, ∀ q ∈ B, p.2.Agree r axis k q.2) : ∃ u₁ u₂, u₁ + u₂ = u + u' ∧
      Uniform lam r g h (A.join axis k (A.reflect axis k)) u₁ u₁ ∧
      Uniform lam r g h ((B.reflect axis k).join axis k B) u₂ u₂ := by
  have mem : ∀ a ∈ A, ∀ b ∈ B, (a.1 * b.1, join axis k a.2 b.2) ∈ N := fun a ha b hb ↦
    hN.mem_iff.2 (mem_join_iff.2 ⟨a, ha, b, hb, rfl⟩)
  have cl : ∀ p, p ∈ N ∨ p ∈ A ∨ p ∈ B → p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1 := fun p hp ↦
    hk p (by simpa only [List.mem_append, or_assoc] using hp)
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil N hne
  obtain ⟨a₀, ha₀, b₀, hb₀, -⟩ := mem_join_iff.1 (hN.mem_iff.1 hp₀)
  have hr := (hU _ hp₀).1.1.pos
  have heven := (hU _ hp₀).1.1.even
  -- The two halves of a term.
  have left : ∀ a ∈ A, ∀ b ∈ B, ∀ g h : ℝ → ℝ, (join axis k a.2 b.2).halfTotal lam axis k g h True =
      a.2.halfTotal lam axis k g h True := fun a ha b hb g h ↦
    halfTotal_congr hr (cl a (.inr (.inl ha))).1.apart
      (fun f hf ↦ same_join_left _ _ f (hf.2 trivial))
      fun v hv ↦ (cl _ (.inl (mem a ha b hb))).1.apart.charge_eq_zero hr hv
  have right : ∀ a ∈ A, ∀ b ∈ B, ∀ g h : ℝ → ℝ,
      (join axis k a.2 b.2).halfTotal lam axis k g h False =
        b.2.halfTotal lam axis k g h False := fun a ha b hb g h ↦
    halfTotal_congr hr (cl b (.inr (.inr hb))).1.apart
      (fun f hf ↦ same_join_right _ _ f hf.1)
      fun v hv ↦ (cl _ (.inl (mem a ha b hb))).1.apart.charge_eq_zero hr hv
  set x : ℂ × Diagram M → ℝ := fun a ↦ a.2.halfTotal lam axis k g h True with hx
  set x' : ℂ × Diagram M → ℝ := fun a ↦
    a.2.halfTotal lam axis k (fun x ↦ g (-x)) (fun x ↦ h (-x)) True with hx'
  set y : ℂ × Diagram M → ℝ := fun a ↦ a.2.halfTotal lam axis k g h False with hy
  set y' : ℂ × Diagram M → ℝ := fun a ↦
    a.2.halfTotal lam axis k (fun x ↦ g (-x)) (fun x ↦ h (-x)) False with hy'
  have s₁ : ∀ a ∈ A, ∀ b ∈ B, x a + y b = u := fun a ha b hb ↦ by
    rw [← (hU _ (mem a ha b hb)).2.1, total_eq_add axis k, left a ha b hb, right a ha b hb]
  have s₂ : ∀ a ∈ A, ∀ b ∈ B, x' a + y' b = u' := fun a ha b hb ↦ by
    rw [← (hU _ (mem a ha b hb)).2.2, total_eq_add axis k, left a ha b hb, right a ha b hb]
  have coef : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a * b‖ ≤ 1 := fun a b ha hb ↦ by
    rw [norm_mul]; exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨x a₀ + x' a₀, y b₀ + y' b₀, by linarith [s₁ a₀ ha₀ b₀ hb₀, s₂ a₀ ha₀ b₀ hb₀], ?_, ?_⟩
  · intro p hp
    obtain ⟨a₁, h₁, q, hq, rfl⟩ := mem_join_iff.1 hp
    obtain ⟨a₂, h₂, rfl⟩ := mem_reflect_iff.1 hq
    have m₁ := mem a₁ h₁ b₀ hb₀
    have m₂ := mem a₂ h₂ b₀ hb₀
    have ag := (hA a₁ h₁ a₂ h₂).join_left b₀.2
    have e : join axis k a₁.2 (a₂.2.reflect axis k) = join axis k (join axis k a₁.2 b₀.2)
        ((join axis k a₂.2 b₀.2).reflect axis k) := by
      rw [join_join_left, (join_reflect_congr heven _ _ _).1]
    have t := fun g h ↦ (total_join_reflect (lam := lam) (g := g) (h := h) (hU _ m₁).1.1
      (hU _ m₂).1.1 (cl _ (.inl m₁)).1 (cl _ (.inl m₂)).1 ag).1
    refine ⟨⟨?_, coef _ _ (cl a₁ (.inr (.inl h₁))).2 ?_⟩, ?_, ?_⟩
    · simp only [e]
      exact (regular_join_reflect (hU _ m₁).1.1 (hU _ m₂).1.1 (cl _ (.inl m₁)).1
        (cl _ (.inl m₂)).1 ag).1
    · simp only [RCLike.norm_conj]; exact (cl a₂ (.inr (.inl h₂))).2
    · simp only [e, t, left a₁ h₁ b₀ hb₀, left a₂ h₂ b₀ hb₀]
      change x a₁ + x' a₂ = _
      linarith [s₁ a₀ ha₀ b₀ hb₀, s₂ a₀ ha₀ b₀ hb₀, s₁ a₁ h₁ b₀ hb₀, s₂ a₂ h₂ b₀ hb₀]
    · simp only [e, t, neg_neg, left a₁ h₁ b₀ hb₀, left a₂ h₂ b₀ hb₀]
      change x' a₁ + x a₂ = _
      linarith [s₁ a₀ ha₀ b₀ hb₀, s₂ a₀ ha₀ b₀ hb₀, s₂ a₁ h₁ b₀ hb₀, s₁ a₂ h₂ b₀ hb₀]
  · intro p hp
    obtain ⟨q, hq, b₂, h₂, rfl⟩ := mem_join_iff.1 hp
    obtain ⟨b₁, h₁, rfl⟩ := mem_reflect_iff.1 hq
    have m₁ := mem a₀ ha₀ b₁ h₁
    have m₂ := mem a₀ ha₀ b₂ h₂
    have ag := (hB b₂ h₂ b₁ h₁).join_right a₀.2
    have e : join axis k (b₁.2.reflect axis k) b₂.2 = join axis k
        ((join axis k a₀.2 b₁.2).reflect axis k) (join axis k a₀.2 b₂.2) := by
      rw [join_join_right, (join_reflect_congr heven _ _ _).2]
    have t := fun g h ↦ (total_join_reflect (lam := lam) (g := g) (h := h) (hU _ m₂).1.1
      (hU _ m₁).1.1 (cl _ (.inl m₂)).1 (cl _ (.inl m₁)).1 ag).2
    refine ⟨⟨?_, coef _ _ ?_ (cl b₂ (.inr (.inr h₂))).2⟩, ?_, ?_⟩
    · simp only [e]
      exact (regular_join_reflect (hU _ m₂).1.1 (hU _ m₁).1.1 (cl _ (.inl m₂)).1
        (cl _ (.inl m₁)).1 ag).2
    · simp only [RCLike.norm_conj]; exact (cl b₁ (.inr (.inr h₁))).2
    · simp only [e, t, right a₀ ha₀ b₁ h₁, right a₀ ha₀ b₂ h₂]
      change y' b₁ + y b₂ = _
      linarith [s₁ a₀ ha₀ b₀ hb₀, s₂ a₀ ha₀ b₀ hb₀, s₁ a₀ ha₀ b₂ h₂, s₂ a₀ ha₀ b₁ h₁]
    · simp only [e, t, neg_neg, right a₀ ha₀ b₁ h₁, right a₀ ha₀ b₂ h₂]
      change y b₁ + y' b₂ = _
      linarith [s₁ a₀ ha₀ b₀ hb₀, s₂ a₀ ha₀ b₀ hb₀, s₂ a₀ ha₀ b₂ h₂, s₁ a₀ ha₀ b₁ h₁]

omit [NeZero M] in
theorem length_join_reflect_le (hN : N.Perm (A.join axis k B)) (hne : N ≠ []) :
    (A.join axis k (A.reflect axis k)).length ≤ N.length ^ 2 ∧
      ((B.reflect axis k).join axis k B).length ≤ N.length ^ 2 := by
  have e := hN.length_eq
  have h₀ : 0 < N.length := List.length_pos_iff.2 hne
  simp only [Comb.join, Comb.reflect, List.length_map, List.length_product] at e ⊢
  rw [e] at h₀ ⊢
  have hA := pos_of_mul_pos_left h₀ (Nat.zero_le _)
  have hB := pos_of_mul_pos_right h₀ (Nat.zero_le _)
  constructor <;> nlinarith [Nat.mul_le_mul hA hB, Nat.mul_le_mul hA hA, Nat.mul_le_mul hB hB]

omit [NeZero M] in
/-- The baselines after a cut. -/
theorem baseline_cut_le {β : Diagram M → ℝ} {K b : ℝ} (hN : N.Perm (A.join axis k B))
    (hk : ∀ p ∈ N ++ A ++ B, p.2.Clear r axis k ∧ ‖p.1‖ ≤ 1)
    (hβ : ∀ axis k, ∀ A₁ A₂ B₁ B₂ : Diagram M, (∀ D ∈ [A₁, A₂, B₁, B₂], D.Clear r axis k) →
      β (join axis k A₁ (A₂.reflect axis k)) + β (join axis k (B₁.reflect axis k) B₂) ≤
        β (join axis k A₁ B₁) + β (join axis k A₂ B₂) + K)
    (hb : ∀ p ∈ N, β p.2 ≤ b) : ∀ p₁ ∈ A.join axis k (A.reflect axis k),
      ∀ p₂ ∈ (B.reflect axis k).join axis k B, β p₁.2 + β p₂.2 ≤ 2 * b + K := by
  intro p₁ h₁ p₂ h₂
  obtain ⟨a₁, ha₁, q, hq, rfl⟩ := mem_join_iff.1 h₁
  obtain ⟨a₂, ha₂, rfl⟩ := mem_reflect_iff.1 hq
  obtain ⟨q, hq, b₂, hb₂, rfl⟩ := mem_join_iff.1 h₂
  obtain ⟨b₁, hb₁, rfl⟩ := mem_reflect_iff.1 hq
  have cl : ∀ p, p ∈ A ∨ p ∈ B → p.2.Clear r axis k := fun p hp ↦
    (hk p (by simp only [List.mem_append]; tauto)).1
  have := hβ axis k a₁.2 a₂.2 b₁.2 b₂.2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro D (rfl | rfl | rfl | rfl)
    exacts [cl _ (.inl ha₁), cl _ (.inl ha₂), cl _ (.inr hb₁), cl _ (.inr hb₂)])
  have e₁ := hb _ (hN.mem_iff.2 (mem_join_iff.2 ⟨a₁, ha₁, b₁, hb₁, rfl⟩))
  have e₂ := hb _ (hN.mem_iff.2 (mem_join_iff.2 ⟨a₂, ha₂, b₂, hb₂, rfl⟩))
  simp only at e₁ e₂ ⊢
  linarith

/-! ### An extraction -/

/-- **An extraction** gives two combinations with the same sums in all terms, and mirror images do
not change them. -/
theorem Uniform.extract {N₁ N₂ : Comb M} (hU : Uniform lam r (fun x ↦ g₀ (arcWeight lam x)) h N u u')
    (hne : N ≠ []) (hne₁ : N₁ ≠ []) (hne₂ : N₂ ≠ [])
    (hR : ∀ p ∈ N₁ ++ N₂, p.2.Regular r ∧ ‖p.1‖ ≤ 1)
    (hc : ∀ p ∈ N, ∀ p₁ ∈ N₁, ∀ p₂ ∈ N₂,
      (∀ x, p₁.2.pointCount x + p₂.2.pointCount x = p.2.pointCount x + p.2.pointCount (-x) ∧
        p₁.2.pointCount (-x) = p₁.2.pointCount x ∧ p₂.2.pointCount (-x) = p₂.2.pointCount x) ∧
      ∀ w w', p₁.2.markCount lam w w' + p₂.2.markCount lam w w' =
          p.2.markCount lam w w' + p.2.markCount lam w' w ∧
        p₁.2.markCount lam w' w = p₁.2.markCount lam w w' ∧
        p₂.2.markCount lam w' w = p₂.2.markCount lam w w') :
    ∃ u₁ u₂, u₁ + u₂ = u + u' ∧ Uniform lam r (fun x ↦ g₀ (arcWeight lam x)) h N₁ u₁ u₁ ∧
      Uniform lam r (fun x ↦ g₀ (arcWeight lam x)) h N₂ u₂ u₂ := by
  -- Counts with multiplicity give equal multisets.
  have swap : ∀ (D : Diagram M) (w w' : ℝ),
      ((D.marks lam).map Prod.swap).count (w, w') = D.markCount lam w' w := fun D w w' ↦ by
    rw [← count_marks, ← Multiset.count_map_eq_count' Prod.swap _ Prod.swap_injective (w', w)]
    rfl
  have neg : ∀ (D : Diagram M) (x : ℝ), (D.charges.map Neg.neg).count x = D.pointCount (-x) := by
    intro D x
    rw [← count_charges, ← Multiset.count_map_eq_count' Neg.neg _ neg_injective (-x), neg_neg]
  have sym : ∀ D : Diagram M, (∀ w w', D.markCount lam w' w = D.markCount lam w w') →
      (∀ x, D.pointCount (-x) = D.pointCount x) →
      D.total lam (fun x ↦ g₀ (arcWeight lam (-x))) (fun x ↦ h (-x)) =
        D.total lam (fun x ↦ g₀ (arcWeight lam x)) h := fun D h₁ h₂ ↦ by
    have e₁ : (D.marks lam).map Prod.swap = D.marks lam := Multiset.ext.2 fun ⟨w, w'⟩ ↦ by
      rw [swap, count_marks, h₁]
    have e₂ : D.charges.map Neg.neg = D.charges := Multiset.ext.2 fun x ↦ by
      rw [neg, count_charges, h₂]
    rw [total_neg_eq_marks, total_eq_marks]
    conv_rhs => rw [← e₁, ← e₂, Multiset.map_map, Multiset.map_map]
    rfl
  have add : ∀ p ∈ N, ∀ p₁ ∈ N₁, ∀ p₂ ∈ N₂, p₁.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h +
      p₂.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h = u + u' := by
    intro p hp p₁ h₁ p₂ h₂
    obtain ⟨c₁, c₂⟩ := hc p hp p₁ h₁ p₂ h₂
    have e₁ : p₁.2.marks lam + p₂.2.marks lam = p.2.marks lam + (p.2.marks lam).map Prod.swap :=
      Multiset.ext.2 fun ⟨w, w'⟩ ↦ by
        rw [Multiset.count_add, Multiset.count_add, swap, count_marks, count_marks, count_marks]
        exact (c₂ w w').1
    have e₂ : p₁.2.charges + p₂.2.charges = p.2.charges + p.2.charges.map Neg.neg :=
      Multiset.ext.2 fun x ↦ by
        rw [Multiset.count_add, Multiset.count_add, neg, count_charges, count_charges,
          count_charges]
        exact (c₁ x).1
    have e₃ := congrArg (fun m ↦ (Multiset.map (fun p : ℝ × ℝ ↦ g₀ p.1) m).sum) e₁
    have e₄ := congrArg (fun m ↦ (Multiset.map h m).sum) e₂
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map] at e₃ e₄
    rw [← (hU p hp).2.1, ← (hU p hp).2.2, total_eq_marks, total_eq_marks, total_eq_marks,
      total_neg_eq_marks]
    simp only [Function.comp_def, Prod.fst_swap] at e₃ e₄
    linarith
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N hne
  obtain ⟨q₁, hq₁⟩ := List.exists_mem_of_ne_nil N₁ hne₁
  obtain ⟨q₂, hq₂⟩ := List.exists_mem_of_ne_nil N₂ hne₂
  have a₀ := add p hp q₁ hq₁ q₂ hq₂
  refine ⟨_, _, a₀, fun p₁ h₁ ↦ ?_, fun p₂ h₂ ↦ ?_⟩
  · have a₁ := add p hp p₁ h₁ q₂ hq₂
    obtain ⟨c₁, c₂⟩ := hc p hp p₁ h₁ q₂ hq₂
    have e : p₁.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h =
      q₁.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h := by linarith
    exact ⟨hR p₁ (List.mem_append_left _ h₁), e,
      (sym _ (fun w w' ↦ (c₂ w w').2.1) fun x ↦ (c₁ x).2.1).trans e⟩
  · have a₂ := add p hp q₁ hq₁ p₂ h₂
    obtain ⟨c₁, c₂⟩ := hc p hp q₁ hq₁ p₂ h₂
    have e : p₂.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h =
      q₂.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h := by linarith
    exact ⟨hR p₂ (List.mem_append_right _ h₂), e,
      (sym _ (fun w w' ↦ (c₂ w w').2.2) fun x ↦ (c₁ x).2.2).trans e⟩

/-! ### The whole scheme -/

omit [NeZero M] in
theorem Scheme.length_pos {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {e : ℝ}
    {L : List (ℝ × Comb M)} (hS : Scheme r Ext N e L) : 0 < L.length := by
  induction hS with
  | leaf => simp
  | cut _ _ _ _ _ _ _ _ i₁ _ => rw [List.length_map, List.length_append]; omega
  | extract _ _ _ i₁ _ => rw [List.length_map, List.length_append]; omega

theorem norm_value_le_length {Y : ℝ} : ∀ {N : Comb M},
    (∀ p ∈ N, ‖p.1‖ ≤ 1 ∧ ‖p.2.value lam‖ ≤ Y) → ‖N.value lam‖ ≤ N.length * Y
  | [], _ => by simp [Comb.value]
  | p :: N, h => by
    have ih := norm_value_le_length (N := N) fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    obtain ⟨h₁, h₂⟩ := h p List.mem_cons_self
    have e : Comb.value lam (p :: N) = p.1 * p.2.value lam + Comb.value lam N := by
      simp [Comb.value]
    have : ‖p.1‖ * ‖p.2.value lam‖ ≤ 1 * Y :=
      mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one
    rw [e, List.length_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    push_cast
    linarith

/-- The arithmetic of one step. -/
private theorem step {x x₁ x₂ Z ε e₁ e₂ b b₁ b₂ u u' u₁ u₂ c K : ℝ} {n₀ m₁ m₂ : ℕ} (hx : 0 ≤ x)
    (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hn : 1 ≤ n₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hx₂ : 0 ≤ x₂)
    (h : x ^ 2 ≤ exp (2 * ε) * (x₁ * x₂))
    (h₁ : x₁ ≤ Z * ((n₀ ^ 2 : ℕ) : ℝ) ^ 2 ^ m₁ * exp (e₁ + b₁ + (u₁ + u₁) / 2 + c + K * m₁))
    (h₂ : x₂ ≤ Z * ((n₀ ^ 2 : ℕ) : ℝ) ^ 2 ^ m₂ * exp (e₂ + b₂ + (u₂ + u₂) / 2 + c + K * m₂))
    (hb : b₁ + b₂ ≤ 2 * b + K) (hu : u₁ + u₂ = u + u') :
    x ≤ Z * (n₀ : ℝ) ^ 2 ^ (m₁ + m₂) *
      exp (ε + (e₁ + e₂) / 2 + b + (u + u') / 2 + c + K * (m₁ + m₂ : ℕ)) := by
  refine (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 (h.trans ?_)
  set Y₁ := e₁ + b₁ + (u₁ + u₁) / 2 + c + K * m₁ with hY₁
  set Y₂ := e₂ + b₂ + (u₂ + u₂) / 2 + c + K * m₂ with hY₂
  set Y := ε + (e₁ + e₂) / 2 + b + (u + u') / 2 + c + K * (m₁ + m₂ : ℕ) with hY
  have hn' : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hKm : K ≤ K * (m₁ + m₂ : ℕ) := le_mul_of_one_le_right hK (by exact_mod_cast by omega)
  have hYY : 2 * ε + Y₁ + Y₂ ≤ 2 * Y := by
    rw [hY₁, hY₂, hY]
    push_cast at hKm ⊢
    linarith
  have hpow : 2 ^ (m₁ + 1) + 2 ^ (m₂ + 1) ≤ 2 * 2 ^ (m₁ + m₂) := by
    have p₁ : 2 ^ (m₁ + 1) ≤ 2 ^ (m₁ + m₂) := Nat.pow_le_pow_right (by omega) (by omega)
    have p₂ : 2 ^ (m₂ + 1) ≤ 2 ^ (m₁ + m₂) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  clear_value Y₁ Y₂ Y
  calc exp (2 * ε) * (x₁ * x₂)
      ≤ exp (2 * ε) * (Z * ((n₀ ^ 2 : ℕ) : ℝ) ^ 2 ^ m₁ * exp Y₁ *
          (Z * ((n₀ ^ 2 : ℕ) : ℝ) ^ 2 ^ m₂ * exp Y₂)) := by gcongr
    _ = Z ^ 2 * (n₀ : ℝ) ^ (2 ^ (m₁ + 1) + 2 ^ (m₂ + 1)) * exp (2 * ε + Y₁ + Y₂) := by
      rw [exp_add (2 * ε + Y₁), exp_add (2 * ε)]
      push_cast
      rw [← pow_mul, ← pow_mul, pow_add]
      ring
    _ ≤ Z ^ 2 * (n₀ : ℝ) ^ (2 * 2 ^ (m₁ + m₂)) * exp (2 * Y) := by gcongr
    _ = _ := by
      rw [two_mul Y, exp_add, mul_comm 2 (2 ^ (m₁ + m₂)), pow_mul]
      ring

omit [NeZero M] in
private theorem exists_max (β : Diagram M → ℝ) (hne : N ≠ []) :
    ∃ p ∈ N, ∀ q ∈ N, β q.2 ≤ β p.2 := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N hne
  obtain ⟨q, hq, h⟩ := N.toFinset.exists_max_image (fun p ↦ β p.2) ⟨p, List.mem_toFinset.2 hp⟩
  exact ⟨q, List.mem_toFinset.1 hq, fun q' hq' ↦ h q' (List.mem_toFinset.2 hq')⟩

/-- **The value of a scheme.** If the leaves are bounded by their baselines and by the sums over
their marks and points, then the value of the first combination is bounded by its baseline, by the
factors of the extractions, and by the mean of its sum with the sum of its mirror image. The number
of terms does not matter if the size of the scheme is bounded. -/
theorem Scheme.norm_value_le {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {β : Diagram M → ℝ}
    {K Z c e : ℝ} {L : List (ℝ × Comb M)} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hK : 0 ≤ K)
    (hZ : 0 ≤ Z)
    (hE : ∀ N e N₁ N₂, Ext N e N₁ N₂ →
      ‖Comb.value lam N‖ ^ 2 ≤ exp (2 * e) * (‖Comb.value lam N₁‖ * ‖Comb.value lam N₂‖))
    (hR : ∀ N e N₁ N₂, Ext N e N₁ N₂ → (∀ p ∈ N, p.2.Regular r ∧ ‖p.1‖ ≤ 1) →
      (∀ p ∈ N₁ ++ N₂, p.2.Regular r ∧ ‖p.1‖ ≤ 1) ∧ N₁.length ≤ N.length ^ 2 ∧
        N₂.length ≤ N.length ^ 2)
    (hC : ∀ N e N₁ N₂, Ext N e N₁ N₂ → ∀ p ∈ N, ∀ p₁ ∈ N₁, ∀ p₂ ∈ N₂,
      β p₁.2 + β p₂.2 ≤ 2 * β p.2 + K ∧
      (∀ x, p₁.2.pointCount x + p₂.2.pointCount x = p.2.pointCount x + p.2.pointCount (-x) ∧
        p₁.2.pointCount (-x) = p₁.2.pointCount x ∧ p₂.2.pointCount (-x) = p₂.2.pointCount x) ∧
      ∀ w w', p₁.2.markCount lam w w' + p₂.2.markCount lam w w' =
          p.2.markCount lam w w' + p.2.markCount lam w' w ∧
        p₁.2.markCount lam w' w = p₁.2.markCount lam w w' ∧
        p₂.2.markCount lam w' w = p₂.2.markCount lam w w')
    (hβ : ∀ axis k, ∀ A₁ A₂ B₁ B₂ : Diagram M, (∀ D ∈ [A₁, A₂, B₁, B₂], D.Clear r axis k) →
      β (join axis k A₁ (A₂.reflect axis k)) + β (join axis k (B₁.reflect axis k) B₂) ≤
        β (join axis k A₁ B₁) + β (join axis k A₂ B₂) + K)
    (hS : Scheme r Ext N e L) : ∀ (u u' b : ℝ) (n₀ : ℕ), N.length ≤ n₀ →
      Uniform lam r (fun x ↦ g₀ (arcWeight lam x)) h N u u' → (∀ p ∈ N, β p.2 ≤ b) →
      (1 < L.length ∨ u = u') →
      (∀ q ∈ L, ∀ p ∈ q.2, p.2.Regular r → ‖p.2.value lam‖ ≤
        Z * exp (β p.2 + p.2.total lam (fun x ↦ g₀ (arcWeight lam x)) h + c)) →
      ‖N.value lam‖ ≤ Z * (n₀ : ℝ) ^ 2 ^ L.length *
        exp (e + b + (u + u') / 2 + c + K * L.length) := by
  have nil : ∀ {N : Comb M}, N = [] → ‖N.value lam‖ = 0 := fun h ↦ by simp [h, Comb.value]
  have half : lam < π / 2 := by linarith [pi_pos]
  induction hS with
  | leaf N =>
    intro u u' b n₀ hn hU hb hs hl
    rw [List.length_singleton] at hs ⊢
    obtain rfl : u = u' := hs.resolve_left (by omega)
    have key := norm_value_le_length (N := N) (lam := lam) (Y := Z * exp (b + u + c)) fun p hp ↦ by
      refine ⟨(hU p hp).1.2, (hl _ (List.mem_singleton_self _) p hp (hU p hp).1.1).trans ?_⟩
      rw [(hU p hp).2.1]
      have := hb p hp
      gcongr
    refine key.trans ?_
    have hnn : (N.length : ℝ) ≤ (n₀ : ℝ) ^ 2 ^ 1 := by
      have : N.length ≤ n₀ ^ 2 ^ 1 := hn.trans (Nat.le_self_pow (by simp) _)
      exact_mod_cast this
    calc (N.length : ℝ) * (Z * exp (b + u + c))
        ≤ (n₀ : ℝ) ^ 2 ^ 1 * (Z * exp (0 + b + (u + u) / 2 + c + K * (1 : ℕ))) := by
          refine mul_le_mul hnn (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hZ) (by positivity)
            (by positivity)
          push_cast; linarith
      _ = _ := by ring
  | @cut N A B e₁ e₂ L₁ L₂ axis k hN hk hA hB S₁ S₂ i₁ i₂ =>
    intro u u' b n₀ hn hU hb _ hl
    by_cases hne : N = []
    · rw [nil hne]; positivity
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N hne
    have heven := (hU p hp).1.1.even
    have hn₀ : 1 ≤ n₀ := (List.length_pos_iff.2 hne).trans_le hn
    have cs := (norm_value_join_sq_le lam r h₀ half axis k heven (A := A) (B := B)
      (fun p hp ↦ (hk p (by simp only [List.mem_append]; tauto)).1)
      fun p hp ↦ (hk p (by simp only [List.mem_append]; tauto)).1).2.2
    have ev : N.value lam = (A.join axis k B).value lam := (hN.map _).sum_eq
    rw [← ev] at cs
    obtain ⟨u₁, u₂, hu, U₁, U₂⟩ := hU.cut hN hne hk hA hB
    obtain ⟨l₁, l₂⟩ := length_join_reflect_le hN hne
    have sq := Nat.pow_le_pow_left hn 2
    by_cases hne₁ : A.join axis k (A.reflect axis k) = []
    · rw [nil hne₁, zero_mul] at cs
      rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cs (sq_nonneg _))]
      positivity
    by_cases hne₂ : (B.reflect axis k).join axis k B = []
    · rw [nil hne₂, mul_zero] at cs
      rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cs (sq_nonneg _))]
      positivity
    obtain ⟨p₁, m₁, hb₁⟩ := exists_max β hne₁
    obtain ⟨p₂, m₂, hb₂⟩ := exists_max β hne₂
    have hbb := baseline_cut_le hN hk hβ hb p₁ m₁ p₂ m₂
    have r₁ := i₁ u₁ u₁ _ (n₀ ^ 2) (l₁.trans sq) U₁ hb₁ (.inr rfl) fun q hq p hp ↦
      hl (q.1 / 2, q.2) (List.mem_map.2 ⟨q, List.mem_append_left _ hq, rfl⟩) p hp
    have r₂ := i₂ u₂ u₂ _ (n₀ ^ 2) (l₂.trans sq) U₂ hb₂ (.inr rfl) fun q hq p hp ↦
      hl (q.1 / 2, q.2) (List.mem_map.2 ⟨q, List.mem_append_right _ hq, rfl⟩) p hp
    have := step (ε := 0) (norm_nonneg _) hZ hK hn₀ S₁.length_pos S₂.length_pos (norm_nonneg _)
      (by rw [mul_zero, exp_zero, one_mul]; exact cs) r₁ r₂ hbb hu
    rwa [zero_add, ← List.length_append, ← List.length_map (fun p : ℝ × Comb M ↦ (p.1 / 2, p.2))]
      at this
  | @extract N N₁ N₂ ε e₁ e₂ L₁ L₂ hx S₁ S₂ i₁ i₂ =>
    intro u u' b n₀ hn hU hb _ hl
    by_cases hne : N = []
    · rw [nil hne]; positivity
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N hne
    have hn₀ : 1 ≤ n₀ := (List.length_pos_iff.2 hne).trans_le hn
    have cs := hE _ _ _ _ hx
    obtain ⟨hreg, l₁, l₂⟩ := hR _ _ _ _ hx fun p hp ↦ (hU p hp).1
    have sq := Nat.pow_le_pow_left hn 2
    by_cases hne₁ : N₁ = []
    · rw [nil hne₁, zero_mul, mul_zero] at cs
      rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cs (sq_nonneg _))]
      positivity
    by_cases hne₂ : N₂ = []
    · rw [nil hne₂, mul_zero, mul_zero] at cs
      rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cs (sq_nonneg _))]
      positivity
    obtain ⟨u₁, u₂, hu, U₁, U₂⟩ := hU.extract hne hne₁ hne₂ hreg fun p hp p₁ h₁ p₂ h₂ ↦
      (hC _ _ _ _ hx p hp p₁ h₁ p₂ h₂).2
    obtain ⟨p₁, m₁, hb₁⟩ := exists_max β hne₁
    obtain ⟨p₂, m₂, hb₂⟩ := exists_max β hne₂
    have hbb : β p₁.2 + β p₂.2 ≤ 2 * b + K := by
      linarith [(hC _ _ _ _ hx p hp p₁ m₁ p₂ m₂).1, hb p hp]
    have r₁ := i₁ u₁ u₁ _ (n₀ ^ 2) (l₁.trans sq) U₁ hb₁ (.inr rfl) fun q hq p hp ↦
      hl (q.1 / 2, q.2) (List.mem_map.2 ⟨q, List.mem_append_left _ hq, rfl⟩) p hp
    have r₂ := i₂ u₂ u₂ _ (n₀ ^ 2) (l₂.trans sq) U₂ hb₂ (.inr rfl) fun q hq p hp ↦
      hl (q.1 / 2, q.2) (List.mem_map.2 ⟨q, List.mem_append_right _ hq, rfl⟩) p hp
    have := step (norm_nonneg _) hZ hK hn₀ S₁.length_pos S₂.length_pos (norm_nonneg _) cs r₁ r₂
      hbb hu
    rwa [← List.length_append, ← List.length_map (fun p : ℝ × Comb M ↦ (p.1 / 2, p.2))] at this

end Diagram
end StatMech.Tiles
