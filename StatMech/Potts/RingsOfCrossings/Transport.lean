module

public import StatMech.Potts.FreeCrossings
public import StatMech.Potts.RingsOfCrossings.Barrier
import StatMech.Potts.Cubic.Volume.Compare

/-!
# Moving a free rectangle into a band of the box

The free law on a finite set of sites is stochastically below the box law with every bond
outside a set `D` closed, along any map that sends the bonds of the set into `D`. This is
transport and monotonicity in the domain in one step, by Holley's comparison. Sites of the box
that are not reached need no separate count. Increasing events of the closed law are also
positively associated.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.RingsOfCrossings
open Reveal

variable {S : Finset (ℤ × ℤ)} {m : ℕ} {D : Finset (Edge m)}

private theorem shut_compl {A : Finset (Edge m)} : shut Dᶜ A ↔ A ⊆ D :=
  disjoint_iff_inter_eq_empty.symm.trans disjoint_compl_right_iff

private theorem indicator_mono {Ω : Type*} [Preorder Ω] {P : Ω → Prop} (h : Monotone P) :
    Monotone fun x ↦ if P x then (1 : ℝ) else 0 := by
  intro x y hxy
  by_cases hp : P x
  · simp [hp, h hxy hp]
  simp only [ite_eq_right hp]
  split <;> norm_num

/-- Holley's inequality for two masses on different networks. -/
private theorem mass_le (f : ↥S → Vertex m) (i : Bond S ↪ Edge m)
    (hs : ∀ e, (net m).src (i e) = f ((netOn S).src e))
    (hd : ∀ e, (net m).dst (i e) = f ((netOn S).dst e))
    (A : Finset (Bond S)) (B : Finset (Edge m)) :
    (freeFK S).mass A * (squareFK m).mass B ≤
      (freeFK S).mass (A.filter fun e ↦ i e ∈ B) * (squareFK m).mass (A.map i ∪ B) := by
  have hi : A.map i ∩ B = (A.filter fun e ↦ i e ∈ B).map i := by
    ext e
    simp only [mem_map, mem_filter, mem_inter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hb⟩
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hb⟩
  have hc : #A + #B = #(A.filter fun e ↦ i e ∈ B) + #(A.map i ∪ B) := by
    rw [← card_map i (s := A), ← card_union_add_card_inter, hi, card_map, add_comm]
  have hk := Cubic.Volume.count_hom (netOn S) (net m) f (A := A) (B := B)
    (C := A.filter fun e ↦ i e ∈ B) (D := A.map i ∪ B) (fun e he ↦ by
      obtain ⟨ha, hb⟩ := mem_filter.mp he
      refine ⟨ha, ?_⟩
      rw [← hs, ← hd]
      exact (net m).edge_linked B hb) (fun e he ↦ by
      rcases mem_union.mp he with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
        exact .inr ⟨a, ha, (hs a).symm, (hd a).symm⟩
      exact .inl h)
  change (netOn S).fkMass _ 3 A * (net m).fkMass _ 3 B ≤
    (netOn S).fkMass _ 3 _ * (net m).fkMass _ 3 _
  simp only [Cubic.Volume.fkMass_const]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt 3 ^ #(A.filter _)), ← pow_add, ← pow_add,
    ← pow_add, ← pow_add, hc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)

/-- An event of the free law on `S` which forces an increasing event of the box is no more
likely than that event when only the bonds in `D` may be open. -/
theorem event_le_shutLaw (f : ↥S → Vertex m) (i : Bond S ↪ Edge m)
    (hs : ∀ e, (net m).src (i e) = f ((netOn S).src e))
    (hd : ∀ e, (net m).dst (i e) = f ((netOn S).dst e)) (hi : ∀ e, i e ∈ D)
    {P : Finset (Bond S) → Prop} {Q : Finset (Edge m) → Prop} (hQ : Monotone Q)
    (h : ∀ A, P A → Q (A.map i)) :
    event (freeFK S) P ≤ event (shutLaw Dᶜ) Q := by
  refine ((freeFK S).expect_mono fun A ↦ ?_).trans
    (Cubic.Volume.expect_le_of_push (Finset.mapEmbedding i).toEmbedding (freeFK S)
      (shutLaw Dᶜ) (fun A B ↦ ?_) (indicator_mono hQ))
  · by_cases hp : P A
    · simp [hp, h A hp]
    rw [ite_eq_right hp]
    split <;> norm_num
  refine ⟨A.filter fun e ↦ i e ∈ B, ?_, ?_⟩
  · change (A.filter fun e ↦ i e ∈ B).map i = A.map i ∩ B
    ext e
    simp only [mem_map, mem_filter, mem_inter]
    constructor
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hb⟩
    rintro ⟨⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, ⟨ha, hb⟩, rfl⟩
  change _ ≤ _ * (shutLaw Dᶜ).mass (A.map i ∪ B)
  by_cases hB : B ⊆ D
  · have hu : A.map i ∪ B ⊆ D := by
      refine union_subset (fun e he ↦ ?_) hB
      obtain ⟨a, _, rfl⟩ := mem_map.mp he
      exact hi a
    simp only [shutLaw, condition, ite_eq_left (shut_compl.mpr hB),
      ite_eq_left (shut_compl.mpr hu), Weight.prob]
    rw [mul_left_comm, mul_left_comm ((freeFK S).mass _)]
    exact mul_le_mul_of_nonneg_left (mass_le f i hs hd A B)
      (inv_nonneg.mpr (squareFK m).total_pos.le)
  have hz : (shutLaw Dᶜ).mass B = 0 := by
    simp only [shutLaw, condition, ite_eq_right (fun h ↦ hB (shut_compl.mp h))]
  rw [hz, mul_zero]
  exact mul_nonneg ((freeFK S).nonneg _) ((shutLaw Dᶜ).nonneg _)

/-- Positive association of two increasing events when every bond in `F` is closed. -/
theorem shutLaw_mul_le (F : Finset (Edge m)) {P Q : Finset (Edge m) → Prop} (hP : Monotone P)
    (hQ : Monotone Q) :
    event (shutLaw F) P * event (shutLaw F) Q ≤ event (shutLaw F) fun A ↦ P A ∧ Q A := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have hF : Holley (shutLaw F) (shutLaw F) :=
    h.under (OrderedHistories.fixed F (Finset.empty_subset ∅)) (shut_pos F) (shut_pos F)
  refine (Weight.expect_fkg _ hF (indicator_mono hP) (indicator_mono hQ)).trans_eq ?_
  refine congrArg (shutLaw F).expect (funext fun A ↦ ?_)
  by_cases hp : P A <;> simp [hp]

/-- A rectangle placed in the box, with all its bonds in `D`, carries over its lengthwise
crossing probability. In the coordinates `u` and `v` the placement is a translation, so it
may also exchange the two directions. -/
theorem crossing_le_strip {a n : ℕ} {u v : ℤ × ℤ → ℤ} {φ : ℤ × ℤ → ℤ × ℤ} {s t : ℤ}
    (hu : ∀ p, u (φ p) = p.1 + s) (hv : ∀ p, v (φ p) = p.2 + t)
    (hφ : ∀ p q, Forward p q → Forward (φ p) (φ q))
    (hbox : ∀ p ∈ rect (-n) ((a + 1) * n) (-n) (2 * n), φ p ∈ box m)
    (hD : ∀ e : Edge m, ∀ p ∈ rect (-n) ((a + 1) * n) (-n) (2 * n),
      ∀ q ∈ rect (-n) ((a + 1) * n) (-n) (2 * n), Forward p q →
        e.val.1.val = φ p → e.val.2.val = φ q → e ∈ D) :
    crossing a n ≤ event (shutLaw Dᶜ) (Strip m u v s (a * n + s) t (n + t)) := by
  let S := rect (-n) ((a + 1) * n) (-n) (2 * n)
  have inj : Function.Injective φ := by
    intro p q h
    have h₁ := (hu p).symm.trans ((congrArg u h).trans (hu q))
    have h₂ := (hv p).symm.trans ((congrArg v h).trans (hv q))
    exact Prod.ext (add_right_cancel h₁) (add_right_cancel h₂)
  let f : ↥S ↪ Vertex m := (⟨φ, inj⟩ : (ℤ × ℤ) ↪ (ℤ × ℤ)).subtypeMap hbox
  let i : Bond S ↪ Edge m := (f.prodMap f).subtypeMap fun e he ↦ hφ _ _ he
  refine event_le_shutLaw f i (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e ↦ hD (i e) _ e.val.1.property _ e.val.2.property e.property rfl rfl)
    (strip_mono m u v _ _ _ _) ?_
  rintro A ⟨x, y, -, -, hx, hy, hl⟩
  refine ⟨f x, f y, ?_, ?_, ?_⟩
  · change u (φ x.val) ≤ s
    rw [hu, hx, zero_add]
  · change _ ≤ u (φ y.val)
    rw [hu, hy]
  refine Cubic.Volume.linked_map f (fun e he ↦ ?_) hl
  obtain ⟨hA, hr, -⟩ := mem_filter.mp he
  refine (net m).edge_linked _ (e := i e) (mem_filter.mpr ⟨mem_map_of_mem i hA, ?_⟩)
  change t ≤ v (φ e.val.1.val) ∧ v (φ e.val.1.val) ≤ n + t
  rw [hv]
  have := (mem_rect.mp hr).2
  omega

end StatMech.ThreeState.SquareBox.RingsOfCrossings
