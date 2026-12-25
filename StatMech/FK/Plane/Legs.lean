module

public import StatMech.FK.Plane.Window

/-!
# Gluing a crossing of a rectangle to a path

Suppose that the set `B₁` is joined in a set `E` to points that are on the far side of a rectangle
`Q`, and that every path in `E` to these points has to go through `Q` between its two short sides.
If `Q` is crossed in its long direction with high probability, then `B₁` is joined to the end of `Q`
(`Model.glue_leg`). The rectangle has an axis and a direction, so that this lemma applies to all
turns of a staircase.
-/

@[expose] public section
noncomputable section
open Classical Finset
open scoped NNReal
namespace StatMech.FKDomain

/-- A directed rectangle. It goes in the direction `τ` of the axis `k`, and `τ' = 1` or `τ' = -1` is
a sign for the other coordinate. -/
structure Leg where
  k : Fin 2
  τ : ℤ
  τ' : ℤ
  s : ℤ
  e : ℤ
  c : ℤ
  d : ℤ

namespace Leg

/-- The points of the rectangle. -/
def pts (Q : Leg) : Set Pt :=
  {z | Q.s ≤ Q.τ * z Q.k ∧ Q.τ * z Q.k ≤ Q.e ∧ Q.c ≤ Q.τ' * z (Q.k + 1) ∧
    Q.τ' * z (Q.k + 1) ≤ Q.d}

/-- The points near the start. -/
def st (L : ℕ) (Q : Leg) : Set Pt := {z | z ∈ Q.pts ∧ Q.τ * z Q.k < Q.s + L}

/-- The points near the end. -/
def en (L : ℕ) (Q : Leg) : Set Pt := {z | z ∈ Q.pts ∧ Q.e - L < Q.τ * z Q.k}

/-- The rectangle is crossed from its start to its end. -/
def Cr (L : ℕ) (Q : Leg) : Finset (Sym2 Pt) → Prop := Meet Q.pts (Q.st L) (Q.en L)

end Leg

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R : ℕ} {hq : 1 ≤ q}

/-- The planar crossing lemma for both axes. -/
theorem exists_near_of_cross_axis (k : Fin 2) {L : ℤ} {P Q : Set Pt} {p p' r r' : Pt}
    (hP : Steps L P p p') (hQ : Steps L Q r r') (hp : p ∈ P) (hr : r ∈ Q)
    (h₁ : ∀ x ∈ P, r k < x k) (h₂ : ∀ x ∈ P, x k ≤ r' k) (h₃ : ∀ y ∈ Q, p (k + 1) < y (k + 1))
    (h₄ : ∀ y ∈ Q, y (k + 1) ≤ p' (k + 1)) : ∃ x ∈ P, ∃ y ∈ Q, ∀ i, |x i - y i| ≤ 2 * L := by
  fin_cases k
  · exact exists_near_of_cross hP hQ hp hr h₁ h₂ h₃ h₄
  · obtain ⟨y, hy, x, hx, h⟩ := exists_near_of_cross hQ hP hr hp h₃ h₄ h₁ h₂
    exact ⟨x, hx, y, hy, fun i ↦ (abs_sub_comm _ _).trans_le (h i)⟩

/-- The last part of a path to a point in `T` that comes from outside of `T`. -/
theorem Steps.exists_last {L : ℤ} {Y T : Set Pt} {x y : Pt} (h : Steps L Y x y) (hx : x ∉ T)
    (hy : y ∈ T) : ∃ z w, z ∈ Y ∧ z ∉ T ∧ w ∈ T ∧ w ∈ Y ∧ (∀ i, |z i - w i| ≤ L) ∧
      Steps L (Y ∩ T) w y := by
  induction h with
  | refl => exact absurd hy hx
  | @tail z' y' _ h ih =>
    by_cases hz : z' ∈ T
    · obtain ⟨z, w, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih hz
      exact ⟨z, w, h₁, h₂, h₃, h₄, h₅, h₆.tail ⟨⟨h.1, hz⟩, ⟨h.2.1, hy⟩, h.2.2⟩⟩
    · exact ⟨z', y', h.1, hz, hy, h.2.1, h.2.2, .refl⟩

/-- **A turn.** The set `P` is crossed by a path from its start to its end. A path in `Y` ends on
the far side of `P`, and it does not start in the region behind the near side of `P`, except for a
part of this region with a gap to the rest of the region. Then the two paths come close. -/
theorem close_of_cross {L : ℕ} (hL : 1 ≤ L) {k : Fin 2} {τ τ' : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hτ' : τ' = 1 ∨ τ' = -1) {Y P : Set Pt} {x y p p' : Pt} {s e c d g : ℤ}
    (hxy : Steps L Y x y) (hyY : y ∈ Y) (hx : τ * x k < c ∨ τ' * x (k + 1) ≤ g)
    (hy : d + L ≤ τ * y k) (hyg : g < τ' * y (k + 1)) (hcd : c ≤ d + L)
    (hY : ∀ z ∈ Y, c ≤ τ * z k → τ' * z (k + 1) ≤ g ∨ (g + L < τ' * z (k + 1) ∧
      s + 2 * L < τ' * z (k + 1) ∧ τ' * z (k + 1) < e - 2 * L))
    (hP : ∀ z ∈ P, c ≤ τ * z k ∧ τ * z k ≤ d) (hpp : Steps L P p p') (hpP : p ∈ P)
    (hp'P : p' ∈ P) (hp : τ' * p (k + 1) < s + L) (hp' : e - L < τ' * p' (k + 1)) :
    ∃ z ∈ P, ∃ w ∈ Y, ∀ i, |z i - w i| ≤ 2 * (L : ℤ) := by
  let T : Set Pt := {z | c ≤ τ * z k ∧ g < τ' * z (k + 1)}
  obtain ⟨z, w, hz, hzT, hwT, hw, hzw, hwy⟩ := hxy.exists_last (T := T)
    (fun h ↦ by have := h.1; have := h.2; omega) ⟨by omega, hyg⟩
  have h₀ := abs_le.mp (hzw k)
  have h₁ := abs_le.mp (hzw (k + 1))
  have hwY := hY w hw hwT.1
  have hwg := hwT.2
  have hzc : τ * z k < c := by
    by_contra! h₂
    refine hzT ⟨h₂, ?_⟩
    rcases hτ' with rfl | rfl <;> omega
  let Q : Set Pt := insert z (Y ∩ T)
  have hzy : Steps L Q z y := Relation.ReflTransGen.head
    ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨hw, hwT⟩, hzw⟩
      (hwy.mono (Set.subset_insert _ _))
  have hQY : Q ⊆ Y := Set.insert_subset hz Set.inter_subset_left
  have hQ : ∀ v ∈ Q, s + L ≤ τ' * v (k + 1) ∧ τ' * v (k + 1) ≤ e - L := by
    rintro v (rfl | ⟨hv, hvT⟩)
    · rcases hτ' with rfl | rfl <;> omega
    · have h₂ := hY v hv hvT.1
      have h₃ := hvT.2
      omega
  have hzQ : z ∈ Q := Set.mem_insert _ _
  have hyQ : y ∈ Q := Set.mem_insert_of_mem _ ⟨hyY, by omega, hyg⟩
  have key : ∃ v ∈ P, ∃ w ∈ Q, ∀ i, |v i - w i| ≤ 2 * (L : ℤ) := by
    rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl
    · refine exists_near_of_cross_axis k hpp hzy hpP hzQ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        (fun v hv ↦ ?_) fun v hv ↦ ?_
      · have := hP v hv
        omega
      · have := hP v hv
        omega
      · have := hQ v hv
        omega
      · have := hQ v hv
        omega
    · refine exists_near_of_cross_axis k hpp.symm hzy hp'P hzQ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        (fun v hv ↦ ?_) fun v hv ↦ ?_
      · have := hP v hv
        omega
      · have := hP v hv
        omega
      · have := hQ v hv
        omega
      · have := hQ v hv
        omega
    · refine exists_near_of_cross_axis k hpp hzy.symm hpP hyQ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        (fun v hv ↦ ?_) fun v hv ↦ ?_
      · have := hP v hv
        omega
      · have := hP v hv
        omega
      · have := hQ v hv
        omega
      · have := hQ v hv
        omega
    · refine exists_near_of_cross_axis k hpp.symm hzy.symm hp'P hyQ (fun v hv ↦ ?_)
        (fun v hv ↦ ?_) (fun v hv ↦ ?_) fun v hv ↦ ?_
      · have := hP v hv
        omega
      · have := hP v hv
        omega
      · have := hQ v hv
        omega
      · have := hQ v hv
        omega
  obtain ⟨v, hv, w, hw, h⟩ := key
  exact ⟨v, hv, w, hQY hw, h⟩

theorem fin_add_two (k : Fin 2) : k + 1 + 1 = k := by
  fin_cases k <;> rfl

/-- **Gluing a leg.** -/
theorem Model.glue_leg (hJ : Model J a b c L R) {κ : ℝ} (hglue : Glues J hq κ (8 * L : ℕ) R)
    {D : Finset Pt} {E E' B₁ B₂ : Set Pt} {Q : Leg} {g : ℤ} (hτ : Q.τ = 1 ∨ Q.τ = -1)
    (hτ' : Q.τ' = 1 ∨ Q.τ' = -1) (hcd : Q.c ≤ Q.d + L) (hE : E ⊆ E')
    (hball : ∀ x ∈ Q.pts, ∀ y, (∀ i, |y i - x i| ≤ (R : ℤ)) → y ∈ E') (hE' : E' ⊆ D)
    (hB₁ : B₁ ⊆ E) (h₁ : ∀ x ∈ B₁, Q.τ' * x (Q.k + 1) < Q.c ∨ Q.τ * x Q.k ≤ g)
    (h₂ : ∀ y ∈ B₂, Q.d + L ≤ Q.τ' * y (Q.k + 1) ∧ g < Q.τ * y Q.k)
    (hY : ∀ z ∈ E, Q.c ≤ Q.τ' * z (Q.k + 1) → Q.τ * z Q.k ≤ g ∨ (g + L < Q.τ * z Q.k ∧
      Q.s + 2 * L < Q.τ * z Q.k ∧ Q.τ * z Q.k < Q.e - 2 * L))
    (hfar : ∀ x ∈ Q.en L, ∀ y ∈ E, ∃ i, (8 * L : ℕ) < |x i - y i|)
    (hfar' : ∀ x ∈ Q.pts, ∀ y ∈ B₁, ∃ i, (R : ℤ) < |x i - y i|) :
    pr J hq D (fun ω ↦ ¬ Meet E' B₁ (Q.en L) ω) ≤
      pr J hq D (fun ω ↦ ¬ Meet E B₁ B₂ ω) + 4 * pr J hq D (fun ω ↦ ¬ Q.Cr L ω) ^ κ := by
  refine (pr_mono fun ω _ h ↦ ?_).trans (pr_or_le.trans (add_le_add_right (hglue D Q.pts E E'
    (Q.en L) B₁ B₂ (fun x hx ↦ hx.1) hB₁ (fun x hx y hy ↦ lt_dist_iff.mpr (hfar x hx y hy))
    (fun x hx y hy ↦ lt_dist_iff.mpr (hfar' x hx y hy))
    (fun x hx ↦ hball x hx x fun i ↦ by rw [sub_self, abs_zero]; positivity) hE hE'
    (fun x hx y hy ↦ hball x hx y (dist_le_iff.mp hy)) (fun ω ↦ Q.Cr L ω)
    fun ω hω hP Y hY' x hx y hy hxY hyY hxy ↦ ?_) _))
  · by_contra! h'
    obtain ⟨x, hx, y, hy, h₃⟩ := h'.2 h'.1
    exact h ⟨y, hy, x, hx, h₃.symm⟩
  · obtain ⟨p, hp, p', hp', hpp⟩ := hP
    have hsteps : Steps L Y x y := by
      clear hyY hy
      induction hxy with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ⟨h.1, h.2.1, hJ.range _ _ h.2.2⟩
    let P : Set Pt := {z | Conn Q.pts ω p' z}
    have hPQ : P ⊆ Q.pts := fun z hz ↦ Conn.mem hz hp'.1
    obtain ⟨z, hz, w, hw, hzw⟩ := close_of_cross (k := Q.k + 1) (τ := Q.τ') (τ' := Q.τ) (P := P)
      (Y := Y) (p := p) (p' := p') (s := Q.s) (e := Q.e) (c := Q.c) (d := Q.d) (g := g) hJ.one_le
      hτ' hτ hsteps hyY (by rw [fin_add_two]; exact h₁ x hx) (h₂ y hy).1
      (by rw [fin_add_two]; exact (h₂ y hy).2) hcd
      (fun z hz h ↦ by rw [fin_add_two]; exact hY z (hY' hz) h)
      (fun z hz ↦ (hPQ hz).2.2)
      ((hpp.symm.steps (hJ.short hω) fun w hw ↦ hw).symm) hpp.symm .refl
      (by rw [fin_add_two]; exact hp.2) (by rw [fin_add_two]; exact hp'.2)
    exact ⟨p', hp', z, hz, w, hw, dist_le_iff.mpr fun i ↦ (hzw i).trans (by push_cast; omega)⟩

end StatMech.FKDomain
