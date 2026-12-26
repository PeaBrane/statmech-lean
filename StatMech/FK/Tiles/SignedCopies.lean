module

public import StatMech.FK.Tiles.Stencil

/-!
# Distant charges at the leaves of a scheme

Count points whose charge is outside the set of root charges and their negatives. The count
vanishes at the root. At every cut or extraction both child counts are nonnegative and their
sum vanishes, so neither child can introduce a new charge.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

/-- Every distant charge in a leaf term is a root charge up to sign. Extractions must have
nonempty children and preserve regularity and the counts of points and marks under reflection. -/
theorem Scheme.signedCopies {M : ℕ} [NeZero M] {lam : ℝ} {r J : ℕ} {D : Diagram M}
    {Ext : Comb M → ℝ → Comb M → Comb M → Prop} {N : Comb M} {e : ℝ} {L : List (ℝ × Comb M)}
    {β : Diagram M → ℝ}
    (hs : Scheme r Ext N e L) (hc : Real.cos lam ≠ 0) (hn : N ≠ [])
    (hb : ∀ p ∈ N, ‖p.1‖ ≤ 1) (hr : Ready lam J r D N β)
    (he : ∀ N e A B, Ext N e A B → A ≠ [] ∧ B ≠ [] ∧
      (∀ p ∈ A ++ B, p.2.Regular r ∧ ‖p.1‖ ≤ 1) ∧
      ∀ p ∈ N, ∀ p₁ ∈ A, ∀ p₂ ∈ B,
      (∀ x, p₁.2.pointCount x + p₂.2.pointCount x = p.2.pointCount x + p.2.pointCount (-x) ∧
        p₁.2.pointCount (-x) = p₁.2.pointCount x ∧ p₂.2.pointCount (-x) = p₂.2.pointCount x) ∧
      ∀ w w', p₁.2.markCount lam w w' + p₂.2.markCount lam w w' =
          p.2.markCount lam w w' + p.2.markCount lam w' w ∧
        p₁.2.markCount lam w' w = p₁.2.markCount lam w w' ∧
        p₂.2.markCount lam w' w = p₂.2.markCount lam w w') :
    ∀ q ∈ L, ∀ p ∈ q.2, ∀ w, p.2.Point w →
      ∃ v, D.Point v ∧ (p.2.charge w = D.charge v ∨ p.2.charge w = -D.charge v) := by
  let copy (x : ℝ) := ∃ v, D.Point v ∧ (x = D.charge v ∨ x = -D.charge v)
  let h (x : ℝ) : ℝ := if copy x then 0 else 1
  have hh (x : ℝ) : 0 ≤ h x := by unfold h; split <;> simp
  let clean (A : Comb M) := A ≠ [] ∧ Uniform lam r (fun _ ↦ 0) h A 0 0
  have root : clean N := by
    have h₁ : ∑ v with D.Point v, h (D.charge v) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_left (show copy (D.charge v) from
        ⟨v, (mem_filter.mp hv).2, Or.inl rfl⟩)
    have h₂ : ∑ v with D.Point v, h (-D.charge v) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_left (show copy (-D.charge v) from
        ⟨v, (mem_filter.mp hv).2, Or.inr rfl⟩)
    refine ⟨hn, ?_⟩
    simpa only [h₁, h₂, mul_zero, add_zero] using hr.uniform hc hb (fun _ ↦ 0) h
  have nonneg {A : Comb M} {u : ℝ} (ha : A ≠ [])
      (hU : Uniform lam r (fun _ ↦ 0) h A u u) : 0 ≤ u := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil A ha
    rw [← (hU p hp).2.1, total, sum_const_zero, zero_add]
    exact sum_nonneg fun _ _ ↦ hh _
  have children {A B : Comb M} (ha : A ≠ []) (hb : B ≠ [])
      (hsum : ∃ a b, a + b = (0 : ℝ) + 0 ∧ Uniform lam r (fun _ ↦ 0) h A a a ∧
        Uniform lam r (fun _ ↦ 0) h B b b) : clean A ∧ clean B := by
    obtain ⟨a, b, hab, ha', hb'⟩ := hsum
    rw [add_zero, add_eq_zero_iff_of_nonneg (nonneg ha ha') (nonneg hb hb')] at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact ⟨⟨ha, ha'⟩, hb, hb'⟩
  suffices leaves : ∀ q ∈ L, clean q.2 by
    intro q hq p hp w hw
    have hz := ((leaves q hq).2 p hp).2.1
    rw [total, sum_const_zero, zero_add, sum_eq_zero_iff_of_nonneg fun _ _ ↦ hh _] at hz
    have hw' := hz w (mem_filter.mpr ⟨mem_univ _, hw⟩)
    change copy (p.2.charge w)
    by_contra hbad
    simp [h, hbad] at hw'
  clear hn hb hr
  induction hs with
  | leaf N =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact root
  | @cut N A B _ _ _ _ axis k hN hk hA hB _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil N root.1
    obtain ⟨a, ha, b, hb, -⟩ := mem_join_iff.mp (hN.mem_iff.mp hp)
    have ha' : A.join axis k (A.reflect axis k) ≠ [] :=
      List.ne_nil_of_mem (mem_join_iff.mpr ⟨a, ha, _, mem_reflect_iff.mpr ⟨a, ha, rfl⟩, rfl⟩)
    have hb' : (B.reflect axis k).join axis k B ≠ [] :=
      List.ne_nil_of_mem (mem_join_iff.mpr ⟨_, mem_reflect_iff.mpr ⟨b, hb, rfl⟩, b, hb, rfl⟩)
    obtain ⟨h₁, h₂⟩ := children ha' hb' (root.2.cut hN root.1 hk hA hB)
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact (List.mem_append.mp ht).elim (ih₁ h₁ t) (ih₂ h₂ t)
  | extract hx _ _ ih₁ ih₂ =>
    obtain ⟨ha, hb, hreg, hcount⟩ := he _ _ _ _ hx
    obtain ⟨h₁, h₂⟩ := children ha hb
      (Uniform.extract (g₀ := fun _ ↦ 0) root.2 root.1 ha hb hreg hcount)
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact (List.mem_append.mp ht).elim (ih₁ h₁ t) (ih₂ h₂ t)

end StatMech.Tiles.Diagram
