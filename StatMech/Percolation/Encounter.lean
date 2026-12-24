module

public import StatMech.CMR.Coalescence

/-! The deterministic part of the Burton–Keane encounter-box argument.
Count boxes separating three terminals, then use the outer vertex boundary
as the terminal set. -/
@[expose] public section
noncomputable section
open SimpleGraph
namespace StatMech.CMR.BK

variable {V I : Type*} {G H : SimpleGraph V} {B C T : Finset V} {x y z t : V}

/-- Paths inside the box survive deletion of any disjoint finite set. -/
def ConnectedInside (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ C : Finset V, Disjoint B C → (exterior G C).Reachable x y

namespace Encounter
open Finset

/-- At least one vertex of the box is reachable. -/
def Hits (G : SimpleGraph V) (B : Finset V) (t : V) : Prop :=
  ∃ b ∈ B, G.Reachable t b

/-- No two exterior components cover the active terminals. -/
def Separates (G : SimpleGraph V) (B T : Finset V) : Prop :=
  ∀ x y, ∃ z ∈ T, Hits G B z ∧ ¬ (exterior G B).Reachable z x ∧ ¬ (exterior G B).Reachable z y

theorem Hits.trans (h : Hits G B x) (hxy : G.Reachable y x) : Hits G B y := by
  obtain ⟨b, hb, hr⟩ := h
  exact ⟨b, hb, hxy.trans hr⟩

theorem exterior_mono (h : B ⊆ C) : exterior G C ≤ exterior G B :=
  fun _ _ hxy ↦ ⟨hxy.1, fun hx ↦ hxy.2.1 (h hx), fun hy ↦ hxy.2.2 (h hy)⟩

theorem Hits.reachable (hx : Hits (exterior G C) B x) (hy : Hits (exterior G C) B y)
    (hc : ConnectedInside G B) (hd : Disjoint B C) : (exterior G C).Reachable x y := by
  obtain ⟨b, hb, hr⟩ := hx
  obtain ⟨b', hb', hr'⟩ := hy
  exact hr.trans ((hc b hb b' hb' C hd).trans hr'.symm)

/-- Follow a path to the first of two disjoint boxes. -/
theorem Hits.either (h : Hits G B t) (hd : Disjoint B C) :
    Hits (exterior G C) B t ∨ Hits (exterior G B) C t := by
  classical
  obtain ⟨b, hb, hr⟩ := h
  rcases last_exit le_rfl hr.symm (B ∪ C) with ht | ⟨hne, _⟩ | ⟨u, ⟨hu, v, hv, he⟩, hur⟩
  · rcases mem_union.mp ht with ht | ht
    · exact .inl ⟨t, ht, .rfl⟩
    · exact .inr ⟨t, ht, .rfl⟩
  · exact False.elim (hne (mem_union_left _ hb))
  · rcases mem_union.mp hv with hv | hv
    · have huC : u ∉ C := fun h ↦ hu (mem_union_right _ h)
      have hvC : v ∉ C := disjoint_left.mp hd hv
      exact .inl ⟨v, hv, (hur.symm.mono (exterior_mono subset_union_right)).trans
        (Adj.reachable ⟨he.symm, huC, hvC⟩)⟩
    · have huB : u ∉ B := fun h ↦ hu (mem_union_left _ h)
      have hvB : v ∉ B := disjoint_left.mp hd.symm hv
      exact .inr ⟨v, hv, (hur.symm.mono (exterior_mono subset_union_left)).trans
        (Adj.reachable ⟨he.symm, huB, hvB⟩)⟩

/-- A terminal whose removal destroys separation must be alone in its piece. -/
theorem Separates.essential [DecidableEq V] (h : Separates G B (insert t T))
    (hn : ¬ Separates G B T) :
    Hits G B t ∧ ∀ u ∈ T, ¬ (exterior G B).Reachable t u := by
  unfold Separates at hn
  push Not at hn
  obtain ⟨x, y, hxy⟩ := hn
  obtain ⟨z, hz, hh, hx, hy⟩ := h x y
  rcases mem_insert.mp hz with rfl | hmem
  · refine ⟨hh, fun u hu htu ↦ ?_⟩
    have ha := hh.trans (htu.symm.mono (exterior_le G B))
    exact hy (htu.trans (hxy u hu ha (fun hux ↦ hx (htu.trans hux))))
  · exact False.elim (hy (hxy z hmem hh hx))

/-- If another box is in the singleton piece, the rest of its active terminals
are all linked through the first box, so the other box cannot separate three. -/
theorem Separates.excludes [DecidableEq V] (h : Separates G B (insert t T))
    (hn : ¬ Separates G B T) (hc : ConnectedInside G B) (hc' : ConnectedInside G C)
    (hd : Disjoint B C) (ht : Hits (exterior G B) C t) :
    ¬ Separates G C (insert t T) := by
  obtain ⟨⟨b, hb, _⟩, he⟩ := h.essential hn
  intro h'
  obtain ⟨z, hz, hh, hzt, hzb⟩ := h' t b
  rcases mem_insert.mp hz with rfl | hmem
  · exact hzt .rfl
  rcases hh.either hd.symm with hr | hr
  · exact he z hmem (ht.reachable hr hc' hd.symm)
  · exact hzb (hr.reachable ⟨b, hb, .rfl⟩ hc hd)

theorem Separates.pair [DecidableEq V] (h : Separates G B (insert t T))
    (h' : Separates G C (insert t T)) (hc : ConnectedInside G B) (hc' : ConnectedInside G C)
    (hd : Disjoint B C) :
    Separates G B T ∨ Separates G C T := by
  by_contra! hn
  rcases (h.essential hn.1).1.either hd with ht | ht
  · exact h'.excludes hn.2 hc' hc hd.symm ht h
  · exact h.excludes hn.1 hc hc' hd ht h'

theorem count [Nonempty V] (S : Finset I) (B : I → Finset V) (T : Finset V)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i ∈ S, ConnectedInside G (B i)) (he : ∀ i ∈ S, Separates G (B i) T) :
    S.card ≤ T.card := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x⟩ : Nonempty V := inferInstance
    have h : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      obtain ⟨z, hz, _⟩ := he i hi x x
      exact notMem_empty z hz
    simp [h]
  | @insert t T ht ih =>
    let p := fun i ↦ Separates G (B i) T
    have hgood : (S.filter p).card ≤ T.card := by
      apply ih
      · exact fun i hi j hj ↦ hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      · exact fun i hi ↦ hc i (mem_filter.mp hi).1
      · exact fun _ hi ↦ (mem_filter.mp hi).2
    have hbad : (S.filter (fun i ↦ ¬ p i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi, hni⟩ := mem_filter.mp hi
      obtain ⟨hj, hnj⟩ := mem_filter.mp hj
      by_contra hij
      exact ((he i hi).pair (he j hj) (hc i hi) (hc j hj) (hd i hi j hj hij)).elim hni hnj
    rw [card_insert_of_notMem ht, ← card_filter_add_card_filter_not (s := S) p]
    exact Nat.add_le_add hgood hbad

theorem hits_of_split (hx : InfiniteAt (exterior G B) x) (hxy : G.Reachable x y)
    (hne : ¬ (exterior G B).Reachable x y) : Hits G B x := by
  rcases last_exit le_rfl hxy.symm B with h | ⟨_, h⟩ | ⟨u, ⟨_, b, hb, he⟩, hur⟩
  · exact False.elim (hx.notMem h)
  · exact False.elim (hne h.symm)
  · exact ⟨b, hb, (hur.symm.mono (exterior_le G B)).trans he.symm.reachable⟩

/-- Every infinite piece touching the box also meets the outer boundary. -/
theorem terminal (hG : G ≤ H) {D : Finset V} (hD : B ⊆ D)
    (hT : ∀ u, Boundary H D u → u ∈ T)
    (hx : InfiniteAt (exterior G B) x) (hh : Hits G B x) :
    ∃ u ∈ T, Hits G B u ∧ (exterior G B).Reachable x u := by
  obtain ⟨v, hv, hvD⟩ := hx.exists_notMem_finite D.finite_toSet
  have hxv : (exterior G B).Reachable x v := hv
  obtain ⟨b, hb, hxb⟩ := hh
  have hbv := hxb.symm.trans (hxv.mono (exterior_le G B))
  rcases last_exit hG hbv D with h | ⟨h, _⟩ | ⟨u, hu, huv⟩
  · exact False.elim (hvD h)
  · exact False.elim (h (hD hb))
  · exact ⟨u, hT u hu, ⟨b, hb, (huv.mono (exterior_le G D)).trans hbv.symm⟩,
      hxv.trans (huv.symm.mono (exterior_mono hD))⟩

/-- A box that splits a component into three infinite pieces separates every set of terminals
that meets each infinite piece touching the box. -/
theorem separates_of_terminals (he : ¬ TwoEnds G B)
    (h : ∀ v, InfiniteAt (exterior G B) v → Hits G B v →
      ∃ u ∈ T, Hits G B u ∧ (exterior G B).Reachable v u) : Separates G B T := by
  unfold TwoEnds at he
  push Not at he
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, h₁, h₂, h₃⟩ := he
  intro a b
  have witness (v : V) (hv : InfiniteAt (exterior G B) v) (hh : Hits G B v)
      (ha : ¬ (exterior G B).Reachable v a) (hb : ¬ (exterior G B).Reachable v b) :
      ∃ u ∈ T, Hits G B u ∧ ¬ (exterior G B).Reachable u a ∧ ¬ (exterior G B).Reachable u b := by
    obtain ⟨u, hu, hh', hvu⟩ := h v hv hh
    exact ⟨u, hu, hh', fun h ↦ ha (hvu.trans h), fun h ↦ hb (hvu.trans h)⟩
  have wx := witness x hx (hits_of_split hx hxy h₁)
  have wy := witness y hy (hits_of_split hy hyz h₂)
  have wz := witness z hz (hits_of_split hz hyz.symm (fun h ↦ h₂ h.symm))
  by_cases hxa : (exterior G B).Reachable x a
  · have hya := fun h ↦ h₁ (hxa.trans (Reachable.symm h))
    by_cases hyb : (exterior G B).Reachable y b
    · exact wz (fun h ↦ h₃ (hxa.trans h.symm)) (fun h ↦ h₂ (hyb.trans h.symm))
    · exact wy hya hyb
  by_cases hxb : (exterior G B).Reachable x b
  · have hyb := fun h ↦ h₁ (hxb.trans (Reachable.symm h))
    by_cases hya : (exterior G B).Reachable y a
    · exact wz (fun h ↦ h₂ (hya.trans h.symm)) (fun h ↦ h₃ (hxb.trans h.symm))
    · exact wy hya hyb
  exact wx hxa hxb

theorem separates_of_not_twoEnds (hG : G ≤ H) {D : Finset V} (hD : B ⊆ D)
    (hT : ∀ u, Boundary H D u → u ∈ T) (he : ¬ TwoEnds G B) : Separates G B T :=
  separates_of_terminals he fun _ ↦ terminal hG hD hT

end Encounter

/-- Pairwise disjoint, internally connected boxes whose removal splits some full
component into at least three infinite pieces are bounded by the boundary size. -/
theorem encounter_bound (hG : G ≤ H) (S : Finset I) (B : I → Finset V) (D T : Finset V)
    (hD : ∀ i ∈ S, B i ⊆ D) (hT : ∀ x, Boundary H D x → x ∈ T)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i ∈ S, ConnectedInside G (B i)) (he : ∀ i ∈ S, ¬ TwoEnds G (B i)) :
    S.card ≤ T.card := by
  cases isEmpty_or_nonempty V with
  | inl hv =>
    have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      he i hi (fun x ↦ isEmptyElim x)
    simp [h]
  | inr hv =>
    exact Encounter.count S B T hd hc fun i hi ↦
      Encounter.separates_of_not_twoEnds hG (hD i hi) hT (he i hi)

end StatMech.CMR.BK
