module

public import StatMech.Percolation.HalfSpace.Pieces
public import StatMech.Percolation.EncounterDensity

/-!
# Trifurcation sets: opening, relabelling, measurability

A finite set `F` is a trifurcation set of a graph if it is connected inside the graph and its
removal leaves at least three infinite pieces of one component. If `F` meets three infinite
components and one adds edges at `F` until `F` is connected, then `F` becomes a trifurcation set.
-/

@[expose] public section
noncomputable section
open SimpleGraph

namespace StatMech.CMR.BK

variable {V : Type*} {G G' H : SimpleGraph V} {F W : Finset V}

/-- `F` is connected inside `G`, and its removal leaves three infinite pieces of one component. -/
def Trifurcation (G : SimpleGraph V) (F : Finset V) : Prop :=
  ConnectedInside G F ∧ ¬ TwoEnds G F

/-- At least three infinite components meet `F`. -/
def MeetsThree (G : SimpleGraph V) (F : Finset V) : Prop :=
  ∃ x ∈ F, ∃ y ∈ F, ∃ z ∈ F, (InfiniteAt G x ∧ InfiniteAt G y ∧ InfiniteAt G z) ∧
    ¬ G.Reachable x y ∧ ¬ G.Reachable y z ∧ ¬ G.Reachable x z

theorem exterior_comm (G : SimpleGraph V) (B C : Finset V) :
    exterior (exterior G B) C = exterior (exterior G C) B := by
  ext x y
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem exterior_mono_left (h : G ≤ G') (B : Finset V) : exterior G B ≤ exterior G' B :=
  fun _ _ hxy ↦ ⟨h hxy.1, hxy.2⟩

/-- The removal of a set that is disjoint from `F` does not affect connections inside `F`. -/
theorem connectedInside_exterior (h : ConnectedInside G F) (hd : Disjoint F W) :
    ConnectedInside (exterior G W) F := by
  classical
  intro x hx y hy C hC
  refine (h x hx y hy (W ∪ C) (Finset.disjoint_union_right.mpr ⟨hd, hC⟩)).mono ?_
  exact fun a b hab ↦ ⟨⟨hab.1, fun h ↦ hab.2.1 (Finset.mem_union_left _ h),
    fun h ↦ hab.2.2 (Finset.mem_union_left _ h)⟩, fun h ↦ hab.2.1 (Finset.mem_union_right _ h),
    fun h ↦ hab.2.2 (Finset.mem_union_right _ h)⟩

/-- Opening a set that meets three infinite components makes it a trifurcation set. -/
theorem MeetsThree.trifurcation [H.LocallyFinite] (h : MeetsThree G F) (hG : G ≤ H)
    (hG' : G ≤ G') (he : exterior G' F = exterior G F) (hc : ConnectedInside G' F) :
    Trifurcation G' F := by
  obtain ⟨x, hx, y, hy, z, hz, ⟨ix, iy, iz⟩, nxy, nyz, nxz⟩ := h
  obtain ⟨a, ha, hxa⟩ := ix.arm hG hx
  obtain ⟨b, hb, hyb⟩ := iy.arm hG hy
  obtain ⟨c, hc', hzc⟩ := iz.arm hG hz
  have apart {u v p q : V} (hu : G.Reachable u p) (hv : G.Reachable v q)
      (hn : ¬ G.Reachable u v) : ¬ (exterior G' F).Reachable p q := by
    rw [he]
    exact fun h ↦ hn (hu.trans ((h.mono (exterior_le G F)).trans hv.symm))
  have link {u v p q : V} (hu : G.Reachable u p) (hv : G.Reachable v q) (huF : u ∈ F)
      (hvF : v ∈ F) : G'.Reachable p q :=
    ((hu.mono hG').symm.trans ((hc u huF v hvF ∅ (Finset.disjoint_empty_right _)).mono
      (exterior_le G' ∅))).trans (hv.mono hG')
  refine ⟨hc, fun ht ↦ ?_⟩
  rcases ht a b c (he ▸ ha.2) (he ▸ hb.2) (he ▸ hc'.2) (link hxa hyb hx hy)
    (link hyb hzc hy hz) with h | h | h
  · exact apart hxa hyb nxy h
  · exact apart hyb hzc nyz h
  · exact apart hxa hzc nxz h

/-! ## Relabelling the vertices -/

section Relabel

variable (e : V ≃ V)

theorem exterior_comap : exterior (G.comap e) F = (exterior G (F.map e.toEmbedding)).comap e := by
  ext x y
  simp [exterior]

theorem reachable_comap {x y : V} : (G.comap e).Reachable x y ↔ G.Reachable (e x) (e y) :=
  (Iso.reachable_iff (φ := Iso.comap e G)).symm

theorem infiniteAt_comap {x : V} : InfiniteAt (G.comap e) x ↔ InfiniteAt G (e x) :=
  (InvariantTail.infiniteAt_iff (Iso.comap e G) x).symm

theorem twoEnds_comap : TwoEnds (G.comap e) F ↔ TwoEnds G (F.map e.toEmbedding) := by
  simp only [TwoEnds, exterior_comap, reachable_comap, infiniteAt_comap]
  exact ⟨fun h x y z ↦ by simpa using h (e.symm x) (e.symm y) (e.symm z), fun h x y z ↦ h _ _ _⟩

theorem connectedInside_comap :
    ConnectedInside (G.comap e) F ↔ ConnectedInside G (F.map e.toEmbedding) := by
  constructor
  · intro h x hx y hy C hC
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨C', rfl⟩ : ∃ C', C = C'.map e.toEmbedding :=
      ⟨C.map e.symm.toEmbedding, by ext; simp⟩
    have h := h x' hx' y' hy' C' ((Finset.disjoint_map _).mp hC)
    rwa [exterior_comap, reachable_comap] at h
  · intro h x hx y hy C hC
    rw [exterior_comap, reachable_comap]
    exact h _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy) _
      ((Finset.disjoint_map _).mpr hC)

theorem trifurcation_comap : Trifurcation (G.comap e) F ↔ Trifurcation G (F.map e.toEmbedding) :=
  and_congr (connectedInside_comap e) (not_congr (twoEnds_comap e))

theorem meetsThree_comap : MeetsThree (G.comap e) F ↔ MeetsThree G (F.map e.toEmbedding) := by
  simp only [MeetsThree, reachable_comap, infiniteAt_comap, Finset.mem_map,
    exists_exists_and_eq_and, Equiv.coe_toEmbedding]

end Relabel

/-! ## Measurability -/

section Measurable

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] [Countable V] {G : Ω → SimpleGraph V}

theorem measurableSet_trifurcation (hG : ∀ x y, MeasurableSet {ω | (G ω).Adj x y})
    (F : Finset V) : MeasurableSet {ω | Trifurcation (G ω) F} :=
  ((measurable_connectedInside hG F).and (measurable_twoEnds hG F).not).setOf

theorem measurableSet_meetsThree (hG : ∀ x y, MeasurableSet {ω | (G ω).Adj x y})
    (F : Finset V) : MeasurableSet {ω | MeetsThree (G ω) F} := by
  refine Measurable.setOf (Measurable.exists fun x ↦ measurable_const.and <|
    Measurable.exists fun y ↦ measurable_const.and <| Measurable.exists fun z ↦
    measurable_const.and ?_)
  exact ((measurable_infiniteAt hG x).and ((measurable_infiniteAt hG y).and
    (measurable_infiniteAt hG z))).and ((measurable_reachable hG x y).not.and
    ((measurable_reachable hG y z).not.and (measurable_reachable hG x z).not))

end Measurable

end StatMech.CMR.BK
