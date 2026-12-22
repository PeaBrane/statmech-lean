module

public import StatMech.CMR.CompactLimit
public import StatMech.CMR.Periodic

/-! The blue cluster of a lattice site and the blue cluster of its projection to a finite volume.
They have the same finite shape as soon as the volume represents the shape and its neighbors
without identifications. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.CMR.OrderImbalance
open Canonical

variable {V : Type*}

/-- The blue bit of a pair of sites, symmetrized as in the graph `Canonical.b`. -/
def blueBit (x y : V) (ω : Config V) : Bool := ω.2 x y && ω.2 y x

theorem reach_iff {H : SimpleGraph V} [H.LocallyFinite] {ω : Config V} (h : b ω ≤ H) (o y : V) :
    Relation.ReflTransGen (fun i j ↦ j ∈ H.neighborFinset i ∧ blueBit i j ω = true) o y ↔
      (b ω).Reachable o y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have he : (fun i j ↦ j ∈ H.neighborFinset i ∧ blueBit i j ω = true) = (b ω).Adj := by
    funext i j
    apply propext
    simp only [SimpleGraph.mem_neighborFinset, blueBit, Bool.and_eq_true]
    exact ⟨fun hi ↦ ⟨hi.1.ne, hi.2⟩, fun hi ↦ ⟨h hi, hi.2⟩⟩
  rw [he]

/-- A shape event of the abstract data says that the blue component is this set. -/
theorem mem_blueShape {H : SimpleGraph V} [H.LocallyFinite] {ω : Config V} (h : b ω ≤ H) (o : V)
    (A : Finset V) : ω ∈ blueShape o (fun x ↦ H.neighborFinset x) blueBit A ↔
      ∀ y, (b ω).Reachable o y ↔ y ∈ A := by
  simp only [blueShape, Set.mem_ofPred_eq, reach_iff h, Set.ext_iff, Finset.mem_coe]

variable {F : LocalVolume V} {H : SimpleGraph V} {K A : Finset V} {o : V}

theorem linked_of_reachable (B : Finset F.E) {x y : V} (h : (F.graph H B).Reachable x y) :
    F.G.Linked B (F.π x) (F.π y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hz ih =>
    obtain ⟨_, e, he, h | h⟩ := hz
    · exact ih.trans (h.1 ▸ h.2 ▸ F.G.edge_linked B he)
    · exact ih.trans (h.1 ▸ h.2 ▸ (F.G.edge_linked B he).symm)

/-- The projection of a set closed under blue steps is closed under the open edges. -/
private theorem compatible_image (hF : F.Faithful H K) (B : Finset F.E) {P : V → Prop}
    (hK : ∀ x, P x → x ∈ K) (hs : ∀ x y, P x → (F.graph H B).Adj x y → P y) :
    F.G.Compatible B fun t ↦ ∃ x, P x ∧ F.π x = t := by
  intro e he
  apply propext
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, ha, hy⟩ := hF.lift x (hK x hx) e (.inl h.symm)
    have hp := hs x y hx ⟨ha, e, he, hy⟩
    rcases hy with hy | hy
    · exact ⟨y, hp, hy.2.symm⟩
    · exact ⟨x, hx, hy.1.symm⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, ha, hy⟩ := hF.lift x (hK x hx) e (.inr h.symm)
    have hp := hs x y hx ⟨ha, e, he, hy⟩
    rcases hy with hy | hy
    · exact ⟨x, hx, hy.1.symm⟩
    · exact ⟨y, hp, hy.2.symm⟩

/-- The lattice component is `A` exactly when the component in the volume is its projection. -/
theorem component_iff (hF : F.Faithful H K) (ho : o ∈ A) (hA : A ⊆ K)
    (hN : ∀ x ∈ A, ∀ y, H.Adj x y → y ∈ K) (B : Finset F.E) :
    (∀ y, (F.graph H B).Reachable o y ↔ y ∈ A) ↔
      ∀ t, F.G.Linked B (F.π o) t ↔ t ∈ A.image F.π := by
  have ha {x y} : (F.graph H B).Reachable o x → (F.graph H B).Adj x y →
      (F.graph H B).Reachable o y := fun h h' ↦ h.trans h'.reachable
  constructor
  · intro h t
    constructor
    · intro ht
      have hc := compatible_image hF B (P := (· ∈ A)) (fun _ hx ↦ hA hx)
        (fun x y hx hy ↦ (h y).mp (ha ((h x).mpr hx) hy))
      have hi := (F.G.eq_of_compatible B hc ht).mp ⟨o, ho, rfl⟩
      simpa using hi
    · intro ht
      obtain ⟨a, haA, rfl⟩ := mem_image.mp ht
      exact linked_of_reachable B ((h a).mpr haA)
  · intro h
    have hsub (y) (hy : (F.graph H B).Reachable o y) : y ∈ A := by
      have hy' := hy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => exact ho
      | @tail x z hx hz ih =>
        have hxA := ih ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hx)
        obtain ⟨a, haA, he⟩ := mem_image.mp ((h _).mp (linked_of_reachable B hy'))
        exact hF.inj (hA haA) (hN x hxA z hz.1) he ▸ haA
    refine fun y ↦ ⟨hsub y, fun hy ↦ ?_⟩
    have hc := compatible_image hF B (P := fun x ↦ (F.graph H B).Reachable o x)
      (fun x hx ↦ hA (hsub x hx)) (fun _ _ hx hy ↦ ha hx hy)
    obtain ⟨x, hx, he⟩ := (F.G.eq_of_compatible B hc
      ((h (F.π y)).mpr (mem_image_of_mem _ hy))).mp ⟨o, .refl _, rfl⟩
    exact hF.inj (hA (hsub x hx)) (hA hy) he ▸ hx

/-- In a faithful volume a shape event of the encoded configuration is a cluster event of the
finite network. -/
theorem encode_mem_blueShape [H.LocallyFinite] (hF : F.Faithful H K) (ho : o ∈ A) (hA : A ⊆ K)
    (hN : ∀ x ∈ A, ∀ y, H.Adj x y → y ∈ K) (r : V → Bool) (B : Finset F.E) :
    encode r (F.graph H B) ∈ blueShape o (fun x ↦ H.neighborFinset x) blueBit A ↔
      ∀ t, F.G.Linked B (F.π o) t ↔ t ∈ A.image F.π := by
  rw [mem_blueShape (by rw [b_encode]; exact fun _ _ h ↦ h.1), b_encode,
    component_iff hF ho hA hN]

end StatMech.CMR.OrderImbalance
