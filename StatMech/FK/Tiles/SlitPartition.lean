module

public import StatMech.FK.Tiles.SlitEndpoints
public import StatMech.FK.Tiles.ShellSurface

/-!
# Slit multiplicities after retaining and reflecting one side

Count the interval indices before mapping them to priced occurrences. This preserves
multiplicity even when prices coincide or vanish. The same interval label determines
both tips and the fragment, including the reflection parity of their gap sites.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} {R S : Finset (WallInterval M)} {s : WallInterval M}
  {m : Flag M → Flag M} {L : WallInterval M → SlitCopy M}

namespace SlitCopy

/-- Keep direct labels. A reflected interval inherits the label of its unique retained
preimage, with the parity flipped. Only values on the doubled family matter. -/
def child (R : Finset (WallInterval M)) (m : Flag M → Flag M)
    (L : WallInterval M → SlitCopy M) (s : WallInterval M) : SlitCopy M :=
  if h : ∃ t ∈ R, t.reflected m = s then (L h.choose).flip else L s

theorem child_direct (hd : Disjoint R (R.image (·.reflected m))) (hs : s ∈ R) :
    child R m L s = L s := by
  exact dite_eq_right fun h ↦ disjoint_left.mp hd hs (mem_image.mpr h)

theorem child_reflected (hi : Set.InjOn (WallInterval.reflected · m) R) (hs : s ∈ R) :
    child R m L (s.reflected m) = (L s).flip := by
  have h : ∃ t ∈ R, t.reflected m = s.reflected m := ⟨s, hs, rfl⟩
  rw [child, dite_eq_left h, hi h.choose_spec.1 hs h.choose_spec.2]

end SlitCopy

namespace CopyRecord.Census

open FeatureCopy SlitCopy

-- The index is either a slit or a slit paired with one of its two traversal directions.
private theorem doubled_perm {α : Type} {A B C : Finset α} (g : α → α)
    {f f' : α → FeatureCopy M (Flag M)} {cs : List (FeatureCopy M (Flag M))}
    {test : FeatureLog M → Bool} (hp : cs.Perm (A.toList.map f))
    (hb : B ⊆ A) (ht : ∀ i ∈ A, test (f i).tag ↔ i ∈ B)
    (hc : ∀ i, i ∈ C ↔ i ∈ B ∨ ∃ j ∈ B, g j = i)
    (hi : Set.InjOn g B) (hd : ∀ i ∈ B, g i ∉ B)
    (h₁ : ∀ i ∈ B, f' i = f i) (h₂ : ∀ i ∈ B, f' (g i) = mirrorCopy m (f i)) :
    (doubled (opp ∘ m) m (cs.filter fun x ↦ test x.tag)).Perm (C.toList.map f') := by
  have hs : (A.toList.filter fun i ↦ test (f i).tag).Perm B.toList := by
    refine (List.perm_ext_iff_of_nodup ((nodup_toList A).sublist List.filter_sublist)
      (nodup_toList B)).mpr fun i ↦ ?_
    rw [List.mem_filter, mem_toList, mem_toList]
    exact ⟨fun h ↦ (ht i h.1).mp h.2, fun h ↦ ⟨hb h, (ht i (hb h)).mpr h⟩⟩
  have hx : (cs.filter fun x ↦ test x.tag).Perm (B.toList.map f) := by
    refine (hp.filter _).trans ?_
    rw [List.filter_map]
    exact hs.map f
  have nd := List.Nodup.map_on (f := g)
    (fun _ hx _ hy he ↦ hi (mem_toList.mp hx) (mem_toList.mp hy) he) (nodup_toList B)
  have hu : (B.toList ++ B.toList.map g).Perm C.toList := by
    refine (List.perm_ext_iff_of_nodup ((nodup_toList B).append nd ?_)
      (nodup_toList C)).mpr ?_
    · intro i h h'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'
      exact hd j (mem_toList.mp hj) (mem_toList.mp h)
    · simpa only [List.mem_append, List.mem_map, mem_toList] using fun i ↦ (hc i).symm
  refine (hx.append (hx.map (mirrorCopy m))).trans (List.Perm.trans ?_ (hu.map f'))
  rw [List.map_append, List.map_map, List.map_map]
  exact List.Perm.of_eq (congrArg₂ List.append
    (List.map_congr_left fun i hi ↦ (h₁ i (mem_toList.mp hi)).symm)
    (List.map_congr_left fun i hi ↦ (h₂ i (mem_toList.mp hi)).symm))

variable [NeZero M] {r : ℕ} {E D A : Diagram M} {G : ℝ → ℝ} {T F : Flag M → ℝ}
  {xs ys : List (FeatureLog M)} {z : CopyRecord E D G T F xs} {w : CopyRecord E A G T F ys}
  {test : FeatureLog M → Bool} (h : z.Census r S L) (hm : BankReflection m) (hr : R ⊆ S)
  (hi : Set.InjOn (WallInterval.reflected · m) R) (hd : Disjoint R (R.image (·.reflected m)))

include h hm hr hi hd

/-- Each retained slit contributes two direct tips and their two reflected copies. -/
theorem doubled_tips (ht : ∀ s ∈ S, ∀ b, test ((L s).tipCopy s T b).tag ↔ s ∈ R) :
    (doubled (opp ∘ m) m (z.tips.filter fun x ↦ test x.tag)).Perm
      (((R ∪ R.image (·.reflected m)) ×ˢ (univ : Finset Bool)).toList.map fun p ↦
        (SlitCopy.child R m L p.1).tipCopy p.1 T p.2) := by
  refine doubled_perm (B := R ×ˢ (univ : Finset Bool))
    (fun p ↦ (p.1.reflected m, p.2)) h.tips ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact product_subset_product hr (Subset.refl _)
  · rintro ⟨s, b⟩ hs
    simpa using ht s (mem_product.mp hs).1 b
  · rintro ⟨s, b⟩
    simp
  · intro p hp q hq he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (hi (mem_product.mp hp).1 (mem_product.mp hq).1 h₁) h₂
  · intro p hp hq
    exact disjoint_left.mp hd (mem_product.mp hq).1
      (mem_image.mpr ⟨p.1, (mem_product.mp hp).1, rfl⟩)
  · intro p hp
    rw [child_direct hd (mem_product.mp hp).1]
  · intro p hp
    rw [child_reflected hi (mem_product.mp hp).1, tipCopy_flip hm]

/-- The fragment price travels on the same labeled copy as its two tips. -/
theorem doubled_fragments (hf : ∀ s ∈ S, test ((L s).fragmentCopy s F).tag ↔ s ∈ R) :
    (doubled (opp ∘ m) m (z.fragments.filter fun x ↦ test x.tag)).Perm
      ((R ∪ R.image (·.reflected m)).toList.map fun s ↦
        (SlitCopy.child R m L s).fragmentCopy s F) := by
  refine doubled_perm (WallInterval.reflected · m) h.fragments hr hf (by simp) hi ?_ ?_ ?_
  · exact fun s hs h' ↦ disjoint_left.mp hd h' (mem_image.mpr ⟨s, hs, rfl⟩)
  · intro s hs
    rw [child_direct hd hs]
  · intro s hs
    rw [child_reflected hi hs, fragmentCopy_flip hm]

/-- A filtered and doubled record, as in an axis or diagonal child, has a full census
once the retained intervals and their reflections describe its separated wall. -/
theorem child (ht : ∀ s ∈ S, ∀ b, test ((L s).tipCopy s T b).tag ↔ s ∈ R)
    (hf : ∀ s ∈ S, test ((L s).fragmentCopy s F).tag ↔ s ∈ R)
    (hs : WallInterval.Separated r (R ∪ R.image (·.reflected m)))
    (hw : A.wall = WallInterval.wall (R ∪ R.image (·.reflected m)))
    (wt : w.tips = doubled (opp ∘ m) m (z.tips.filter fun x ↦ test x.tag))
    (wf : w.fragments = doubled (opp ∘ m) m (z.fragments.filter fun x ↦ test x.tag)) :
    w.Census r (R ∪ R.image (·.reflected m)) (SlitCopy.child R m L) := by
  refine ⟨hs, hw, ?_, wt ▸ h.doubled_tips hm hr hi hd ht, wf ▸ h.doubled_fragments hm hr hi hd hf⟩
  intro s hmem
  rcases mem_union.mp hmem with hs | hs
  · rw [child_direct hd hs]
    exact h.runs s (hr hs)
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  rw [child_reflected hi ht]
  exact h.runs t (hr ht)

end CopyRecord.Census
end StatMech.Tiles.Diagram
