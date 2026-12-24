module

public import StatMech.Percolation.HalfSpace.Trifurcation
public import StatMech.Percolation.HalfSpace.Boxes

/-!
# Trifurcation sets at the bottom force trifurcation sets at every height: the counting

Deterministic part of the proof that a percolation on `ℤ^k × Y` has at most one infinite cluster.
The set `W` consists of translates of one finite set `F`. If many of them are trifurcation sets,
then the removal of `W` leaves many infinite pieces next to `W`. The pieces leave a region `R × D`
either through its sides or through the cut `C ⊆ D`, so most of them meet `R × C`. Then many tiles
at the heights in `C` meet at least three pieces. In the other direction, the number of disjoint
trifurcation tiles in the region is at most the size of its boundary.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph StatMech.CMR.BK
open scoped Classical

namespace StatMech.HalfSpace

variable {k : ℕ} {Y : Type*} {G H : SimpleGraph ((Fin k → ℤ) × Y)}

/-- Every edge moves the position by at most one step at constant height, or not at all. -/
def Layered (H : SimpleGraph ((Fin k → ℤ) × Y)) : Prop :=
  ∀ x y, H.Adj x y → (x.2 = y.2 ∧ ∀ i, |x.1 i - y.1 i| ≤ 1) ∨ x.1 = y.1

/-- One can leave the heights in `D` only from a height in `C`. -/
def Cut (H : SimpleGraph ((Fin k → ℤ) × Y)) (D C : Finset Y) : Prop :=
  ∀ x y, H.Adj x y → x.2 ∈ D → y.2 ∉ D → x.2 ∈ C

theorem Layered.abs_le (hH : Layered H) {x y : (Fin k → ℤ) × Y} (h : H.Adj x y) (i : Fin k) :
    |x.1 i - y.1 i| ≤ 1 := by
  rcases hH x y h with h | h
  · exact h.2 i
  · simp [h]

/-- A connected set that is not contained in `A` leaves `A` along an edge. -/
theorem exists_exit {V : Type*} {G : SimpleGraph V} {x y : V} (h : G.Reachable x y) {A : Set V}
    (hx : x ∈ A) (hy : y ∉ A) : ∃ u v, G.Reachable x u ∧ u ∈ A ∧ v ∉ A ∧ G.Adj u v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact absurd hx hy
  | @tail u v hxu huv ih =>
    by_cases hu : u ∈ A
    · exact ⟨u, v, (reachable_iff_reflTransGen _ _).mpr hxu, hu, hy, huv⟩
    · exact ih hu

/-- An infinite cluster that meets `R × D` meets `R × C` or the inner boundary of `R`, times `D`. -/
theorem exists_reachable_cut (hG : G ≤ H) (hH : Layered H) {D C : Finset Y} (hcut : Cut H D C)
    {a b : ℤ} {x : (Fin k → ℤ) × Y} (hx : InfiniteAt G x) (hxR : x ∈ box k a b ×ˢ D) :
    ∃ u, G.Reachable x u ∧
      (u ∈ box k a b ×ˢ C ∨ u ∈ (box k a b \ box k (a + 1) (b - 1)) ×ˢ D) := by
  obtain ⟨y, hxy, hy⟩ := hx.exists_notMem_finite (box k a b ×ˢ D).finite_toSet
  obtain ⟨u, v, hxu, hu, hv, huv⟩ :=
    exists_exit (show G.Reachable x y from hxy) (mem_coe.mpr hxR) hy
  refine ⟨u, hxu, ?_⟩
  obtain ⟨hu₁, hu₂⟩ := mem_product.mp (mem_coe.mp hu)
  by_cases hvD : v.2 ∈ D
  · refine .inr (mem_product.mpr ⟨mem_sdiff.mpr ⟨hu₁, fun hin ↦ hv ?_⟩, hu₂⟩)
    refine mem_coe.mpr (mem_product.mpr ⟨mem_box.mpr fun i ↦ ?_, hvD⟩)
    have h₁ := mem_box.mp hin i
    have h₂ := abs_le.mp (hH.abs_le (hG huv) i)
    omega
  · exact .inl (mem_product.mpr ⟨hu₁, hcut u v (hG huv) hu₂ hvD⟩)

/-- Many points in different infinite clusters, all in the layers `box × C`: then many tiles meet
three infinite clusters. -/
theorem card_le_of_tiles {n : ℕ} (hn : 0 < n) {l u : ℤ} {C : Finset Y}
    {T : Finset ((Fin k → ℤ) × Y)} (hT : T ⊆ box k (n * l) (n * u) ×ˢ C)
    (hi : ∀ x ∈ T, InfiniteAt G x)
    (hp : (T : Set ((Fin k → ℤ) × Y)).Pairwise fun x y ↦ ¬ G.Reachable x y) :
    T.card ≤ 2 * ((box k l u).card * C.card) +
      n ^ k * ((box k l u ×ˢ C).filter fun p ↦ MeetsThree G (tile n p.1 p.2)).card := by
  let g : (Fin k → ℤ) × Y → (Fin k → ℤ) × Y := fun x ↦ (fun i ↦ x.1 i / n, x.2)
  have hg : ∀ x ∈ T, g x ∈ box k l u ×ˢ C := fun x hx ↦
    have h := mem_product.mp (hT hx)
    mem_product.mpr ⟨index_mem_box hn h.1, h.2⟩
  have hfib (p : (Fin k → ℤ) × Y) : (T.filter fun x ↦ g x = p).card ≤
      2 + n ^ k * if MeetsThree G (tile n p.1 p.2) then 1 else 0 := by
    have hsub : (T.filter fun x ↦ g x = p) ⊆ tile n p.1 p.2 := fun x hx ↦
      (mem_tile_iff hn).mpr (Prod.ext_iff.mp (mem_filter.mp hx).2)
    split_ifs with hm
    · exact (card_le_card hsub).trans (by rw [card_tile]; omega)
    · by_contra! hlt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (by simpa using hlt)
      have hT' {w} (hw : w ∈ T.filter fun x ↦ g x = p) : w ∈ T := (mem_filter.mp hw).1
      exact hm ⟨x, hsub hx, y, hsub hy, z, hsub hz, ⟨hi x (hT' hx), hi y (hT' hy), hi z (hT' hz)⟩,
        hp (hT' hx) (hT' hy) hxy, hp (hT' hy) (hT' hz) hyz, hp (hT' hx) (hT' hz) hxz⟩
  calc T.card = ∑ p ∈ box k l u ×ˢ C, (T.filter fun x ↦ g x = p).card :=
        card_eq_sum_card_fiberwise hg
    _ ≤ ∑ p ∈ box k l u ×ˢ C, (2 + n ^ k * if MeetsThree G (tile n p.1 p.2) then 1 else 0) :=
        sum_le_sum fun p _ ↦ hfib p
    _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, card_product, ← mul_sum, card_filter]
        ring

/-- The union of the translates of `F` by the multiples of `2 r + 1` in `[0, N)^k`. -/
def copies (F : Finset ((Fin k → ℤ) × Y)) (r N : ℕ) : Finset ((Fin k → ℤ) × Y) :=
  (box k 0 N).biUnion fun a ↦ F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding

theorem mem_copies {F : Finset ((Fin k → ℤ) × Y)} {r N : ℕ} {x : (Fin k → ℤ) × Y} :
    x ∈ copies F r N ↔ ∃ a ∈ box k 0 N, ∃ y ∈ F, (y.1 + (2 * r + 1 : ℤ) • a, y.2) = x := by
  simp only [copies, mem_biUnion, mem_map, Equiv.coe_toEmbedding, slide_apply]

/-- The number of trifurcation sets among the translates of `F` is at most the number of tiles in
the cut `C` that meet three infinite pieces, times `n^k`, up to two boundary terms. -/
theorem card_trifurcation_le [H.LocallyFinite] (hG : G ≤ H) (hH : Layered H)
    {F : Finset ((Fin k → ℤ) × Y)} {r : ℕ} (hr : ∀ x ∈ F, ∀ i, |x.1 i| ≤ r)
    {D C : Finset Y} (hcut : Cut H D C) (hF : ∀ x ∈ F, x.2 ∈ D ∧ x.2 ∉ C)
    {n : ℕ} (hn : 0 < n) (N : ℕ) {l u : ℤ} (hl : n * l ≤ -(2 * r + 2))
    (hu : (2 * r + 1) * N + (2 * r + 2) ≤ n * u) :
    ((box k 0 N).filter fun a ↦
        Trifurcation G (F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding)).card ≤
      (box k (n * l) (n * u) \ box k (n * l + 1) (n * u - 1)).card * D.card +
        (2 * ((box k l u).card * C.card) + n ^ k * ((box k l u ×ˢ C).filter fun p ↦
          MeetsThree (exterior G (copies F r N)) (tile n p.1 p.2)).card) := by
  set W := copies F r N with hW
  set R := box k (n * l) (n * u) with hR
  set E := (R \ box k (n * l + 1) (n * u - 1)) ×ˢ D with hE
  obtain ⟨T, hcard, hT, hTp⟩ := exists_infinite_pieces hG
    ((box k 0 N).filter fun a ↦ Trifurcation G (F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding))
    (fun a ↦ F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding) (W := W)
    (fun a ha ↦ subset_biUnion_of_mem
      (fun a ↦ F.map (slide ((2 * r + 1 : ℤ) • a)).toEmbedding) (mem_filter.mp ha).1)
    (fun a _ a' _ h ↦ slide_disjoint hr h) (fun a ha ↦ (mem_filter.mp ha).2.1)
    (fun a ha ↦ (mem_filter.mp ha).2.2)
  have hTR (x) (hx : x ∈ T) : x ∈ R ×ˢ D := by
    obtain ⟨-, w, hw, hwx⟩ := (hT x hx).1
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_copies.mp hw
    have hyx := hcut _ _ (hG hwx)
    refine mem_product.mpr ⟨mem_box.mpr fun i ↦ ?_, by_contra fun hx₂ ↦
      (hF y hy).2 (hyx (hF y hy).1 hx₂)⟩
    have h₁ := abs_le.mp (hH.abs_le (hG hwx) i)
    have h₂ := abs_le.mp (hr y hy i)
    have h₃ := mem_box.mp ha i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁
    have h₄ : 0 ≤ (2 * r + 1 : ℤ) * a i := mul_nonneg (by positivity) h₃.1
    have h₅ : (2 * r + 1 : ℤ) * a i ≤ (2 * r + 1) * N - (2 * r + 1) := by
      nlinarith [show a i + 1 ≤ N from h₃.2]
    constructor <;> linarith
  have hex (x) (hx : x ∈ T) : ∃ y, (exterior G W).Reachable x y ∧ (y ∈ R ×ˢ C ∨ y ∈ E) :=
    exists_reachable_cut ((exterior_le G W).trans hG) hH hcut (hT x hx).2 (hTR x hx)
  choose! f hf hf' using hex
  have hinj : Set.InjOn f T := fun x hx y hy hxy ↦ by_contra fun hne ↦
    hTp hx hy hne ((hf x hx).trans (hxy ▸ (hf y hy).symm))
  set T₁ := (T.image f).filter (· ∈ R ×ˢ C) with hT₁
  have hmem (y) (hy : y ∈ T₁) : ∃ x ∈ T, f x = y := mem_image.mp (mem_filter.mp hy).1
  have hsplit : T.card ≤ E.card + T₁.card := by
    rw [← card_image_of_injOn hinj, ← card_filter_add_card_filter_not (s := T.image f)
      (· ∈ R ×ˢ C), add_comm]
    refine Nat.add_le_add_right (card_le_card fun y hy ↦ ?_) _
    obtain ⟨hy, hyC⟩ := mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hf' x hx).resolve_left hyC
  refine hcard.trans (hsplit.trans ?_)
  rw [hE, card_product]
  refine Nat.add_le_add_left (card_le_of_tiles hn (fun y hy ↦ (mem_filter.mp hy).2) ?_ ?_) _
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hmem y hy
    exact (hT x hx).2.of_reachable (hf x hx)
  · intro y hy z hz hne hyz
    obtain ⟨x, hx, rfl⟩ := hmem y hy
    obtain ⟨x', hx', rfl⟩ := hmem z hz
    exact hTp hx hx' (fun h ↦ hne (h ▸ rfl)) ((hf x hx).trans (hyz.trans (hf x' hx').symm))

/-- Disjoint trifurcation tiles at heights in `D \ C` are bounded by the boundary of the region:
its layers at the heights in `C`, and its sides. -/
theorem card_trifurcation_tiles_le (hG : G ≤ H) (hH : Layered H) {D C : Finset Y}
    (hcut : Cut H D C) {n : ℕ} (hn : 0 < n) {l u : ℤ} {S : Finset Y}
    (hS : ∀ h ∈ S, h ∈ D ∧ h ∉ C) :
    ((box k l u ×ˢ S).filter fun p ↦ Trifurcation G (tile n p.1 p.2)).card ≤
      (box k (n * l) (n * u)).card * C.card +
        (box k (n * l - 1) (n * u + 1) \ box k (n * l) (n * u)).card * D.card := by
  set R := box k (n * l) (n * u) with hR
  refine (encounter_bound hG _ (fun p ↦ tile n p.1 p.2) (R ×ˢ (D \ C))
    (R ×ˢ C ∪ (box k (n * l - 1) (n * u + 1) \ R) ×ˢ D) ?_ ?_ (fun p _ p' _ h ↦ tile_disjoint hn h)
    (fun p hp ↦ (mem_filter.mp hp).2.1) fun p hp ↦ (mem_filter.mp hp).2.2).trans
    ((card_union_le _ _).trans (by rw [card_product, card_product]))
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    exact (tile_subset hp₁ p.2).trans (product_subset_product_right
      (singleton_subset_iff.mpr (mem_sdiff.mpr (hS _ hp₂))))
  · rintro y ⟨hy, x, hx, hxy⟩
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
    obtain ⟨hxD, hxC⟩ := mem_sdiff.mp hx₂
    have hyD : y.2 ∈ D := by_contra fun h ↦ hxC (hcut x y hxy hxD h)
    by_cases hyR : y.1 ∈ R
    · refine mem_union_left _ (mem_product.mpr ⟨hyR, by_contra fun h ↦ hy ?_⟩)
      exact mem_product.mpr ⟨hyR, mem_sdiff.mpr ⟨hyD, h⟩⟩
    · refine mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_box.mpr fun i ↦ ?_, hyR⟩, hyD⟩)
      have h₁ := mem_box.mp hx₁ i
      have h₂ := abs_le.mp (hH.abs_le hxy i)
      omega

end StatMech.HalfSpace
