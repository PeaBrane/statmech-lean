module

public import StatMech.FK.Tiles.DiamondNet
import StatMech.FK.Tiles.PatchGrid

/-!
# Lifting an unscreened connection at a distant point

Inside the point box, every reference loop has a unique nearby checker corner.
We lift the occupied middle bonds to actual diagonals, without continuing the
lift through any exterior identifications.
-/

@[expose] public section
noncomputable section
open Classical Finset Relation
namespace StatMech.Tiles.DiamondCover
open Diagram Occupation

variable {M r : ℕ} [NeZero M] {D : Diagram M} {v : Tile M} {cap : Flag M → Flag M}
  {i x y : ℤ × ℤ} {A : Finset (Tile M)}

-- The last flag tested here may lie outside the point box.
private def Corner (hD : D.Regular r) (cap : Flag M → Flag M) (v : Tile M)
    (z : D.Loop cap (checker hD.even 0)) (x : ℤ × ℤ) : Prop :=
  radius x ≤ 2 * (r : ℤ) ∧ ∀ f, z = D.port cap (checker hD.even 0) f →
    ((checkerVertexEquiv hD.even).symm ((empty M).port id (checker hD.even 0) f)).val =
      project v x

private theorem Corner.unique {hD : D.Regular r} {z}
    (hx : Corner hD cap v z x) (hy : Corner hD cap v z y) : x = y := by
  obtain ⟨f, hf⟩ := D.port_surjective cap (checker hD.even 0) z
  have hm := hD.size
  have hr := hD.pos
  have small {p : ℤ × ℤ} (h : Corner hD cap v z p) : radius p ≤ 3 * r :=
    h.1.trans (by omega)
  exact PassagePatch.square_embedded (s := r) (by omega) v (max_le_iff.mp (small hx))
    (max_le_iff.mp (small hy)) ((hx.2 f hf.symm).symm.trans (hy.2 f hf.symm))

private theorem Corner.primal {hD : D.Regular r} {z} (hx : Corner hD cap v z x) :
    Primal (colour hD.even (v, 0)) x := by
  obtain ⟨f, hf⟩ := D.port_surjective cap (checker hD.even 0) z
  rw [primal_iff, ← hx.2 f hf.symm]
  exact ((checkerVertexEquiv hD.even).symm ((empty M).port id (checker hD.even 0) f)).property

private theorem Corner.exterior {hD : D.Regular r} {z} (hy : Corner hD cap v z y)
    (hv : D.Point v) (hc : D.Caps cap) (hz : z ∈ bondEnds (D.network cap (checker hD.even 0))
      (siteBox r (.inr v))ᶜ) : 2 * (r : ℤ) - 1 ≤ radius y := by
  by_contra! h
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  have hn : Near (2 * r - 2) v (project v y) := ⟨y.1, y.2, by omega, by omega, rfl⟩
  have hi : project v y ∈ pointBox r v :=
    mem_filter.mpr ⟨mem_univ _, y.1, y.2, by omega, by omega, rfl⟩
  have near (f : Flag M) (hf : z = D.port cap (checker hD.even 0) f) :
      Near 1 (project v y) f.1 := by
    apply point_near_of_port_eq hD hv hc (f := (project v y, 2)) (g := f) hi
    apply (point_port_eq_iff hD hv hc hi).mpr
    let p := (empty M).port id (checker hD.even 0) f
    rw [← hy.2 f hf]
    exact (checkerVertexEquiv hD.even).apply_symm_apply p
  obtain ⟨o, ho, he⟩ := hz
  have ho' : Near 1 (project v y) o := he.elim (near (o, 0)) (near (o, 2))
  apply mem_compl.mp ho
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hr := hD.pos
  rw [show 2 * r - 1 = 2 * r - 2 + 1 by omega]
  exact near_add hn ho'

private theorem lifted_tile (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hi : radius i ≤ 2 * (r : ℤ) - 1) :
    let G := D.network cap (checker hD.even 0)
    ∃ x y, Corner hD cap v (G.src (project v i)) x ∧ Corner hD cap v (G.dst (project v i)) y ∧
      Touches i x ∧ Touches i y ∧ ∀ A, project v i ∈ A → Step (occupied v A) x y := by
  have ht : project v i ∈ pointBox r v := by
    obtain ⟨ha, hb⟩ := max_le_iff.mp hi
    exact mem_filter.mpr ⟨mem_univ _, i.1, i.2, by omega, by omega, rfl⟩
  have lift (j : Fin 4) (x : ℤ × ℤ) (hx : Touches i x)
      (he : ((checkerVertexEquiv hD.even).symm
        ((empty M).port id (checker hD.even 0) (project v i, j))).val = project v x) :
      Corner hD cap v (D.port cap (checker hD.even 0) (project v i, j)) x := by
    refine ⟨hx.radii.1.trans (by omega), fun f hf ↦ ?_⟩
    rw [← (point_port_eq_iff hD hv hc (f := (project v i, j)) ht).mp hf, he]
  have diag : ∃ x y, ((checkerNetwork hD.even).src (project v i)).val = project v x ∧
      ((checkerNetwork hD.even).dst (project v i)).val = project v y ∧
      Touches i x ∧ Touches i y ∧ label x y = i ∧ |x.1 - y.1| = 1 ∧ |x.2 - y.2| = 1 := by
    rw [checkerNetwork_src, checkerNetwork_dst]
    split_ifs
    · exact ⟨(i.1 + 1, i.2 + 1), i, by simp [project, move, add_assoc], rfl,
        by simp [Touches], by simp [Touches], by simp [label], by simp, by simp⟩
    exact ⟨(i.1 + 1, i.2), (i.1, i.2 + 1), by simp [project, move, add_assoc],
      by simp [project, move, add_assoc], by simp [Touches], by simp [Touches],
      by simp [label], by simp, by simp⟩
  obtain ⟨x, y, hs, hd, hx, hy, e, h₁, h₂⟩ := diag
  exact ⟨x, y, lift 0 x hx hs, lift 2 y hy hd, hx, hy,
    fun _ ha ↦ ⟨h₁, h₂, by rwa [occupied, e]⟩⟩

private theorem lift_middle {I : Finset (Tile M)} (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap) {z w}
    (hx : Corner hD cap v z x) (hw : (D.network cap (checker hD.even 0)).Linked
      (A \ (I ∪ (siteBox r (.inr v))ᶜ)) z w) :
    ∃ y, Corner hD cap v w y ∧ ReflTransGen (Step (occupied v A)) x y := by
  let G := D.network cap (checker hD.even 0)
  let B := A \ (I ∪ (siteBox r (.inr v))ᶜ)
  let R := fun u ↦ ∃ p, Corner hD cap v u p ∧ ReflTransGen (Step (occupied v A)) x p
  have hR : G.Compatible B R := by
    intro t ht
    obtain ⟨ha, hb⟩ := mem_sdiff.mp ht
    have hi : t ∈ pointBox r v := by
      by_contra h
      exact hb (mem_union_right _ (mem_compl.mpr h))
    obtain ⟨a, b, h₁, h₂, ht'⟩ := near_of_pointBox hi
    have hr := hD.pos
    have small : radius (a, b) ≤ 2 * (r : ℤ) - 1 := by
      change max |a| |b| ≤ _
      omega
    change t = project v (a, b) at ht'
    subst t
    obtain ⟨p, q, hp, hq, -, -, edge⟩ := lifted_tile hD hv hc small
    have hpq := edge A ha
    apply propext
    constructor
    · rintro ⟨p', hp', path⟩
      obtain rfl := hp'.unique hp
      exact ⟨q, hq, path.tail hpq⟩
    rintro ⟨q', hq', path⟩
    obtain rfl := hq'.unique hq
    refine ⟨p, hp, path.tail ?_⟩
    simpa only [Step, label, abs_sub_comm, min_comm] using hpq
  exact (G.eq_of_compatible B hR hw).mp ⟨x, hx, .refl⟩

/-- Failure of point screening in the upper corner forces a crossing by occupied
diagonals in one of the checker annuli. No boundary wiring is used in the crossing. -/
theorem crossing_of_inner_link {I : Finset (Tile M)} (near : ∀ t ∈ I, Near r v t)
    (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    {A : Finset (Tile M)}
    (ha : A ∈ Occupation.cell I (siteBox r (.inr v))ᶜ univ univ)
    (bad : ¬ Occupation.screened (D.network cap (checker hD.even 0))
      I (siteBox r (.inr v))ᶜ A) :
    ∃ c ∈ centers r (colour hD.even (v, 0)), Crosses (occupied v A) c (scale r) := by
  by_contra h
  apply bad
  rw [screened_iff_middle ha]
  rintro z ⟨t, ht, hz⟩ w hw link
  obtain ⟨a, b, ha, hb, ht'⟩ := near t ht
  change t = project v (a, b) at ht'
  subst t
  have hi : radius (a, b) ≤ r := max_le ha hb
  obtain ⟨x, y, hx, hy, tx, ty, -⟩ :=
    lifted_tile hD hv hc (i := (a, b)) (by omega)
  have start : ∃ p, Corner hD cap v z p ∧ Touches (a, b) p := by
    rcases hz with rfl | rfl
    · exact ⟨x, hx, tx⟩
    exact ⟨y, hy, ty⟩
  obtain ⟨p, hp, tp⟩ := start
  obtain ⟨q, hq, path⟩ := lift_middle hD hv hc hp link
  exact h (crossing_of_path hr hp.primal (tp.radii.1.trans (by omega))
    (hq.exterior hv hc hw) path)

/-- Specialization to the set of switches seen by a distant-point factor. -/
theorem pointFactor_near (hD : D.Regular r) (hv : D.Point v) :
    ∀ t ∈ D.siteSupport r (.inr v), Near r v t := by
  intro t ht
  obtain ⟨a, b, h₁, h₂, h₃, h₄, ht'⟩ := point_support_window hD hv ht
  exact ⟨a, b, by rw [abs_le]; omega, by rw [abs_le]; omega, ht'⟩

theorem crossing_of_link (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    {A : Finset (Tile M)}
    (ha : A ∈ Occupation.cell (D.siteSupport r (.inr v)) (siteBox r (.inr v))ᶜ univ univ)
    (bad : ¬ Occupation.screened (D.network cap (checker hD.even 0))
      (D.siteSupport r (.inr v)) (siteBox r (.inr v))ᶜ A) :
    ∃ c ∈ centers r (colour hD.even (v, 0)), Crosses (occupied v A) c (scale r) :=
  crossing_of_inner_link (pointFactor_near hD hv) hr hD hv hc ha bad

end StatMech.Tiles.DiamondCover
