module

public import StatMech.FK.Tiles.DiamondNet

/-!
# Checker annuli in a capped diagram

The west ports at the projected primal corners distinguish the vertices of a point annulus.
Both positive coordinate steps in the annulus run against the network orientation.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.DiamondCover
open Diagram ThreeState.SquareBox

variable {M r : ℕ} [NeZero M] {D : Diagram M} {v : Tile M} {cap : Flag M → Flag M}
  {c z w : ℤ × ℤ}

private theorem forward_corners (he : Even M) (hc : Primal (colour he (v, 0)) c)
    (hw : Forward z w) :
    let t := project v (label (embed c z) (embed c w))
    ((checkerNetwork he).src t).val = project v (embed c w) ∧
      ((checkerNetwork he).dst t).val = project v (embed c z) := by
  dsimp only
  rw [checkerNetwork_src, checkerNetwork_dst]
  have hp := primal_embed hc z
  rcases hw with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have ew : embed c w = ((embed c z).1 + 1, (embed c z).2 + 1) := by
      apply Prod.ext <;> simp only [embed] <;> omega
    have hl : label (embed c z) (embed c w) = embed c z := by simp [ew, label]
    have ht := (primal_iff he).mp hp
    rw [hl, ite_eq_left ht, ite_eq_left ht, ew]
    simp [project, move, add_assoc]
  · have ew : embed c w = ((embed c z).1 + 1, (embed c z).2 - 1) := by
      apply Prod.ext <;> simp only [embed] <;> omega
    have hl : label (embed c z) (embed c w) = ((embed c z).1, (embed c z).2 - 1) := by
      simp [ew, label]
    have ht : colour he (project v ((embed c z).1, (embed c z).2 - 1), 0) ≠ 0 := by
      intro h
      have hp' := (primal_iff he).mpr h
      simp only [Primal] at hp hp'
      omega
    rw [hl, ite_eq_right ht, ite_eq_right ht, ew]
    simp [project, move, add_assoc]

/-- Every annulus in the point cover embeds on vertices, with each chart bond joining its
two projected vertices in reverse order, independently of the distant caps. -/
theorem chart_embedding (hr : 36 ≤ r) (hD : D.Regular r) (hv : D.Point v) (hc : D.Caps cap)
    (hz : c ∈ centers r (colour hD.even (v, 0))) :
    let f := chartPort D cap hD.even v c (scale r)
    let g := chartBond v c (scale r)
    let G := D.network cap (checker hD.even 0)
    Function.Injective f ∧ ∀ e, G.src (g e) = f e.val.2 ∧ G.dst (g e) = f e.val.1 := by
  let u (a : ↥(annulus (scale r))) : CheckerVertex hD.even :=
    ⟨project v (embed c a.val), (primal_iff hD.even).mp (primal_embed (center_spec hz).2 _)⟩
  have west (a : ↥(annulus (scale r))) (b : Flag M) :
      chartPort D cap hD.even v c (scale r) a = D.port cap (checker hD.even 0) b ↔
        checkerVertexEquiv hD.even (u a) = (empty M).port id (checker hD.even 0) b := by
    have ha : Touches (embed c a.val) (embed c a.val) := by simp [Touches]
    exact point_port_eq_iff hD hv hc (f := ((u a).val, 2)) (g := b)
      (tile_fits hr hD hz (mem_annulus.mp a.property).2 ha v).1
  constructor
  · intro a b e
    have eq : u a = u b := (checkerVertexEquiv hD.even).injective
      ((west a ((u b).val, 2)).mp e)
    exact Subtype.ext (project_inj hr hD.size hz v (mem_annulus.mp a.property).2
      (mem_annulus.mp b.property).2 (congrArg Subtype.val eq))
  intro e
  let t := chartBond v c (scale r) e
  obtain ⟨hs, hd⟩ := forward_corners hD.even (center_spec hz).2 e.property
  have es : (checkerNetwork hD.even).src t = u e.val.2 := Subtype.ext hs
  have ed : (checkerNetwork hD.even).dst t = u e.val.1 := Subtype.ext hd
  constructor
  · apply Eq.symm
    apply (west e.val.2 (t, 0)).mpr
    rw [← es]
    exact checkerVertexEquiv_src hD.even t
  · apply Eq.symm
    apply (west e.val.1 (t, 2)).mpr
    rw [← ed]
    exact checkerVertexEquiv_dst hD.even t

end StatMech.Tiles.DiamondCover
