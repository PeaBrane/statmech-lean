module

public import StatMech.FK.Tiles.CollarBox
import StatMech.FK.Tiles.PatchGrid

/-!
# A bounded cover for the collar around a point

A checkerboard edge runs along a diagonal of a tile. In the coordinates of these edges,
a square becomes a diamond in tile coordinates. We use at most 17 translated diamonds
per side of an intermediate tile square. We crop an occupied path to a crossing of one
diamond annulus, without adding any connections along its boundary.
-/

@[expose] public section
noncomputable section

open Finset Relation
namespace StatMech.Tiles.DiamondCover

/-- Sup radius in whichever of the two integer coordinate systems is in use. -/
def radius (p : ℤ × ℤ) : ℤ := max |p.1| |p.2|

/-- Checker vertices in coordinates relative to an origin of colour `b`. -/
def Primal (b : ZMod 2) (p : ℤ × ℤ) : Prop := (p.1 + p.2) % 2 = (b.val : ℤ)

/-- Tile coordinates of a checker vertex in a chart based at `c`. -/
def embed (c z : ℤ × ℤ) : ℤ × ℤ := (c.1 + z.1 + z.2, c.2 + z.1 - z.2)

/-- Local checker coordinates, exact on vertices of the same colour as `c`. -/
def localCoord (c p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 - c.1 + (p.2 - c.2)) / 2, (p.1 - c.1 - (p.2 - c.2)) / 2)

variable {c x y z w : ℤ × ℤ} {r : ℕ} {b : ZMod 2}

theorem localCoord_embed (c z : ℤ × ℤ) : localCoord c (embed c z) = z := by
  apply Prod.ext <;> simp only [localCoord, embed] <;> omega

theorem embed_localCoord (hc : Primal b c) (hx : Primal b x) : embed c (localCoord c x) = x := by
  unfold Primal at hc hx
  apply Prod.ext <;> simp only [embed, localCoord] <;> omega

theorem primal_embed (hc : Primal b c) (z : ℤ × ℤ) : Primal b (embed c z) := by
  simp only [Primal, embed] at *
  omega

private theorem radius_le {a : ℤ} :
    radius x ≤ a ↔ (-a ≤ x.1 ∧ x.1 ≤ a) ∧ (-a ≤ x.2 ∧ x.2 ≤ a) := by
  simp only [radius, max_le_iff, abs_le]

private theorem radius_add {a : ℤ} (h₁ : |x.1 - y.1| ≤ a) (h₂ : |x.2 - y.2| ≤ a) :
    radius x ≤ radius y + a := by
  have := radius_le.mp (le_refl (radius y))
  rw [abs_le] at h₁ h₂
  rw [radius_le]
  omega

/-- Inner radius in checker units. The outer radius is twice this. -/
def scale (r : ℕ) : ℕ := r / 9

/-- The intermediate rim in tile units. -/
def rim (r : ℕ) : ℤ := 3 * (r : ℤ) / 2

theorem scale_bounds (hr : 36 ≤ r) :
    4 ≤ scale r ∧ (r : ℤ) + 2 ≤ rim r - 4 * scale r ∧
      rim r + 4 * scale r ≤ 2 * (r : ℤ) - 2 ∧ rim r < 17 * scale r := by
  unfold scale rim
  omega

/-- Tangential coordinate at a fixed step along the rim. -/
def tangent (r : ℕ) (b : ZMod 2) (j : Fin 17) : ℤ :=
  -rim r + b.val + 2 * (↑(scale r * j.val) : ℤ)

/-- A centre indexed by the normal axis, sign and tangential step. -/
def candidate (r : ℕ) (b : ZMod 2) (i : Bool × Bool × Fin 17) : ℤ × ℤ :=
  let s := if i.2.1 then rim r else -rim r
  let t := tangent r b i.2.2
  if i.1 then (s, t) else (t, s)

/-- Place centres every `2 * scale r` tiles along each side, keeping the prescribed parity. -/
def centers (r : ℕ) (b : ZMod 2) : Finset (ℤ × ℤ) := by
  classical
  exact (univ.image (candidate r b)).filter fun c ↦ radius c = rim r ∧ Primal b c

theorem card_centers_le (r : ℕ) (b : ZMod 2) : #(centers r b) ≤ 68 := by
  classical
  unfold centers
  exact (card_filter_le ..).trans (card_image_le.trans (by simp))

theorem center_spec (hc : c ∈ centers r b) : radius c = rim r ∧ Primal b c := by
  classical
  exact (mem_filter.mp hc).2

private theorem on_side {s : ℤ} (hs : |s| = rim r) :
    ∃ u : Bool, (if u then rim r else -rim r) = s := by
  rcases le_total 0 s with h | h
  · exact ⟨true, (hs.symm.trans (abs_of_nonneg h))⟩
  rw [abs_of_nonpos h] at hs
  exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩

private theorem tangent_cover (hr : 36 ≤ r) {s t : ℤ} (hs : |s| = rim r) (ht : |t| ≤ rim r)
    (hp : (s + t) % 2 = (b.val : ℤ)) :
    ∃ j : Fin 17, ∃ d : ℤ, 0 ≤ d ∧ d < scale r ∧ t = tangent r b j + 2 * d ∧
      |tangent r b j| ≤ rim r := by
  obtain ⟨hn, -, -, hR⟩ := scale_bounds hr
  have hb := ZMod.val_lt b
  rw [abs_le] at ht
  rw [abs_eq_max_neg] at hs
  let k := ((t + rim r - b.val) / 2).toNat
  have hk : t + rim r = b.val + 2 * (k : ℤ) := by unfold k; omega
  have hn' : 0 < scale r := by omega
  have hj : k / scale r < 17 := (Nat.div_lt_iff_lt_mul hn').mpr (by omega)
  have hd := Nat.mod_lt k hn'
  have he := Nat.mod_add_div k (scale r)
  refine ⟨⟨_, hj⟩, k % scale r, by omega, by omega, ?_, ?_⟩ <;>
    simp only [tangent, abs_le] <;> omega

/-- Every primal rim vertex lies strictly inside the inner checker square of a centre. -/
theorem cover (hr : 36 ≤ r) (hx : radius x = rim r) (hp : Primal b x) :
    ∃ c ∈ centers r b, ∃ z, radius z < scale r ∧ embed c z = x := by
  classical
  unfold Primal at hp
  have hle : |x.1| ≤ rim r ∧ |x.2| ≤ rim r := max_le_iff.mp hx.le
  rcases max_choice |x.1| |x.2| with h | h
  · have hs := h.symm.trans hx
    obtain ⟨u, hu⟩ := on_side hs
    obtain ⟨j, d, hd, hd', ht, hb⟩ := tangent_cover (b := b) hr hs hle.2 hp
    refine ⟨(x.1, tangent r b j), mem_filter.mpr ⟨?_, ?_, ?_⟩, (d, -d), ?_, ?_⟩
    · exact mem_image.mpr ⟨(true, u, j), mem_univ _, by simp [candidate, hu]⟩
    · simp only [radius, hs, max_eq_left hb]
    · simp only [Primal]; omega
    · simp only [radius, max_lt_iff, abs_lt]; omega
    · apply Prod.ext <;> simp only [embed] <;> omega
  · have hs := h.symm.trans hx
    obtain ⟨u, hu⟩ := on_side hs
    obtain ⟨j, d, hd, hd', ht, hb⟩ :=
      tangent_cover (b := b) hr hs hle.1 (by rw [add_comm]; exact hp)
    refine ⟨(tangent r b j, x.2), mem_filter.mpr ⟨?_, ?_, ?_⟩, (d, d), ?_, ?_⟩
    · exact mem_image.mpr ⟨(false, u, j), mem_univ _, by simp [candidate, hu]⟩
    · simp only [radius, hs, max_eq_right hb]
    · simp only [Primal]; omega
    · simp only [radius, max_lt_iff, abs_lt]; omega
    · apply Prod.ext <;> simp only [embed] <;> omega

/-- The whole outer square stays in the gap, with a spare tile at either end. -/
theorem fits (hr : 36 ≤ r) (hc : c ∈ centers r b) (hz : radius z ≤ 2 * scale r) :
    (r : ℤ) + 2 ≤ radius (embed c z) ∧ radius (embed c z) ≤ 2 * (r : ℤ) - 2 := by
  obtain ⟨-, h₁, h₂, -⟩ := scale_bounds hr
  have h := (center_spec hc).1
  rw [radius_le] at hz
  have l : radius c ≤ radius (embed c z) + 4 * scale r :=
    radius_add (by simp only [embed, abs_le]; omega) (by simp only [embed, abs_le]; omega)
  have u : radius (embed c z) ≤ radius c + 4 * scale r :=
    radius_add (by simp only [embed, abs_le]; omega) (by simp only [embed, abs_le]; omega)
  omega

/-- The tile carrying a diagonal, independent of the direction of travel. -/
def label (x y : ℤ × ℤ) : ℤ × ℤ := (min x.1 y.1, min x.2 y.2)

/-- An occupied diagonal of a tile, in tile coordinates. -/
def Step (A : ℤ × ℤ → Prop) (x y : ℤ × ℤ) : Prop :=
  |x.1 - y.1| = 1 ∧ |x.2 - y.2| = 1 ∧ A (label x y)

/-- The unit edges of the square lattice in checker coordinates. -/
def Adj (z w : ℤ × ℤ) : Prop := |z.1 - w.1| + |z.2 - w.2| = 1

theorem embed_adj : Adj z w ↔
    |(embed c z).1 - (embed c w).1| = 1 ∧ |(embed c z).2 - (embed c w).2| = 1 := by
  simp only [Adj, embed, abs_eq_max_neg]
  omega

private theorem Adj.bound (h : Adj z w) : radius w ≤ radius z + 1 := by
  unfold Adj at h
  have := abs_nonneg (z.1 - w.1)
  have := abs_nonneg (z.2 - w.2)
  apply radius_add <;> rw [abs_sub_comm] <;> omega

variable {A : ℤ × ℤ → Prop} {n : ℕ}

theorem Step.primal (h : Step A x y) (hx : Primal b x) : Primal b y := by
  simp only [Step, abs_eq_max_neg, Primal] at *
  omega

private theorem hit (h : ReflTransGen (Step A) x y) (hp : Primal b x)
    (hx : radius x < rim r) (hy : rim r ≤ radius y) :
    ∃ p, Primal b p ∧ radius p = rim r ∧ ReflTransGen (Step A) p y := by
  have part : (Primal b y ∧ radius y < rim r) ∨
      ∃ p, Primal b p ∧ radius p = rim r ∧ ReflTransGen (Step A) p y := by
    clear hy
    induction h with
    | refl => exact .inl ⟨hp, hx⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨hu, hr⟩ | ⟨p, h₁, h₂, h₃⟩
      · have hv := huv.primal hu
        by_cases hlt : radius v < rim r
        · exact .inl ⟨hv, hlt⟩
        have hvu : radius v ≤ radius u + 1 :=
          radius_add (by rw [abs_sub_comm]; exact huv.1.le)
            (by rw [abs_sub_comm]; exact huv.2.1.le)
        exact .inr ⟨v, hv, by omega, .refl⟩
      · exact .inr ⟨p, h₁, h₂, h₃.tail huv⟩
  exact part.resolve_left fun h' ↦ hy.not_gt h'.2

/-- Occupied nearest neighbours in the chart at `c`. -/
def LocalStep (A : ℤ × ℤ → Prop) (c z w : ℤ × ℤ) : Prop :=
  Adj z w ∧ A (label (embed c z) (embed c w))

private theorem in_chart (hc : Primal b c) (hx : Primal b x) (h : ReflTransGen (Step A) x y) :
    Primal b y ∧ ReflTransGen (LocalStep A c) (localCoord c x) (localCoord c y) := by
  induction h with
  | refl => exact ⟨hx, .refl⟩
  | @tail u v _ huv ih =>
    have hv := huv.primal ih.1
    refine ⟨hv, ih.2.tail ?_⟩
    rw [LocalStep, embed_adj (c := c), embed_localCoord hc ih.1, embed_localCoord hc hv]
    exact ⟨⟨huv.1, huv.2.1⟩, huv.2.2⟩

/-- Each step stays in the annulus. Only the first vertex can be on the inner rim
and only the last vertex on the outer one. -/
def AnnulusStep (A : ℤ × ℤ → Prop) (c : ℤ × ℤ) (n : ℕ) (z w : ℤ × ℤ) : Prop :=
  LocalStep A c z w ∧ n ≤ radius z ∧ radius z < 2 * n ∧ n < radius w ∧ radius w ≤ 2 * n

/-- An occupied crossing in checker units from the inner rim to the outer rim. -/
def Crosses (A : ℤ × ℤ → Prop) (c : ℤ × ℤ) (n : ℕ) : Prop :=
  ∃ z w, radius z = n ∧ radius w = 2 * n ∧ ReflTransGen (AnnulusStep A c n) z w

/-- Removing edges whose two endpoints are boundary vertices preserves the cropped walk. -/
theorem AnnulusStep.interior (h : AnnulusStep A c n z w) (hn : 2 ≤ n) :
    (n < radius z ∧ radius z < 2 * n) ∨ (n < radius w ∧ radius w < 2 * n) := by
  obtain ⟨⟨ha, -⟩, -, h₁, h₂, -⟩ := h
  have := ha.bound
  omega

theorem Crosses.mono {B : ℤ × ℤ → Prop} (h : Crosses A c n) (hAB : ∀ t, A t → B t) :
    Crosses B c n := by
  obtain ⟨u, v, hu, hv, hw⟩ := h
  refine ⟨u, v, hu, hv, ReflTransGen.mono ?_ _ _ hw⟩
  exact fun _ _ h ↦ ⟨⟨h.1.1, hAB _ h.1.2⟩, h.2⟩

private theorem crop (h : ReflTransGen (LocalStep A c) x y)
    (hx : radius x < n) (hy : 2 * (n : ℤ) ≤ radius y) : Crosses A c n := by
  have part : Crosses A c n ∨ (radius y < 2 * n ∧ (radius y < n ∨
      ∃ z, radius z = n ∧ ReflTransGen (AnnulusStep A c n) z y)) := by
    clear hy
    induction h with
    | refl => exact .inr ⟨by omega, .inl hx⟩
    | @tail u v _ huv ih =>
      rcases ih with hdone | ⟨hbuf, prev⟩
      · exact .inl hdone
      have hstep := huv.1.bound
      rcases lt_trichotomy (radius v) (n : ℤ) with hlt | heq | hgt
      · exact .inr ⟨by omega, .inl hlt⟩
      · have := radius_le.mp (le_refl (radius x))
        exact .inr ⟨by omega, .inr ⟨v, heq, .refl⟩⟩
      obtain ⟨z, hz, hpath⟩ := prev.resolve_left (by omega)
      have hnext : ReflTransGen (AnnulusStep A c n) z v :=
        hpath.tail ⟨huv, by omega, hbuf, hgt, by omega⟩
      by_cases hlt : radius v < 2 * n
      · exact .inr ⟨hlt, .inr ⟨z, hz, hnext⟩⟩
      exact .inl ⟨z, v, hz, by omega, hnext⟩
  exact part.resolve_right fun h' ↦ hy.not_gt h'.1

/-- An occupied diagonal walk from the corners of the support square to the exterior
must cross a member of the cover. Only the tiles used by the walk are needed. -/
theorem crossing_of_path (hr : 36 ≤ r) (hp : Primal b x) (hx : radius x ≤ (r : ℤ) + 1)
    (hy : 2 * (r : ℤ) - 1 ≤ radius y) (h : ReflTransGen (Step A) x y) :
    ∃ c ∈ centers r b, Crosses A c (scale r) := by
  obtain ⟨-, hl, hu, -⟩ := scale_bounds hr
  obtain ⟨p, hpr, he, hpy⟩ := hit h hp (r := r) (by omega) (by omega)
  obtain ⟨c, hc, z, hz, rfl⟩ := cover hr he hpr
  have hpc := (center_spec hc).2
  obtain ⟨hpy', hlocal⟩ := in_chart hpc hpr hpy
  rw [localCoord_embed] at hlocal
  refine ⟨c, hc, crop hlocal hz ?_⟩
  by_contra! he
  have hfit := (fits hr hc he.le).2
  rw [embed_localCoord hpc hpy'] at hfit
  omega

/-- A corner of a signed tile. This does not choose the primal diagonal. -/
def Touches (t p : ℤ × ℤ) : Prop :=
  t.1 ≤ p.1 ∧ p.1 ≤ t.1 + 1 ∧ t.2 ≤ p.2 ∧ p.2 ≤ t.2 + 1

variable {t : ℤ × ℤ}

theorem Touches.radii (h : Touches t x) :
    radius x ≤ radius t + 1 ∧ radius t ≤ radius x + 1 := by
  unfold Touches at h
  constructor <;> apply radius_add <;> rw [abs_le] <;> omega

theorem Adj.touches (h : Adj z w) (c : ℤ × ℤ) :
    Touches (label (embed c z) (embed c w)) (embed c z) := by
  have hd := (embed_adj (c := c)).mp h
  simp only [Touches, label, abs_eq_max_neg] at *
  omega

open Diagram
variable {M : ℕ} {v : Tile M}

/-- Reduce a signed offset from the point to the torus. -/
def project (v : Tile M) (t : ℤ × ℤ) : Tile M := move v t.1 t.2

theorem primal_iff (he : Even M) :
    Primal (colour he (v, 0)) x ↔ colour he (project v x, 0) = 0 := by
  have hs : colour he (project v x, 0) =
      colour he (v, 0) + ((x.1 + x.2 : ℤ) : ZMod 2) := by
    simp only [project, move, colour, map_add, map_intCast, Int.cast_add]
    ac_rfl
  have heq : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
  have hval : (((x.1 + x.2 : ℤ) : ZMod 2).val : ℤ) = (x.1 + x.2) % 2 :=
    ZMod.val_intCast (n := 2) _
  rw [hs, heq, Primal, ← hval]
  exact ⟨fun h ↦ ZMod.val_injective _ (by omega), fun h ↦ by rw [h]⟩

/-- A chart up to the outer rim has no periodic vertex identifications. -/
theorem project_inj (hr : 36 ≤ r) (hM : 16 * r ≤ M) (hc : c ∈ centers r b) (v : Tile M) :
    Set.InjOn (fun z ↦ project v (embed c z)) {z | radius z ≤ 2 * scale r} := by
  intro z hz w hw e
  have small (u : ℤ × ℤ) (hu : radius u ≤ 2 * scale r) : radius (embed c u) ≤ 3 * r := by
    have := (fits hr hc hu).2
    omega
  have he : embed c z = embed c w := PassagePatch.square_embedded (s := r) (by omega) v
    (max_le_iff.mp (small z hz)) (max_le_iff.mp (small w hw)) e
  simpa only [localCoord_embed] using congrArg (localCoord c) he

variable [NeZero M] {D : Diagram M}

private theorem support_radius (hD : D.Regular r) (ht : radius t ≤ 3 * r)
    (hi : project v t ∈ D.siteSupport r (.inr v)) : radius t ≤ r := by
  classical
  rw [siteSupport] at hi
  obtain ⟨_, S, -, hS, f, hf, he⟩ := (mem_filter.mp hi).2
  obtain ⟨-, a, d, ha, hd, e⟩ := hS.2.1 f hf
  have hM := hD.size
  have hp := hD.pos
  have eq : t = (a, d) := PassagePatch.square_embedded (s := r) (by omega) v
    (max_le_iff.mp ht) (show |a| ≤ 3 * (r : ℤ) ∧ |d| ≤ 3 * (r : ℤ) by omega)
    (he.symm.trans e)
  rw [eq]
  exact max_le ha hd

private theorem in_box (v : Tile M) (ht : radius t ≤ 2 * (r : ℤ) - 1) :
    project v t ∈ siteBox r (.inr v) := by
  classical
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ht
  exact mem_filter.mpr ⟨mem_univ _, t.1, t.2, by omega, by omega, rfl⟩

/-- Every tile incident to the chart square lies in the actual point box and outside
the support of its local factor, including tiles just beyond the square. -/
theorem tile_fits (hr : 36 ≤ r) (hD : D.Regular r) (hc : c ∈ centers r b)
    (hz : radius z ≤ 2 * scale r) (ht : Touches t (embed c z)) (v : Tile M) :
    project v t ∈ siteBox r (.inr v) ∧ project v t ∉ D.siteSupport r (.inr v) := by
  have := ht.radii
  have := fits hr hc hz
  refine ⟨in_box v (by omega), fun hi ↦ ?_⟩
  have := support_radius hD (by omega) hi
  omega

/-- Pull a set of occupied tiles back to signed coordinates about the point. -/
def occupied (v : Tile M) (B : Finset (Tile M)) (t : ℤ × ℤ) : Prop := project v t ∈ B

/-- Once the path in the reference network has been lifted, its endpoint tests alone
force an actual occupied crossing. Only the initial tile needs a choice of nearby lift. -/
theorem crossing_of_lift (hr : 36 ≤ r) (hD : D.Regular r) {i o : ℤ × ℤ} {B : Finset (Tile M)}
    (hi : project v i ∈ D.siteSupport r (.inr v)) (hi' : radius i ≤ 3 * r) (hx : Touches i x)
    (ho : project v o ∉ siteBox r (.inr v)) (hy : Touches o y)
    (hp : colour hD.even (project v x, 0) = 0) (h : ReflTransGen (Step (occupied v B)) x y) :
    ∃ c ∈ centers r (colour hD.even (v, 0)), Crosses (occupied v B) c (scale r) := by
  have := support_radius hD hi' hi
  have := hx.radii
  have := hy.radii
  have : ¬ radius o ≤ 2 * (r : ℤ) - 1 := fun h' ↦ ho (in_box v h')
  exact crossing_of_path hr ((primal_iff hD.even).mpr hp) (by omega) (by omega) h

end StatMech.Tiles.DiamondCover
