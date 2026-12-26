module

public import StatMech.FK.Tiles.BandCharge

/-!
# Regularity at a diagonal join

The two exterior terms may have different strings and marked steps. Once their retained
fluxes match at both seams, a collar about each surviving feature lets us check regularity
in one parent or its full diagonal reflection. The extra tile beyond radius `4 * r` covers
the next side at a mark and the incident sides of a nearby charged corner.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M r : ℕ} {k : ZMod M} {s : Bool} {C D E P : Diagram M}

/-! ### The reflected model -/

/-- Full reflection across a diagonal, with conjugation and arrow reversal. -/
def diagReflect (D : Diagram M) (k : ZMod M) : Diagram M where
  wall f := D.wall (diagFlag k f)
  base f := D.base (diagFlag k f)
  high f := D.high (diagFlag k f)
  string f := D.string (diagFlag k f)
  source f := (D.source (diagFlag k f)).map fun x ↦ (!x.1, -x.2)

theorem near_diagCorner (k : ZMod M) {R : ℕ} {t u : Tile M} (h : Near R t u) :
    Near R (diagCorner k t) (diagCorner k u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨b, a, hb, ha, by ext <;> simp [diagCorner, move] <;> ring⟩

private theorem mark_diagReflect (f : Flag M) :
    (D.diagReflect k).Mark f ↔ D.Mark (diagMark k f) := by
  rw [Mark, Mark, along_diagMark]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ ↦ ⟨b, a, c.symm⟩⟩

private theorem diag_dir_inv :
    ∀ d : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) (![1, 0, 3, 2] d) = d := by decide

private theorem sideAt_diag (k : ZMod M) (v : Tile M) (a : Fin 4) :
    diagFlag k (sideAt v a) = opp (sideAt (diagCorner k v) (![1, 0, 3, 2] a)) := by
  rw [sideAt_diagCorner, diag_dir_inv, (BankReflection.diagonal k).swap, opp_opp]

private theorem charge_diagReflect (ho : ∀ f, D.string (opp f) = -D.string f) (v : Tile M) :
    (D.diagReflect k).charge v = -D.charge (diagCorner k v) := by
  simp only [charge, diagReflect, sideAt_diag, ho, sum_neg_distrib, neg_inj]
  simp [Fin.sum_univ_four]
  ring

private theorem point_diagReflect (ho : ∀ f, D.string (opp f) = -D.string f)
    (hw : ∀ f, D.wall (opp f) = D.wall f) (hs : ∀ f, D.source (opp f) = D.source f)
    (v : Tile M) : (D.diagReflect k).Point v ↔ D.Point (diagCorner k v) := by
  rw [Point, Point, charge_diagReflect ho, neg_ne_zero]
  simp only [diagReflect, sideAt_diag, hw, hs, Option.map_eq_none_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h a ↦ by simpa only [diag_dir_inv] using h (![1, 0, 3, 2] a), fun h a ↦ h _⟩

/-- A diagonal reflection swaps the two local coordinates without shifting corners.
The mark at index zero is carried to the interval whose last side has index zero. -/
theorem Regular.diagReflect (h : D.Regular r) (k : ZMod M) : (D.diagReflect k).Regular r where
  even := h.even
  size := h.size
  pos := h.pos
  wall_opp f := by simp only [Diagram.diagReflect, (BankReflection.diagonal k).swap, h.wall_opp]
  source_opp f := by simp only [Diagram.diagReflect, (BankReflection.diagonal k).swap, h.source_opp]
  string_opp f := by simp only [Diagram.diagReflect, (BankReflection.diagonal k).swap, h.string_opp]
  string_wall f := h.string_wall _
  string_source f hf := h.string_source _ fun he ↦ hf (by simp [Diagram.diagReflect, he])
  straight f g hf hg hn := by
    obtain ⟨x, hx, he⟩ := h.straight (diagFlag k f) (diagFlag k g) hf hg (near_diagCorner k hn)
    refine ⟨-x, by rwa [abs_neg], he.imp (fun e ↦ ?_) fun e ↦ ?_⟩ <;>
      rw [← diagFlag_involutive k g, e] <;>
      simp only [(BankReflection.diagonal k).swap, (BankReflection.diagonal k).reverse,
        diagFlag_involutive k f]
  long f hf := by
    simp only [Diagram.diagReflect, (BankReflection.diagonal k).reverse, neg_neg]
    exact (h.long _ hf).symm
  gap f hf a ha hb x hx hy := by
    simp only [Diagram.diagReflect, (BankReflection.diagonal k).reverse] at hb ⊢
    rw [← neg_mul]
    refine h.gap _ hf (-a) ?_ hb x hx hy
    rw [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  flat f hf hg hm := by
    rw [mark_diagReflect] at hm
    have hb := h.flat (diagMark k f) hg (by rw [along_diagMark]; exact hf) hm
    rw [along_diagMark] at hb
    have hs := hb.2
    rw [stem_diagMark, (BankReflection.diagonal k).swap, h.string_opp, neg_eq_zero] at hs
    exact ⟨hb.1.symm, hs⟩
  tip f hf ht := by
    simp only [Diagram.diagReflect, (BankReflection.diagonal k).reverse,
      (BankReflection.diagonal k).swap, neg_neg] at hf ht ⊢
    exact h.tip _ hf ht.symm
  mark_tip f hf x hx hy := by
    have hw := h.mark_tip _ ((mark_diagReflect _).mp hf) (1 - x) (by omega) (by omega)
    simp only [diagMark, (BankReflection.diagonal k).reverse, along_add] at hw
    rw [show -(1 : ℤ) + (1 - x) = -x by ring] at hw
    simpa only [Diagram.diagReflect, (BankReflection.diagonal k).reverse] using hw
  mark_mark f hf x hx hy := by
    rw [mark_diagReflect] at hf ⊢
    have hm := h.mark_mark _ hf (-x) (neg_ne_zero.mpr hx) (by rwa [abs_neg])
    simp only [diagMark, (BankReflection.diagonal k).reverse, along_add] at hm ⊢
    rwa [show -(x + 1) = -1 + -x by ring]
  ends v hv := by
    rw [charge_diagReflect h.string_opp, neg_ne_zero] at hv
    rcases h.ends _ hv with hp | ⟨f, hf, hs⟩ | ⟨a, ha⟩
    · exact .inl ((point_diagReflect h.string_opp h.wall_opp h.source_opp v).mpr hp)
    · refine .inr (.inl ⟨diagMark k f, ?_, ?_⟩)
      · rwa [mark_diagReflect, diagMark_involutive k f]
      · have ed : ∀ d : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) (d + 2) =
            ![1, 0, 3, 2] d + 2 := by decide
        rw [stem_diagMark, hs, (BankReflection.diagonal k).swap, sideAt_diag,
          diagCorner_involutive k v, opp_opp, ed]
        rfl
    · refine .inr (.inr ⟨![1, 0, 3, 2] a, fun he ↦ ha ?_⟩)
      simpa only [Diagram.diagReflect, sideAt_diag, diag_dir_inv, h.source_opp,
        Option.map_eq_none_iff] using he
  source_far f g hf hn := by
    simp only [Diagram.diagReflect, ne_eq, Option.map_eq_none_iff] at hf ⊢
    obtain ⟨hw, hs⟩ := h.source_far _ (diagFlag k g) hf (near_diagCorner k hn)
    refine ⟨hw, fun hg ↦ (hs hg).imp (fun e ↦ ?_) fun e ↦ ?_⟩ <;>
      rw [← diagFlag_involutive k g, e] <;>
      simp only [(BankReflection.diagonal k).swap, diagFlag_involutive k f]
  point_wall v g hv a b h₁ h₂ h₃ h₄ e := by
    rw [point_diagReflect h.string_opp h.wall_opp h.source_opp] at hv
    have he : (diagFlag k g).1 = move (diagCorner k v) b a := by
      change diagCorner k g.1 = _
      rw [e]
      ext <;> simp [diagCorner, move] <;> ring
    simp only [Diagram.diagReflect, Option.map_eq_none_iff]
    exact h.point_wall _ _ hv b a h₃ h₄ h₁ h₂ he
  point_point v w hv hw hn := by
    rw [point_diagReflect h.string_opp h.wall_opp h.source_opp] at hv hw
    exact (diagCorner_involutive k).injective (h.point_point _ _ hv hw (near_diagCorner k hn))

/-! ### Local tests for regularity -/

/-- Agreement on a square with a regular diagram, which can vary from square to square. -/
def RegularPatch (C : Diagram M) (r : ℕ) (t : Tile M) : Prop :=
  ∃ D : Diagram M, D.Regular r ∧ ∀ g : Flag M, Near (4 * r + 1) t g.1 → C.Same D g

private theorem widen {a b : ℕ} {t u : Tile M} (h : a ≤ b) (hn : Near a t u) : Near b t u := by
  obtain ⟨i, j, hi, hj, he⟩ := hn
  exact ⟨i, j, by omega, by omega, he⟩

private theorem near_center {R : ℕ} (v : Tile M) : Near R v v :=
  ⟨0, 0, by simp, by simp, by simp [move]⟩

private theorem bank_neighbor (f : Flag M) : Near 1 f.1 (opp f).1 := by
  refine ⟨_, _, ?_, ?_, rfl⟩ <;>
    rcases dir_cases f.2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp

private theorem same_point {v : Tile M} (h : ∀ a, C.Same D (sideAt v a)) :
    C.Point v ↔ D.Point v := by
  have eq : C.charge v = D.charge v := sum_congr rfl fun a _ ↦ (h a).string
  rw [Point, Point, eq]
  exact and_congr Iff.rfl (forall_congr' fun a ↦ by rw [(h a).wall, (h a).source])

private theorem ends_at_wall (hr : 0 < r) {v : Tile M} {a : Fin 4}
    (hp : C.RegularPatch r (sideAt v a).1) (hv : C.charge v ≠ 0) :
    C.Point v ∨ (∃ f, C.Mark f ∧ stem f = sideAt v (f.2 + 2)) ∨
      ∃ b, C.source (sideAt v b) ≠ none := by
  obtain ⟨D, hD, e⟩ := hp
  have localSide (g : Flag M) (hg : Near 2 v g.1) : C.Same D g :=
    e g (widen (by omega) (near_add (near_symm (near_sideAt (R := 1) le_rfl v a)) hg))
  have atCorner (b : Fin 4) := localSide _ (near_sideAt (by decide) v b)
  have eq : C.charge v = D.charge v := sum_congr rfl fun b _ ↦ (atCorner b).string
  rcases hD.ends v (by rwa [← eq]) with h | ⟨f, hf, hs⟩ | ⟨b, hb⟩
  · exact .inl ((same_point atCorner).mpr h)
  · have hn : Near 1 v (along f 1).1 := by
      change Near 1 v (stem f).1
      rw [hs]
      exact near_sideAt le_rfl v _
    have ef := localSide f (near_add hn (near_symm (near_along f (R := 1) (x := 1) (by simp))))
    have eg := localSide _ (widen (by decide) hn)
    refine .inr (.inl ⟨f, ?_, hs⟩)
    rw [Mark, ef.wall, eg.wall, ef.high, eg.high]
    exact hf
  · exact .inr (.inr ⟨b, by rwa [(atCorner b).source]⟩)

/-- Apart from the three opposite-flag laws and size conditions, regularity can be
checked on just the squares about walls, marked steps and distant points. No patch
is needed for a pure string crossing an otherwise empty region. -/
theorem regular_of_patches (he : Even M) (hs : 16 * r ≤ M) (hr : 0 < r)
    (hw : ∀ f, C.wall (opp f) = C.wall f) (hu : ∀ f, C.source (opp f) = C.source f)
    (ht : ∀ f, C.string (opp f) = -C.string f)
    (flag : ∀ f, C.wall f ∨ C.source f ≠ none → C.RegularPatch r f.1)
    (point : ∀ v, C.Point v → C.RegularPatch r v) : C.Regular r := by
  have line (f : Flag M) (x : ℤ) (hx : |x| ≤ 4 * r + 1) :
      Near (4 * r + 1) f.1 (along f x).1 := near_along f (by push_cast; exact hx)
  have wall : ∀ f, C.wall f → ∃ D : Diagram M, D.Regular r ∧ D.wall f ∧
      (∀ g : Flag M, Near (4 * r + 1) f.1 g.1 → C.Same D g) ∧
      ∀ x : ℤ, |x| ≤ 4 * r → (C.Mark (along f x) ↔ D.Mark (along f x)) := by
    intro f hf
    obtain ⟨D, hD, e⟩ := flag f (.inl hf)
    refine ⟨D, hD, (e f (near_center _)).wall.symm.trans hf, e, fun x hx ↦ ?_⟩
    rw [abs_le] at hx
    have e₁ := e _ (line f x (by rw [abs_le]; omega))
    have e₂ := e _ (line f (x + 1) (by rw [abs_le]; omega))
    rw [Mark, Mark, along_add, e₁.wall, e₂.wall, e₁.high, e₂.high]
  have point_at (v) (hv : C.Point v) : ∃ D : Diagram M, D.Regular r ∧ D.Point v ∧
      (∀ g : Flag M, Near (4 * r) v g.1 → C.Same D g) ∧
      ∀ w, Near (4 * r) v w → C.Point w → D.Point w := by
    obtain ⟨D, hD, e⟩ := point v hv
    have nearby (w) (hn : Near (4 * r) v w) : C.Point w → D.Point w :=
      (same_point fun a ↦ e _ (near_add hn (near_sideAt le_rfl w a))).mp
    exact ⟨D, hD, nearby v (near_center _) hv, fun g hg ↦ e g (widen (by omega) hg), nearby⟩
  have h₁ : |(1 : ℤ)| ≤ 4 * r + 1 := by rw [abs_one]; omega
  exact
  { even := he
    size := hs
    pos := hr
    wall_opp := hw
    source_opp := hu
    string_opp := ht
    string_wall := fun f hf ↦ by
      obtain ⟨D, hD, hf', e, -⟩ := wall f hf
      exact (e f (near_center _)).string.trans (hD.string_wall f hf')
    string_source := fun f hf ↦ by
      obtain ⟨D, hD, e⟩ := flag f (.inr hf)
      have ef := e f (near_center _)
      rw [ef.source] at hf
      rw [ef.string, ef.wall]
      exact hD.string_source f hf
    straight := fun f g hf hg hn ↦ by
      obtain ⟨D, hD, hf', e, -⟩ := wall f hf
      rw [(e g (widen (by omega) hn)).wall] at hg
      exact hD.straight f g hf' hg hn
    long := fun f hf ↦ by
      obtain ⟨D, hD, hf', e, -⟩ := wall f hf
      refine (hD.long f hf').imp (fun h x hx ↦ ?_) fun h x hx ↦ ?_
      · exact (e _ (line f x (by rw [abs_le]; omega))).wall.trans (h x hx)
      · exact (e _ (line f (-x) (by rw [abs_le]; omega))).wall.trans (h x hx)
    gap := fun f hf a ha h x hx hy ↦ by
      obtain ⟨D, hD, hf', e, -⟩ := wall f hf
      have ha' : a = 1 ∨ a = -1 := by simpa using ha
      rw [(e _ (line f a (by rcases ha' with rfl | rfl <;> rw [abs_le] <;> omega))).wall] at h
      rw [(e _ (line f (a * x) (by rcases ha' with rfl | rfl <;> rw [abs_le] <;> omega))).wall]
      exact hD.gap f hf' a ha h x hx hy
    flat := fun f hf hg hm ↦ by
      obtain ⟨D, hD, hf', e, em⟩ := wall f hf
      have e₁ := e _ (line f 1 h₁)
      have m := em 0 (by simp)
      rw [along_zero] at m
      rw [m] at hm
      rw [e₁.wall] at hg
      rw [e₁.base, (e f (near_center _)).base, (e (stem f) (line f 1 h₁)).string]
      exact hD.flat f hf' hg hm
    tip := fun f hf h ↦ by
      obtain ⟨D, hD, hf', e, -⟩ := wall f hf
      have eo := e _ (widen (by omega) (bank_neighbor f))
      have ef := e f (near_center _)
      rw [(e _ (line f 1 h₁)).wall, (e _ (line f (-1) (by rwa [abs_neg]))).wall] at h
      rw [eo.base, eo.high, ef.base, ef.high]
      exact hD.tip f hf' h
    mark_tip := fun f hf x hx hy ↦ by
      obtain ⟨D, hD, -, e, em⟩ := wall f hf.1
      have m := em 0 (by simp)
      rw [along_zero] at m
      rw [(e _ (line f x (by rw [abs_le]; omega))).wall]
      exact hD.mark_tip f (m.mp hf) x hx hy
    mark_mark := fun f hf x hx hy ↦ by
      obtain ⟨D, hD, -, -, em⟩ := wall f hf.1
      have m := em 0 (by simp)
      rw [along_zero] at m
      rw [em x hy]
      exact hD.mark_mark f (m.mp hf) x hx hy
    ends := fun v hv ↦ by
      by_cases h : ∃ a, C.wall (sideAt v a)
      · obtain ⟨a, ha⟩ := h
        exact ends_at_wall hr (flag _ (.inl ha)) hv
      by_cases g : ∃ a, C.source (sideAt v a) ≠ none
      · exact .inr (.inr g)
      push Not at h g
      exact .inl ⟨hv, fun a ↦ ⟨by simpa using h a, g a⟩⟩
    source_far := fun f g hf hn ↦ by
      obtain ⟨D, hD, e⟩ := flag f (.inr hf)
      have eg := e g (widen (by omega) hn)
      rw [(e f (near_center _)).source] at hf
      rw [eg.wall, eg.source]
      exact hD.source_far f g hf hn
    point_wall := fun v g hv a b h₁ h₂ h₃ h₄ h ↦ by
      obtain ⟨D, hD, hv', e, -⟩ := point_at v hv
      have eg := e g ⟨a, b, by push_cast; rw [abs_le]; omega, by push_cast; rw [abs_le]; omega, h⟩
      rw [eg.wall, eg.source]
      exact hD.point_wall v g hv' a b h₁ h₂ h₃ h₄ h
    point_point := fun v w hv hw hn ↦ by
      obtain ⟨D, hD, hv', -, e⟩ := point_at v hv
      exact hD.point_point v w hv' (e w hn hw) hn }

/-! ### A quantitative collar in diagonal time -/

variable [NeZero M]

/-- Retained wall flags, marked steps and points are more than `8 * r + 2` levels
from either seam. Pure strings may reach the seams. -/
def BandClear (k : ZMod M) (s : Bool) (r : ℕ) (D : Diagram M) : Prop :=
  ∀ f, D.wall f ∨ D.source f ≠ none ∨ D.Point f.1 → bandHalf k s f →
    8 * r + 2 < (bandHeight k s f.1).val ∧ 2 * ((bandHeight k s f.1).val + (8 * r + 2)) < M

/-- A move by `a,b` changes signed height by at most `|a| + |b|`. -/
theorem BandClear.ball (h : BandClear k s r D) {f g : Flag M}
    (hf : D.wall f ∨ D.source f ≠ none ∨ D.Point f.1) (hu : bandHalf k s f)
    (hn : Near (4 * r + 1) f.1 g.1) : bandHalf k s g := by
  obtain ⟨a, b, ha, hb, he⟩ := hn
  let d := if s then a - b else b - a
  rw [abs_le] at ha hb
  have hd : -(8 * (r : ℤ) + 2) ≤ d ∧ d ≤ 8 * (r : ℤ) + 2 := by unfold d; split <;> omega
  let x := bandHeight k s f.1
  have hx : 8 * r + 2 < x.val ∧ 2 * (x.val + (8 * r + 2)) < M := h f hf hu
  have eq : bandHeight k s g.1 = ((x.val : ℤ) + d : ℤ) := by
    rw [he, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    cases s <;> simp [x, bandHeight, move, d] <;> ring
  have hv : ((bandHeight k s g.1).val : ℤ) = x.val + d := by
    rw [eq, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold bandHalf
  omega

theorem BandClear.wallRegion (h : BandClear k s r D) : WallRegion k D (bandHalf k s) :=
  ⟨bandHalf_apart _ _, fun _ hf hu _ hn ↦ h.ball (.inl hf) hu (widen (by omega) hn)⟩

-- An edge may be retained on the strength of its other flag. A feature on this edge
-- occurs on both flags of the parent, so its other flag supplies the same clearance.
private theorem BandClear.edge (h : BandClear k s r D) (hD : D.Regular r) {f : Flag M}
    (hf : D.wall f ∨ D.source f ≠ none) (hu : bandEdge k s f) : bandHalf k s f := by
  rcases hu with hu | hu
  · exact hu
  have ho : D.wall (opp f) ∨ D.source (opp f) ≠ none := by
    rwa [hD.wall_opp, hD.source_opp]
  exact h.ball (ho.imp_right Or.inl) hu (widen (by omega) (near_symm (bank_neighbor f)))

private theorem BandClear.patch (h : BandClear k s r D) (hD : D.Regular r)
    (e : ∀ g, bandHalf k s g → C.Same D g) {f : Flag M}
    (hf : D.wall f ∨ D.source f ≠ none ∨ D.Point f.1) (hu : bandHalf k s f) :
    C.RegularPatch r f.1 :=
  ⟨D, hD, fun g hn ↦ e g (h.ball hf hu hn)⟩

private theorem BandClear.diagPatch (h : BandClear k s r E) (hE : E.Regular r)
    (e : ∀ g, bandHalf k s (diagFlag k g) → C.Same (E.diagReflect k) g) {f : Flag M}
    (hf : E.wall (diagFlag k f) ∨ E.source (diagFlag k f) ≠ none ∨ E.Point (diagCorner k f.1))
    (hu : bandHalf k s (diagFlag k f)) : C.RegularPatch r f.1 :=
  ⟨_, hE.diagReflect k, fun g hn ↦ e g (h.ball hf hu (near_diagCorner k hn))⟩

/-- The mixed child of two independent regular terms with common wall data is regular
at the original scale. The parent collars protect walls, marked steps and distant
points, and the retained fluxes must agree at both seams. The new tags are arbitrary. -/
theorem bandChild_regular (hD : D.Regular r) (hE : E.Regular r)
    (d : D.wall = P.wall ∧ D.base = P.base ∧ D.high = P.high)
    (e : E.wall = P.wall ∧ E.base = P.base ∧ E.high = P.high)
    (hd : BandClear k s r D) (he : BandClear k s r E) (hm : BandFluxMatch k s D E)
    (t : Flag M → ℝ) : (bandChild k s P D E t).Regular r := by
  have hM : 4 ≤ M := by have := hD.pos; have := hD.size; omega
  have wp : ∀ f, P.wall (opp f) = P.wall f := by rw [← d.1]; exact hD.wall_opp
  have hp : WallRegion k P (bandHalf k s) :=
    ⟨bandHalf_apart _ _, fun f hf ↦ hd.wallRegion.collar f (by rwa [d.1])⟩
  let seed := { P with string := bandString k s D E, source := bandSource k s D E }
  let C := P.copyWalls k (bandHalf k s) seed
  have hc : WallSide k P C (bandHalf k s) := hp.copies seed
  have left (f) (hf : bandHalf k s f) : C.Same D f := by
    have hu : bandEdge k s f := .inl hf
    constructor <;> simp only [C, copyWalls, seed, bandString, bandSource, hf, hu,
      ite_true, d.1, d.2.1, d.2.2]
  have right (f) (hf : bandHalf k s (diagFlag k f)) : C.Same (E.diagReflect k) f := by
    have hu := (bandEdge_diagFlag hM hD.even k s f).mp (.inl hf)
    have hx : ¬bandHalf k s f := fun h ↦ hu (.inl h)
    constructor <;> simp only [C, copyWalls, seed, bandString, bandSource, diagReflect,
      hf, hx, hu, ite_false, ite_true, e.1, e.2.1, e.2.2]
  change (C.retag t).Regular r
  apply Regular.retag
  refine regular_of_patches hD.even hD.size hD.pos (hc.wall_opp wp)
    (bandSource_opp k s hD.source_opp hE.source_opp)
    (bandString_opp k s hD.string_opp hE.string_opp) ?_ ?_
  · intro f hf
    change C.wall f ∨ bandSource k s D E f ≠ none at hf
    by_cases hu : bandEdge k s f
    · have hw : C.wall f = D.wall f := by rw [d.1]; exact (hc.patch_bandEdge wp hu).1
      have h : D.wall f ∨ D.source f ≠ none := by
        simpa only [hw, bandSource, ite_eq_left hu] using hf
      exact hd.patch hD left (h.imp_right Or.inl) (hd.edge hD h hu)
    have hg := (bandEdge_diagFlag hM hD.even k s f).mpr hu
    have hw : C.wall f = E.wall (diagFlag k f) := by
      rw [e.1]
      simpa only [diagFlag_involutive k f] using (hc.patch_bandEdge wp hg).2
    have h : E.wall (diagFlag k f) ∨ E.source (diagFlag k f) ≠ none := by
      simpa only [hw, bandSource, ite_eq_right hu, ne_eq, Option.map_eq_none_iff] using hf
    exact he.diagPatch hE right (h.imp_right Or.inl) (he.edge hE h hg)
  · intro v hv
    have hj := bandChild_join hM hD.even hp wp d.1 e.1 hE.source_opp hE.string_opp hm t
    rcases (hj.point_iff hM hD.even v).mp hv with ⟨hu, h⟩ | ⟨hu, h⟩
    · exact hd.patch hD left (f := (v, 0)) (.inr (.inr h)) hu
    exact he.diagPatch hE right (f := (v, 0)) (.inr (.inr h)) hu

end StatMech.Tiles.Diagram
