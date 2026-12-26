module

public import StatMech.FK.Tiles.PatchCancellation
public import StatMech.FK.Tiles.PatchEquiv
public import StatMech.FK.Tiles.TraceConsistency

/-!
# Closed traces in finite switch windows

Trace the empty strands meeting a finite set of flags. A square containing these strands
determines their two neighbors at every flag. The periodic projections to any two tori
of side greater than the diameter identify these traces, including their directions.
After cancellation the resulting relative arrow insertion depends only on the visible
switches and the diagram data on its support.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles.PlaneTrace
open LocalLaw Diagram

/-- A directed side of a tile in the plane. -/
abbrev Port := (ℤ × ℤ) × Fin 4

/-- Square of tile coordinates of sup-norm at most `r`. -/
def box (r : ℕ) : Finset (ℤ × ℤ) := Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r

/-- The switch alphabet used by `LocalLaw.Converges.cylinders` for `box`. -/
abbrev Word (r : ℕ) := ↥(box r) → Bool

/-- Read just the switches in the square. -/
def restrict (r : ℕ) (ω : Plane) : Word r := pattern (box r) ω

/-- Continue through a tile using its switch. -/
def pair (s : Bool) (p : Port) : Port := (p.1, partner s p.2)

/-- Cross the side to the adjacent tile. -/
def across (p : Port) : Port := (p.1 + dir p.2, p.2 + 2)

/-- The component of a flag under the two empty-strand moves. -/
def component (ω : Plane) (p : Port) : Set Port :=
  {q | Relation.ReflTransGen (fun a b ↦ b = pair (ω a.1) a ∨ b = across a) p q}

variable {r M N : ℕ} {A F : Finset Port} {w : Word r}

/-- A finite collection of empty strands entirely visible in a window. -/
structure Closed (A : Finset Port) (w : Word r) : Prop where
  within : ∀ p ∈ A, p.1 ∈ box r
  paired : ∀ p (hp : p ∈ A), pair (w ⟨p.1, within p hp⟩) p ∈ A
  crossed : ∀ p ∈ A, across p ∈ A

/-- All strands touching the marked support have closed in this window. -/
def Closes (F : Finset Port) (w : Word r) : Prop := ∃ A, F ⊆ A ∧ Closed A w

/-- Finite components at the finitely many marks give a common closing window.
Only deterministic finiteness is used here, with no tail or independence hypothesis. -/
theorem eventually_closes {ω : Plane} (h : ∀ p ∈ F, (component ω p).Finite) :
    ∀ᶠ r in atTop, Closes F (restrict r ω) := by
  have hU : (⋃ p ∈ (F : Set Port), component ω p).Finite := F.finite_toSet.biUnion h
  let A := hU.toFinset
  have mem (q : Port) : q ∈ A ↔ ∃ p ∈ F, q ∈ component ω p := by
    simp only [A, hU.mem_toFinset, Set.mem_iUnion, mem_coe, exists_prop]
  let size (q : Port) := q.1.1.natAbs + q.1.2.natAbs
  filter_upwards [eventually_ge_atTop (A.sup size)] with r hr
  have hb : ∀ q ∈ A, q.1 ∈ box r := by
    intro q hq
    have : size q ≤ r := (le_sup (f := size) hq).trans hr
    simp only [size] at this
    simp only [box, mem_product, mem_Icc]
    omega
  refine ⟨A, fun p hp ↦ (mem p).mpr ⟨p, hp, Relation.ReflTransGen.refl⟩, hb, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, hq'⟩ := (mem q).mp hq
    exact (mem _).mpr ⟨p, hp, Relation.ReflTransGen.tail hq' (.inl rfl)⟩
  · intro q hq
    obtain ⟨p, hp, hq'⟩ := (mem q).mp hq
    exact (mem _).mpr ⟨p, hp, Relation.ReflTransGen.tail hq' (.inr rfl)⟩

/-- Periodic projection of tile coordinates. -/
def tile (M : ℕ) (x : ℤ × ℤ) : Tile M := (x.1, x.2)

/-- Periodic projection preserves the direction. -/
def proj (M : ℕ) (p : Port) : Flag M := (tile M p.1, p.2)

/-- Image of a trace or its marked support. -/
def flags (M : ℕ) (A : Finset Port) : Finset (Flag M) := A.image (proj M)

theorem flags_mono (M : ℕ) (h : F ⊆ A) : flags M F ⊆ flags M A := image_mono (proj M) h

private theorem tile_eq_place (M : ℕ) (x : ℤ × ℤ) :
    tile M x = place ((0, 0), 3) x := by
  simp [tile, place, move, show (3 : Fin 4) + 1 = 0 by decide,
    show (3 : Fin 4) + 2 = 1 by decide, dir]

/-- The switch coordinates are unambiguous even for flags on the rim. -/
theorem tile_injOn (hM : 2 * r < M) : Set.InjOn (tile M) (box r) := by
  intro x hx y hy e
  rw [tile_eq_place, tile_eq_place] at e
  simp only [mem_coe, box, mem_product, mem_Icc] at hx hy
  exact place_inj e (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)

/-- Every window pattern occurs on every sufficiently large torus. -/
theorem realize (hM : 2 * r < M) (w : Word r) :
    ∃ σ : Tile M → Bool, restrict r (periodic σ) = w := by
  let f : ↥(box r) → Tile M := fun x ↦ tile M x.val
  have hi : Function.Injective f :=
    fun _ _ e ↦ Subtype.ext (tile_injOn hM (Subtype.property _) (Subtype.property _) e)
  exact ⟨Function.extend f w (fun _ ↦ false), funext (hi.extend_apply w (fun _ ↦ false))⟩

theorem proj_across (M : ℕ) (p : Port) : proj M (across p) = opp (proj M p) := by
  simp [proj, tile, across, opp, move]

variable {σ : Tile M → Bool} {τ : Tile N → Bool}

theorem proj_pair (hσ : restrict r (periodic σ) = w) {p : Port} (hp : p.1 ∈ box r) :
    proj M (pair (w ⟨p.1, hp⟩) p) = pass σ (proj M p) := by
  rw [← hσ]
  rfl

namespace Closed

variable (h : Closed A w) (hM : 2 * r < M) (hN : 2 * r < N)
  (hσ : restrict r (periodic σ) = w) (hτ : restrict r (periodic τ) = w)

include h hσ in
/-- No extra neighbor appears at the periodic seams. -/
theorem loopClosed : LoopClosed σ (flags M A) := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
  exact ⟨mem_image.mpr ⟨_, h.paired p hp, proj_pair hσ (h.within p hp)⟩,
    mem_image.mpr ⟨_, h.crossed p hp, proj_across M p⟩⟩

include h hM in
theorem injOn : Set.InjOn (proj M) A := by
  intro p hp q hq e
  exact Prod.ext (tile_injOn hM (h.within p hp) (h.within q hq) (congrArg Prod.fst e))
    (congrArg (fun f : Flag M ↦ f.2) e)

/-- Projection is a bijection from the plane trace onto its periodic copy. -/
def projection (h : Closed A w) (hM : 2 * r < M) : ↥A ≃ ↥(flags M A) :=
  Equiv.ofBijective (fun p ↦ ⟨proj M p.val, mem_image_of_mem _ p.property⟩) (by
    constructor
    · exact fun p q e ↦ Subtype.ext (h.injOn hM p.property q.property (congrArg Subtype.val e))
    · rintro ⟨f, hf⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
      exact ⟨⟨p, hp⟩, rfl⟩)

/-- The two projected flags correspond precisely when they come from the same plane flag. -/
def equiv (h : Closed A w) (hM : 2 * r < M) (hN : 2 * r < N) :
    ↥(flags M A) ≃ ↥(flags N A) := (h.projection hM).symm.trans (h.projection hN)

@[simp] theorem equiv_projection (p : ↥A) :
    h.equiv hM hN (h.projection hM p) = h.projection hN p := by
  simp [equiv]

theorem equiv_pass (hσ : restrict r (periodic σ) = w) (hτ : restrict r (periodic τ) = w)
    (f : ↥(flags M A)) (hf : pass σ f.val ∈ flags M A) :
    (h.equiv hM hN ⟨pass σ f.val, hf⟩).val = pass τ (h.equiv hM hN f).val := by
  obtain ⟨p, rfl⟩ := (h.projection hM).surjective f
  let q : ↥A := ⟨_, h.paired p.val p.property⟩
  have e : (⟨pass σ (h.projection hM p).val, hf⟩ : ↥(flags M A)) = h.projection hM q :=
    Subtype.ext (proj_pair hσ (h.within p.val p.property)).symm
  rw [e, equiv_projection, equiv_projection]
  exact proj_pair hτ (h.within p.val p.property)

theorem equiv_opp (f : ↥(flags M A)) (hf : opp f.val ∈ flags M A) :
    (h.equiv hM hN ⟨opp f.val, hf⟩).val = opp (h.equiv hM hN f).val := by
  obtain ⟨p, rfl⟩ := (h.projection hM).surjective f
  let q : ↥A := ⟨_, h.crossed p.val p.property⟩
  have e : (⟨opp (h.projection hM p).val, hf⟩ : ↥(flags M A)) = h.projection hM q :=
    Subtype.ext (proj_across M p.val).symm
  rw [e, equiv_projection, equiv_projection]
  exact proj_across N p.val

theorem equiv_dir (f : ↥(flags M A)) : f.val.2 = (h.equiv hM hN f).val.2 := by
  obtain ⟨p, rfl⟩ := (h.projection hM).surjective f
  rw [equiv_projection]
  rfl

include hσ hτ in
theorem equiv_switch (f : ↥(flags M A)) :
    σ f.val.1 = τ (h.equiv hM hN f).val.1 := by
  obtain ⟨p, rfl⟩ := (h.projection hM).surjective f
  rw [equiv_projection]
  exact congrFun (hσ.trans hτ.symm) ⟨p.val.1, h.within p.val p.property⟩

end Closed

/-- Diagram data read at a pair of flags. Only walls need matching bases and heights. -/
structure SameData (D : Diagram M) (E : Diagram N) (f : Flag M) (g : Flag N) : Prop where
  wall : D.wall f = E.wall g
  base : D.wall f = true → D.base f = E.base g
  high : D.wall f = true → D.high f = E.high g
  string : D.string f = E.string g
  source : D.source f = E.source g

variable {D : Diagram M} {E : Diagram N} {lam : ℝ}

namespace Closed

variable (h : Closed A w) (hM : 2 * r < M) (hN : 2 * r < N)

/-- Agreement on the support extends to the entire projected trace. -/
theorem equiv_data (hF : F ⊆ A) (hD : D.SupportedOn (flags M F))
    (hE : E.SupportedOn (flags N F)) (he : ∀ p ∈ F, SameData D E (proj M p) (proj N p))
    (f : ↥(flags M A)) : SameData D E f.val (h.equiv hM hN f).val := by
  obtain ⟨p, rfl⟩ := (h.projection hM).surjective f
  rw [equiv_projection]
  change SameData D E (proj M p.val) (proj N p.val)
  by_cases hp : p.val ∈ F
  · exact he _ hp
  have outside {L : ℕ} (hL : 2 * r < L) : proj L p.val ∉ flags L F := by
    intro hmem
    obtain ⟨q, hq, e⟩ := mem_image.mp hmem
    exact hp (h.injOn hL (hF hq) p.property e ▸ hq)
  obtain ⟨dw, dm, dt⟩ := hD _ (outside hM)
  obtain ⟨ew, em, et⟩ := hE _ (outside hN)
  exact ⟨dw.trans ew.symm, by simp [dw], by simp [dw], dt.trans et.symm, dm.trans em.symm⟩

/-- Both arrow weights agree at every corresponding flag, including unmarked flags. -/
theorem equiv_flagWeight (lam : ℝ) (hσ : restrict r (periodic σ) = w)
    (hτ : restrict r (periodic τ) = w) (f : ↥(flags M A))
    (he : SameData D E f.val (h.equiv hM hN f).val) (b : Bool) :
    D.flagWeight lam σ f.val b = E.flagWeight lam τ (h.equiv hM hN f).val b :=
  flagWeight_eq_of_directed lam (h.equiv_dir hM hN f) (h.equiv_switch hM hN hσ hτ f)
    he.wall he.base he.high he.string he.source b

end Closed

/-- Any two even tori larger than the closing window give exactly the same insertion
for the same switches there. Only the marked data need be compared. -/
theorem Closes.arrowInsertion_eq [NeZero M] [NeZero N] (h : Closes F w)
    (hM : 2 * r < M) (hN : 2 * r < N) (hm : Even M) (hn : Even N)
    (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3) (hD : D.SupportedOn (flags M F))
    (hE : E.SupportedOn (flags N F)) (he : ∀ p ∈ F, SameData D E (proj M p) (proj N p))
    (hσ : restrict r (periodic σ) = w) (hτ : restrict r (periodic τ) = w) :
    D.arrowInsertion lam σ = E.arrowInsertion lam τ := by
  obtain ⟨A, hF, hA⟩ := h
  have hc := hA.loopClosed hσ
  have hd := hA.equiv_data hM hN hF hD hE he
  have hp := hA.equiv_pass hM hN hσ hτ
  have ho := hA.equiv_opp hM hN
  rw [arrowInsertion_eq_patch hm h₀ h₁ hD (flags_mono M hF) hc,
    arrowInsertion_eq_patch hn h₀ h₁ hE (flags_mono N hF) (hA.loopClosed hτ)]
  exact congrArg₂ (· / ·)
    (arrowPatch_eq_of_equiv lam hc (hA.equiv hM hN) hp ho (fun f ↦ (hd f).wall)
      (fun f ↦ (hd f).source) fun f ↦ hA.equiv_flagWeight hM hN lam hσ hτ f (hd f))
    (arrowPatch_empty_eq_of_directed lam hc (hA.equiv hM hN) hp ho
      (hA.equiv_dir hM hN) (hA.equiv_switch hM hN hσ hτ))

/-- Fixed-support diagrams on growing even tori have consistent finite readings.
The plane component hypothesis enters separately through `eventually_closes`. -/
def consistency {L : ℕ → ℕ} [∀ k, NeZero (L k)] {d : ∀ k, Diagram (L k)}
    (hL : Tendsto L atTop atTop) (hEven : ∀ k, Even (L k)) (h₀ : 0 < lam)
    (h₁ : lam ≤ Real.pi / 3) (hD : ∀ᶠ k in atTop, (d k).SupportedOn (flags (L k) F))
    (he : ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ p ∈ F,
      SameData (d k) (d l) (proj (L k) p) (proj (L l) p)) :
    TraceConsistency L box (fun k ↦ (d k).arrowInsertion lam) where
  grows := hL
  success _ := Closes F
  agree := by
    intro r
    have hs := hL.eventually (eventually_gt_atTop (2 * r))
    filter_upwards [hs, hD, he] with k hk hd he'
    filter_upwards [hs, hD, he'] with l hl hd' he'' σ τ hc hw
    exact hc.arrowInsertion_eq hk hl (hEven k) (hEven l) h₀ h₁ hd hd' he'' rfl hw.symm

end StatMech.Tiles.PlaneTrace
