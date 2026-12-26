module

public import StatMech.FK.Tiles.EightLimits
public import StatMech.FK.Tiles.TraceWindows

/-!
# Fixed lattice paths on growing tori

At fixed mesh the winding lifts are integer lists. Project both flags of every traversed
side and both flags of the marked step. Once projection separates this finite set and the
background support, strings and sources agree exactly across tori. A single finite support
works for all eight insertions, including paths that revisit sides.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles.PlaneTrace
open Diagram LocalLaw

variable {M N : ℕ} {F G : Finset Port}

/-- A planar side leaving a corner, with the same orientation as `Diagram.sideAt`. -/
def side (x : ℤ × ℤ) (d : Fin 4) : Port :=
  ![((x.1, x.2 - 1), 1), (x, 2), ((x.1 - 1, x.2), 3), ((x.1 - 1, x.2 - 1), 0)] d

theorem proj_side (M : ℕ) (x : ℤ × ℤ) (d : Fin 4) :
    proj M (side x d) = sideAt (tile M x) d := by
  fin_cases d <;> simp [proj, tile, side, sideAt]

private theorem proj_side_int (M : ℕ) (x : ℤ × ℤ) (a : ℤ) :
    proj M (side x (a : ZMod 4)) = sideAt (tile M x) (a : ZMod 4) :=
  proj_side M x _

/-- Endpoint of a list of lifted directions before periodic projection. -/
def endpoint (x : ℤ × ℤ) (l : List ℤ) : ℤ × ℤ :=
  l.foldl (fun y a ↦ y + dir (a : ZMod 4)) x

private theorem tile_step (M : ℕ) (x : ℤ × ℤ) (a : ℤ) :
    tile M (x + dir (a : ZMod 4)) = pathEnd (tile M x) [a] := by
  simp [tile, pathEnd, move]

theorem tile_endpoint (M : ℕ) (x : ℤ × ℤ) (l : List ℤ) :
    tile M (endpoint x l) = pathEnd (tile M x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change tile M (endpoint (x + dir (a : ZMod 4)) l) = pathEnd (pathEnd (tile M x) [a]) l
    rw [ih, tile_step]

/-- Both orientations of every traversed side, regardless of later cancellation. -/
def pathPorts : ℤ × ℤ → List ℤ → Finset Port
  | _, [] => ∅
  | x, a :: l =>
    let p := side x (a : ZMod 4)
    insert p (insert (across p) (pathPorts (x + dir (a : ZMod 4)) l))

/-- The final step overwrites the source on both flags and adds no string. -/
def markPorts (x : ℤ × ℤ) (l : List ℤ) (a : ℤ) : Finset Port :=
  let p := side (endpoint x l) (a : ZMod 4)
  insert p (insert (across p) (pathPorts x l))

private theorem flags_insert (M : ℕ) (p : Port) (S : Finset Port) :
    flags M (insert p S) = insert (proj M p) (flags M S) :=
  image_insert _ _ _

/-- The support inclusion holds even before the torus is large enough for injectivity. -/
theorem pathString_zero {x : ℤ × ℤ} {l : List ℤ} (θ : ℝ) {f : Flag M}
    (hf : f ∉ flags M (pathPorts x l)) : pathString θ (tile M x) l f = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [pathPorts, flags_insert, mem_insert, proj_across, proj_side_int, not_or] at hf
    rw [pathString, ite_eq_right hf.1, ite_eq_right hf.2.1, ← tile_step, ih hf.2.2,
      sub_zero, add_zero]

/-- Projection separates any given finite collection of planar flags on a tail of sizes. -/
theorem eventually_injOn (F : Finset Port) :
    ∀ᶠ M : ℕ in atTop, Set.InjOn (proj M) F := by
  let size (p : Port) := p.1.1.natAbs + p.1.2.natAbs
  let r := F.sup size
  have within (p : Port) (hp : p ∈ F) : p.1 ∈ box r := by
    have h : size p ≤ r := le_sup hp
    simp only [size] at h
    simp only [box, mem_product, mem_Icc]
    omega
  filter_upwards [eventually_gt_atTop (2 * r)] with M hM p hp q hq e
  exact Prod.ext (tile_injOn hM (within p hp) (within q hq) (congrArg Prod.fst e))
    (congrArg (fun f : Flag M ↦ f.2) e)

private theorem proj_eq {p q : Port} (hM : Set.InjOn (proj M) F) (hN : Set.InjOn (proj N) F)
    (hp : p ∈ F) (hq : q ∈ F) : proj M p = proj M q ↔ proj N p = proj N q :=
  ⟨fun e ↦ congrArg _ (hM hp hq e), fun e ↦ congrArg _ (hN hp hq e)⟩

/-- String angles agree throughout any injectively projected window containing the path. -/
theorem pathString_eq {x : ℤ × ℤ} {l : List ℤ} {p : Port} (θ : ℝ)
    (hM : Set.InjOn (proj M) F) (hN : Set.InjOn (proj N) F) (hp : p ∈ F)
    (hl : pathPorts x l ⊆ F) :
    pathString θ (tile M x) l (proj M p) = pathString θ (tile N x) l (proj N p) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [pathPorts, insert_subset_iff] at hl
    rw [pathString, pathString, ← tile_step, ← tile_step, ih hl.2.2]
    have e := proj_eq hM hN hp hl.1
    have e' := proj_eq hM hN hp hl.2.1
    simp only [proj_across, proj_side_int] at e e'
    simp only [e, e']

/-- Data on a fixed set of planar flags, in the form needed by `consistency`. -/
structure FixedData {L : ℕ → ℕ} (D : ∀ k, Diagram (L k)) (F : Finset Port) : Prop where
  support : ∀ᶠ k in atTop, (D k).SupportedOn (flags (L k) F)
  agree : ∀ᶠ k in atTop, ∀ᶠ j in atTop, ∀ p ∈ F,
    SameData (D k) (D j) (proj (L k) p) (proj (L j) p)

namespace FixedData

variable {L : ℕ → ℕ} {D E : ∀ k, Diagram (L k)}

theorem empty (L : ℕ → ℕ) : FixedData (fun k ↦ Diagram.empty (L k)) ∅ :=
  ⟨Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩,
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ p hp ↦ (notMem_empty p hp).elim⟩

theorem congr (h : FixedData D F) (he : ∀ᶠ k in atTop, D k = E k) : FixedData E F := by
  constructor
  · filter_upwards [h.support, he] with k hk e
    rwa [← e]
  · filter_upwards [h.agree, he] with k hk e
    filter_upwards [hk, he] with j hj e'
    rwa [← e, ← e']

/-- Enlarging the support is harmless after possible periodic aliases disappear. -/
theorem mono (h : FixedData D F) (hL : Tendsto L atTop atTop) (hs : F ⊆ G) :
    FixedData D G := by
  have hi := hL.eventually (eventually_injOn G)
  constructor
  · filter_upwards [h.support] with k hk f hf using hk f (fun e ↦ hf (flags_mono _ hs e))
  filter_upwards [hi, h.support, h.agree] with k ik sk ek
  filter_upwards [hi, h.support, ek] with j ij sj ej p hp
  by_cases hf : p ∈ F
  · exact ej p hf
  have outside {m : ℕ} (im : Set.InjOn (proj m) G) : proj m p ∉ flags m F := by
    intro hm
    obtain ⟨q, hq, e⟩ := mem_image.mp hm
    exact hf (im (hs hq) hp e ▸ hq)
  obtain ⟨dw, dm, dt⟩ := sk _ (outside ik)
  obtain ⟨ew, em, et⟩ := sj _ (outside ij)
  exact ⟨dw.trans ew.symm, by simp [dw], by simp [dw], dt.trans et.symm, dm.trans em.symm⟩

/-- A fixed prefix and marked step preserve stability. No disjointness assumptions are
needed as the source field is overwritten in the same order on each torus. -/
theorem mark (h : FixedData D F) (hL : Tendsto L atTop atTop)
    (lam : ℝ) (x : ℤ × ℤ) (l : List ℤ) (a : ℤ) :
    FixedData (fun k ↦ (D k).mark lam (tile (L k) x) l a) (F ∪ markPorts x l a) := by
  let S := F ∪ markPorts x l a
  have hm : markPorts x l a ⊆ S := subset_union_right
  have hg : FixedData D S := h.mono hL subset_union_left
  constructor
  · filter_upwards [hg.support] with k hk f hf
    obtain ⟨hw, hs, ht⟩ := hk f hf
    have ho : f ∉ flags (L k) (markPorts x l a) := fun e ↦ hf (flags_mono _ hm e)
    simp only [markPorts, flags_insert, mem_insert, proj_across, proj_side_int, tile_endpoint,
      not_or] at ho
    refine ⟨hw, ?_, ?_⟩
    · simp [Diagram.mark, ho.1, ho.2.1, hs]
    · simp only [Diagram.mark, ht, pathString_zero _ ho.2.2, add_zero]
  have hi := hL.eventually (eventually_injOn S)
  simp only [markPorts, insert_subset_iff] at hm
  filter_upwards [hi, hg.agree] with k ik ek
  filter_upwards [hi, ek] with j ij ej p hp
  have hd := ej p hp
  refine ⟨hd.wall, hd.base, hd.high, congrArg₂ (· + ·) hd.string
    (pathString_eq _ ik ij hp hm.2.2), ?_⟩
  have e := proj_eq ik ij hp hm.1
  have e' := proj_eq ik ij hp hm.2.1
  simp only [proj_across, proj_side_int, tile_endpoint] at e e'
  simp only [Diagram.mark, e, e', hd.source]

end FixedData

/-- Route data kept fixed as the period grows. Integer directions include full turns. -/
structure Routes where
  x : ℤ × ℤ
  l : List ℤ
  m : List ℤ
  a : Fin 2 → ℤ
  b : ℤ

namespace Routes

variable (R : Routes) {seq : ℕ → TorusStencil} {lam : ℝ}

/-- The same prefixes and lifts are used on a tail of the sequence. -/
def Projects (seq : ℕ → TorusStencil) : Prop :=
  ∀ᶠ k in atTop, (seq k).v = tile (seq k).M R.x ∧ (seq k).l = R.l ∧
    (seq k).m = R.m ∧ (seq k).a = R.a ∧ (seq k).b = R.b

/-- A common planar support for both marked paths in every term of the stencil. -/
def ports : Finset Port :=
  (univ.biUnion fun e ↦ univ.biUnion fun i : Fin 2 ↦
    markPorts R.x (R.l ++ List.replicate i (R.a e)) (R.a e)) ∪
  (univ.biUnion fun j : Fin 2 ↦ markPorts R.x (R.m ++ List.replicate j R.b) R.b)

variable {R}

/-- One fixed support simultaneously suffices for the eight insertions, with no restriction
on the angle, the integer lifts or possible coincidences of the marked steps. -/
theorem Projects.inserted (h : R.Projects seq)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (hd : FixedData (fun k ↦ (seq k).D) F) (lam : ℝ) (e i j : Fin 2) :
    FixedData (fun k ↦ (seq k).inserted lam e i j) (F ∪ R.ports) := by
  have h₁ := hd.mark hM lam R.x (R.l ++ List.replicate i (R.a e)) (R.a e)
  have h₂ := h₁.mark hM lam R.x (R.m ++ List.replicate j R.b) R.b
  refine (h₂.mono hM ?_).congr ?_
  · refine union_subset (union_subset subset_union_left ?_) ?_
    · intro p hp
      exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨e, mem_univ _,
        mem_biUnion.mpr ⟨i, mem_univ _, hp⟩⟩))
    · intro p hp
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hp⟩))
  · filter_upwards [h] with k hk
    obtain ⟨hx, hl, hm, ha, hb⟩ := hk
    simp only [TorusStencil.inserted, hx, hl, hm, ha, hb]

/-- Consistent finite readings for all eight terms, with success test `Closes (F ∪ R.ports)`. -/
def Projects.trace (h : R.Projects seq)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (he : ∀ k, Even ((seq k).M : ℕ)) (hd : FixedData (fun k ↦ (seq k).D) F)
    (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3) (e i j : Fin 2) :
    TraceConsistency (fun k ↦ ((seq k).M : ℕ)) box
      (fun k ↦ ((seq k).inserted lam e i j).arrowInsertion lam) :=
  consistency hM he h₀ h₁ (h.inserted hM hd lam e i j).support (h.inserted hM hd lam e i j).agree

open MeasureTheory

/-- The trace required in `TorusStencil.Direct.of_fk_traces` for a fixed lifted stencil.
Only components meeting the common support must be finite almost surely. The bound on the
insertion is at fixed mesh and need only hold eventually in the period. -/
def Projects.localTrace {μ : Measure Plane} [IsProbabilityMeasure μ] {C B : ℝ}
    (h : R.Projects seq) (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop)
    (he : ∀ k, Even ((seq k).M : ℕ)) (hd : FixedData (fun k ↦ (seq k).D) F)
    (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3)
    (hμ : Converges atTop (fun k ↦ ((seq k).M : ℕ))
      (fun k ↦ (Diagram.empty (seq k).M).bondMean lam id (checker (he k) 0))
      (fun f ↦ ∫ ω, f ω ∂μ)) (hv : VarianceDecay (fun f ↦ ∫ ω, f ω ∂μ))
    (hC : 0 ≤ C) (ht : ∀ᶠ k in atTop, SeamTails lam C (he k))
    (hc : ∀ᵐ ω ∂μ, ∀ p ∈ F ∪ R.ports, (component ω p).Finite)
    (e i j : Fin 2) (hB : 0 ≤ B)
    (hb : ∀ᶠ k in atTop, ∀ σ, ‖((seq k).inserted lam e i j).arrowInsertion lam σ‖ ≤ B) :
    LocalTrace (arrowCylinders (even := he) h₀ h₁ hM hμ hv hC ht box)
      (fun k ↦ ((seq k).inserted lam e i j).arrowInsertion lam)
      (h.trace hM he hd h₀ h₁ e i j).value := by
  refine (h.trace hM he hd h₀ h₁ e i j).localTrace
    (P := fun k ↦ arrowLaw (seq k).M h₀ h₁) (μ := μ) _ ?_ hB hb
  exact hc.mono fun _ hω ↦ eventually_closes hω

end Routes
end StatMech.Tiles.PlaneTrace
