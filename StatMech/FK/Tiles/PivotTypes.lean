module

public import StatMech.FK.Tiles.LatticeRoot
public import StatMech.FK.Tiles.PhysicalRows
import Mathlib.Data.List.OfFn

/-!
# The choices and phases of a physical pivot

The same history that locates each surviving box determines its coefficients. At an axis
cut or a diagonal extraction the retained factor keeps its phases and the mirrored factor
conjugates them. Thus the label of a selected row determines its number of choices, even
when some choices give identical terms.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace StatMech.Tiles
open Diagram Diagram.Inventory Diagram.StencilBoxes

namespace Diagram.StencilBoxes

/-- A box uses the original enumeration for its label and conjugates every coefficient
exactly when the copy has odd reflection parity. -/
def HasPhase {a : ℕ} (f : Fin (a + 1) → ℂ) (label odd : Bool) : Prop :=
  ∃ h : a = arity label, ∀ i, f i =
    let w := coeff label (Fin.cast (congrArg Nat.succ h) i)
    if odd then conj w else w

variable {a : ℕ} {f : Fin (a + 1) → ℂ} {label odd : Bool}

theorem HasPhase.mirror (h : HasPhase f label odd) :
    HasPhase (fun i ↦ conj (f i)) label (!odd) := by
  obtain ⟨eq, hf⟩ := h
  refine ⟨eq, fun i ↦ ?_⟩
  simp only [hf]
  cases odd <;> simp

theorem HasPhase.choices (h : HasPhase f label odd) : a + 1 = if label then 4 else 2 := by
  obtain ⟨rfl, _⟩ := h
  cases label <;> rfl

end Diagram.StencilBoxes

/-- Both initial boxes of the labeled lattice stencil start in even parity. -/
theorem TorusStencil.initial_phase (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ)
    (T R : Flag t.M → ℝ) (i : Bool) :
    HasPhase ((t.initial lam G T R).boxes.coeff i) i false :=
  ⟨rfl, fun _ ↦ rfl⟩

namespace Diagram.BoxFrame
open Diagram.Seam

variable {M n d : ℕ} {p : BoxFrame M} {tag : p.ι → Bool}

/-- Toggle once per actual mirror in the chronological history. -/
def reflectionParity (r : Fin d → Bool) : Bool :=
  applyMirrors r (fun _ b ↦ !b) false

private theorem child_phase (s : Seam M × Bool) (i : (p.child s.1 s.2).ι) {c odd : Bool}
    (h : HasPhase (p.boxes.coeff (p.childEquiv s i).1.val) c odd) :
    HasPhase ((p.child s.1 s.2).boxes.coeff i) c
      (if (p.childEquiv s i).2 then !odd else odd) := by
  rcases s with ⟨s, _ | _⟩ <;> cases i <;> first | exact h | exact h.mirror

-- The side test on the incoming position is independent of the new bit.
private def snocSurvivor {ι : Type} (old side : ι × (Fin d → Bool) → Prop) :
    {z : Subtype old // side z.val} × Bool ≃
      {z : ι × (Fin (d + 1) → Bool) // old (z.1, Fin.init z.2) ∧ side (z.1, Fin.init z.2)} := by
  let snoc := (Equiv.prodAssoc ι (Fin d → Bool) Bool).trans
    ((Equiv.refl ι).prodCongr ((Equiv.prodComm _ _).trans
      (Fin.snocEquiv fun _ : Fin (d + 1) ↦ Bool)))
  refine ((Equiv.subtypeSubtypeEquivSubtypeInter old side).prodCongr (Equiv.refl Bool)).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans (snoc.subtypeEquiv ?_))
  intro z
  simp [snoc, Fin.snocEquiv_apply]

private theorem trace_pivots_ofFn (seed : ∀ i, HasPhase (p.boxes.coeff i) (tag i) false)
    (cs : Fin d → Seam M × Bool) :
    let q := p.follow (List.ofFn cs)
    let act := fun i ↦ mirrorTile (cs i).1.1 (cs i).1.2
    ∃ b : q.ι ≃ History p.boxes.center (fun i ↦ Retains (cs i)) act, ∀ i,
      q.boxes.center i = applyMirrors (b i).val.2 act (p.boxes.center (b i).val.1) ∧
      HasPhase (q.boxes.coeff i) (tag (b i).val.1) (reflectionParity (b i).val.2) := by
  induction d with
  | zero =>
    refine ⟨{ toFun := fun i ↦ ⟨(i, Fin.elim0), trivial⟩
              invFun := fun z ↦ z.val.1
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) },
      fun i ↦ ⟨rfl, seed i⟩⟩
  | succ d ih =>
    let q := p.follow (List.ofFn (Fin.init cs))
    let s := cs (Fin.last d)
    let act := fun i ↦ mirrorTile (cs i).1.1 (cs i).1.2
    let old (z : p.ι × (Fin d → Bool)) :=
      Survives (fun i ↦ Retains (Fin.init cs i)) (Fin.init act) z.2 (p.boxes.center z.1)
    let side (z : p.ι × (Fin d → Bool)) :=
      Retains s (applyMirrors z.2 (Fin.init act) (p.boxes.center z.1))
    obtain ⟨e, he⟩ := ih (Fin.init cs)
    let f := e.subtypeEquiv (p := fun i ↦ Retains s (q.boxes.center i))
      (q := fun z ↦ side z.val) (fun i ↦ by unfold q; rw [(he i).1]; rfl)
    have step : p.follow (List.ofFn cs) = q.child s.1 s.2 := by
      rw [List.ofFn_succ', List.concat_eq_append, follow_append]
      rfl
    rw [step]
    refine ⟨((q.childEquiv s).trans (f.prodCongr (Equiv.refl Bool))).trans
      (snocSurvivor old side), fun i ↦ ?_⟩
    let z := q.childEquiv s i
    let y := (e z.1.val).val
    change (q.child s.1 s.2).boxes.center i =
        applyMirrors (Fin.snoc y.2 z.2) act (p.boxes.center y.1) ∧
      HasPhase ((q.child s.1 s.2).boxes.coeff i) (tag y.1) (reflectionParity (Fin.snoc y.2 z.2))
    rw [q.child_center s i, applyMirrors, Fin.init_snoc, Fin.snoc_last]
    constructor
    · change (if z.2 then mirrorTile s.1.1 s.1.2 (q.boxes.center z.1.val)
        else q.boxes.center z.1.val) = _
      unfold q
      rw [(he z.1.val).1]
      rfl
    · rw [reflectionParity, applyMirrors, Fin.init_snoc, Fin.snoc_last]
      exact child_phase (p := q) s i (he z.1.val).2

/-- The axis history of each box controls both its location and its phase. Distinct
survivors need not have distinct torus centers. -/
theorem trace_pivots (seed : ∀ i, HasPhase (p.boxes.coeff i) (tag i) false)
    (cs : List (Seam M × Bool)) :
    ∃ b : (p.follow cs).ι ≃ p.Copies cs, ∀ i,
      (p.follow cs).boxes.center i = destination (b i) ∧
      HasPhase ((p.follow cs).boxes.coeff i) (tag (b i).val.1) (reflectionParity (b i).val.2) := by
  have h := trace_pivots_ofFn seed cs.get
  rw [List.ofFn_get] at h
  exact h

namespace CenterRows

variable {U : Projected} {z : p.CenterRows U n} {odd : p.ι → Bool}

/-- Every physical index has the enumeration and phase specified by its label and parity. -/
def Typed (z : p.CenterRows U n) (odd : p.ι → Bool) : Prop :=
  ∀ i, HasPhase (p.boxes.coeff i) (z.tag i) (odd i)

/-- Each listed pivot has one physical box with its exact signed row, type, number of
choices and coefficient at every choice. -/
theorem Typed.pivot (h : z.Typed odd) (hn : 0 < n) {t : ℤ} {c : Bool}
    (ht : ((t : ℝ) / n, c) ∈ U.copies) :
    ∃! i, z.row i = t ∧ z.tag i = c ∧ (p.boxes.arity i + 1 = if c then 4 else 2) ∧
      HasPhase (p.boxes.coeff i) c (odd i) := by
  obtain ⟨i, hi, hu⟩ := z.covers.unique _ ht
  have row : (z.row i : ℝ) / n = (t : ℝ) / n := congrArg Prod.fst hi
  have lab : z.tag i = c := congrArg Prod.snd hi
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq := (div_left_inj₀ hn'.ne').mp row
  have phase : HasPhase (p.boxes.coeff i) c (odd i) := lab ▸ h i
  refine ⟨i, ⟨by exact_mod_cast eq, lab, phase.choices, phase⟩, ?_⟩
  intro j hj
  apply hu j
  simp only [hj.1, hj.2.1]

/-- The two summands of a diagonal product are the original and the conjugate copy. -/
def bandParity (odd : p.ι → Bool) (k : ℤ) (s : Bool) (tags : List (FeatureLog M)) :
    (p.bandSide k s tags).ι → Bool :=
  Sum.elim (fun i ↦ odd i.val) (fun i ↦ !odd i.val)

/-- Parity and the enumeration of the choices are preserved under every diagonal
step, with a single parity toggle on the reflected factor. -/
theorem Typed.bandSide [NeZero M] (h : z.Typed odd) (hn : 0 < n) {k : ℤ} (s : Bool)
    (tags : List (FeatureLog M)) (room : ∀ i, 2 * |k - z.row i| < (M : ℤ)) :
    (z.bandSide hn s tags room).Typed (bandParity (p := p) odd k s tags) := by
  rintro (i | i)
  · exact h i.val
  · exact (h i.val).mirror

end CenterRows

namespace Readout
open Classical

variable {α : Type} {grid : Finset (α × Bool)} {cs : List (Seam M × Bool)} {gap : ℝ}
  {e : ↥grid ↪ p.Copies cs} {L : p.Copies cs → ℤ × ℤ} {guards : Set ℝ}

/-- The actual rows are typed using the same bijection that assigns the integer lifts.
The lifts need only be separated in projection. -/
theorem typed_centerRows (seed : ∀ i, HasPhase (p.boxes.coeff i) (tag i) false)
    (center : ∀ i, destination i = Diagram.Seam.lift M (L i))
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|)
    (hg : 0 < gap) (order : List (p.Copies cs))
    (perm : List.Perm order (grid.attach.map e).toList) :
    ∃ (b : (p.follow cs).ι ≃ p.Copies cs)
      (hc : ∀ i, (p.follow cs).boxes.center i = Diagram.Seam.lift M (L (b i))),
      (centerRows (tag := tag) (guards := guards) b hc apart hg order perm).Typed
        (fun i ↦ reflectionParity (b i).val.2) := by
  obtain ⟨b, hb⟩ := trace_pivots seed cs
  exact ⟨b, fun i ↦ (hb i).1.trans (center _), fun i ↦ (hb i).2⟩

/-- To verify the physical readout it suffices to realize the states with their typed
rows. No uniqueness assumption on the torus lifts is needed. -/
theorem physical_of_pivots {realizes : ℕ → Comb M → Projected → Prop}
    (seed : ∀ i, HasPhase (p.boxes.coeff i) (tag i) false)
    (center : ∀ i, destination i = Diagram.Seam.lift M (L i))
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|)
    (hg : 0 < gap)
    (physical : ∀ order, List.Perm order (grid.attach.map e).toList →
      let A := markers tag e L n guards
      let U := A.readout order A.time A.protectedLevels
      U.Safe gap → ∀ (z : (p.follow cs).CenterRows U n) odd,
        z.Typed odd → realizes d (p.follow cs).terms U) :
    Physical tag e L guards (p.follow cs) n d gap realizes := by
  intro _ _ order perm safe
  obtain ⟨_, _, typed⟩ := typed_centerRows (guards := guards) seed center apart hg order perm
  exact physical order perm safe _ _ typed

end Readout
end Diagram.BoxFrame

namespace TorusStencil
open Diagram.BoxFrame Diagram.BoxFrame.Readout Classical

variable (t : TorusStencil) (lam : ℝ) (G : ℝ → ℝ) (T R : Flag t.M → ℝ)
  {α : Type} {grid : Finset (α × Bool)} {cs : List (BoxFrame.Seam t.M × Bool)}
  {n : ℕ} {gap : ℝ} {guards : Set ℝ}

local notation "root" => t.initial lam G T R

/-- For the concrete lattice stencil, the inverse history bijection identifies each
selected grid point with its surviving physical factor. The same rows and parities
work for all points and are ready for the next diagonal cut. -/
theorem selected_pivots (e : ↥grid ↪ (root).Copies cs) (L : (root).Copies cs → ℤ × ℤ)
    (center : ∀ i, destination i = Diagram.Seam.lift t.M (L i))
    (kind : ∀ x, (e x).val.1 = x.val.2)
    (apart : ∀ i j, i ≠ j → 2 * gap < |intercept n (L i) - intercept n (L j)|)
    (hg : 0 < gap) (order : List ((root).Copies cs))
    (perm : List.Perm order (grid.attach.map e).toList) :
    let A := markers id e L n guards
    let U := A.readout order A.time A.protectedLevels
    let B := (root).follow cs
    ∃ (b : B.ι ≃ (root).Copies cs) (z : B.CenterRows U n),
      z.Typed (fun i ↦ reflectionParity (b i).val.2) ∧
      ∀ x, let i := b.symm (e x)
           B.boxes.center i = Diagram.Seam.lift t.M (L (e x)) ∧
           z.row i = (L (e x)).2 - (L (e x)).1 ∧ z.tag i = x.val.2 ∧
           (B.boxes.arity i + 1 = if x.val.2 then 4 else 2) ∧
           HasPhase (B.boxes.coeff i) x.val.2 (reflectionParity (e x).val.2) := by
  obtain ⟨b, hc, typed⟩ := typed_centerRows (p := root) (tag := id) (guards := guards)
    (t.initial_phase lam G T R) center apart hg order perm
  refine ⟨b, _, typed, fun x ↦ ?_⟩
  let i := b.symm (e x)
  have eq : b i = e x := b.apply_symm_apply _
  have hi := hc i
  have phase := typed i
  change HasPhase _ (b i).val.1 (reflectionParity (b i).val.2) at phase
  rw [eq, kind] at phase
  rw [eq] at hi
  refine ⟨hi, ?_, ?_, phase.choices, phase⟩
  · change (L (b i)).2 - (L (b i)).1 = _
    rw [eq]
  · change (b i).val.1 = x.val.2
    rw [eq, kind]

end TorusStencil

namespace AngularFamily.MedianBand
open Diagram.BoxFrame Diagram.BoxFrame.DiagonalModel

/-- At an actual median split identify the pivot, and pass the phase invariant on to
the two physical products used by the diagonal model. -/
theorem typed_products {ν : Type*} {F : AngularFamily ν} {p : ν} {d n r M : ℕ} [NeZero M]
    {U : Projected} {c : Bool} {t lo hi : ℤ} {B : BoxFrame M} {tags : List (FeatureLog M)}
    {odd : B.ι → Bool} (h : F.MedianBand n r p d U t lo hi c) (hn : 0 < n)
    {z : B.CenterRows U n} (typed : z.Typed odd)
    (chart : ∀ i, Projected.LatticeBand.InChart M r lo hi (z.row i))
    (model : B.DiagonalModel U n r lo hi tags) :
    let sides := h.products hn z chart model
    (∃! i, z.row i = t ∧ z.tag i = c ∧ (B.boxes.arity i + 1 = if c then 4 else 2) ∧
      HasPhase (B.boxes.coeff i) c (odd i)) ∧
    sides.1.Typed (CenterRows.bandParity (p := B) odd lo true (lowerTags lo tags)) ∧
    sides.2.1.Typed (CenterRows.bandParity (p := B) odd hi false (upperTags lo tags)) := by
  have room (k : ℤ) (hk : k = lo ∨ k = hi) (i : B.ι) : 2 * |k - z.row i| < (M : ℤ) := by
    have hp := h.band.pivot
    have hc := chart i
    unfold Projected.LatticeBand.InChart at hc
    rw [abs_eq_max_neg]
    omega
  refine ⟨typed.pivot hn ?_, typed.bandSide hn true _ (room lo (.inl rfl)),
    typed.bandSide hn false _ (room hi (.inr rfl))⟩
  obtain ⟨xs, ys, eq, _⟩ := h.pivot
  simp [eq]

end AngularFamily.MedianBand
end StatMech.Tiles
