module

public import StatMech.FK.Tiles.BoxFrame
public import StatMech.FK.Tiles.NormalPerturbation
import Mathlib.Data.List.OfFn

/-!
# Centers of boxes along a path of axis cuts

At each cut the selected side retains some of the parent indices. Each retained index
then has two children, the original and its mirror. The resulting histories index boxes
even when their locations coincide. Only cuts on the given path contribute bits.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.Diagram.BoxFrame
open StatMech.Tiles.Diagram.Seam

variable {M d : ℕ} {ι α : Type}

/-- Selection in a torus child, before adjoining the mirror. -/
def Retains (s : Seam M × Bool) (u : Tile M) : Prop :=
  if s.2 then ¬Half s.1.1 s.1.2 u else Half s.1.1 s.1.2 u

/-- Reindex the two summands of a doubled box family by the reflection bit. -/
def copyEquiv (β : Type) : β ⊕ β ≃ β × Bool where
  toFun := Sum.elim (fun i ↦ (i, false)) (fun i ↦ (i, true))
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, _ | _⟩ <;> rfl

/-- One reflection bit for each surviving parent index, in either child. -/
def childEquiv (p : BoxFrame M) (s : Seam M × Bool) :
    (p.child s.1 s.2).ι ≃ {i : p.ι // Retains s (p.boxes.center i)} × Bool := by
  rcases s with ⟨s, _ | _⟩ <;> exact copyEquiv _

theorem child_center (p : BoxFrame M) (s : Seam M × Bool) (i : (p.child s.1 s.2).ι) :
    (p.child s.1 s.2).boxes.center i =
      if (p.childEquiv s i).2 then
        mirrorTile s.1.1 s.1.2 (p.boxes.center (p.childEquiv s i).1.val)
      else p.boxes.center (p.childEquiv s i).1.val := by
  rcases s with ⟨s, _ | _⟩ <;> cases i <;> rfl

/-- The torus cuts encountered on a menu path, in chronological order. -/
def branchCuts (cut : List Bool → Seam M) : List Bool → List (Seam M × Bool)
  | [] => []
  | b :: h => branchCuts cut h ++ [(cut h, b)]

@[simp] theorem length_branchCuts (cut : List Bool → Seam M) (h : List Bool) :
    (branchCuts cut h).length = h.length := by
  induction h <;> simp_all [branchCuts]

theorem follow_append (p : BoxFrame M) (cs ds : List (Seam M × Bool)) :
    p.follow (cs ++ ds) = (p.follow cs).follow ds := List.foldl_append

theorem node_eq_follow (p : BoxFrame M) (cut : List Bool → Seam M) (h : List Bool) :
    p.node cut h = p.follow (branchCuts cut h) := by
  induction h with
  | nil => rfl
  | cons b h ih => rw [node, ih, branchCuts, follow_append]; rfl

/-- Append terminal cuts to the preliminary menu path without losing its original indices. -/
theorem node_follow (p : BoxFrame M) (cut : List Bool → Seam M) (h : List Bool)
    (cs : List (Seam M × Bool)) :
    (p.node cut h).follow cs = p.follow (branchCuts cut h ++ cs) := by
  rw [node_eq_follow, follow_append]

/-- Centers of the initial stencil are indexed by its two markers. -/
theorem stencil_center (D : Diagram M) (lam : ℝ) (v : Tile M) (l m : List ℤ)
    (a : Fin 2 → ℤ) (b : ℤ) (i : Bool) :
    (stencil D lam v l m a b).boxes.center i = pathEnd v (if i then l else m) := by
  have h := (stencil_boxes D lam v l m a b).choose_spec
  cases i
  · exact h.2.1
  · exact h.1

/-- At each cut the incoming position must lie on the retained side. The new bit only
acts after this test. -/
def Survives : {d : ℕ} → (Fin d → α → Prop) → (Fin d → α → α) → (Fin d → Bool) → α → Prop
  | 0, _, _, _, _ => True
  | n + 1, keep, act, r, x =>
    Survives (Fin.init keep) (Fin.init act) (Fin.init r) x ∧
      keep (Fin.last n) (applyMirrors (Fin.init r) (Fin.init act) x)

/-- An original index and the bits of one surviving history. -/
abbrev History (start : ι → α) (keep : Fin d → α → Prop) (act : Fin d → α → α) :=
  {z : ι × (Fin d → Bool) // Survives keep act z.2 (start z.1)}

/-- A bijection with all surviving histories that gives the actual center at every index. -/
def Traced (q : BoxFrame M) (start : ι → α) (toTile : α → Tile M)
    (keep : Fin d → α → Prop) (act : Fin d → α → α) : Prop :=
  ∃ e : q.ι ≃ History start keep act, ∀ i,
    q.boxes.center i = toTile (applyMirrors (e i).val.2 act (start (e i).val.1))

private def extendHistory (start : ι → α) (keep : Fin (d + 1) → α → Prop)
    (act : Fin (d + 1) → α → α) :
    {z : History start (Fin.init keep) (Fin.init act) //
      keep (Fin.last d) (applyMirrors z.val.2 (Fin.init act) (start z.val.1))} × Bool ≃
      History start keep act where
  toFun x :=
    ⟨(x.1.val.val.1, Fin.snoc x.1.val.val.2 x.2), by
      simp only [Survives, Fin.init_snoc]
      exact ⟨x.1.val.property, x.1.property⟩⟩
  invFun z :=
    (⟨⟨(z.val.1, Fin.init z.val.2), z.property.1⟩, z.property.2⟩, z.val.2 (Fin.last d))
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      simp only [Fin.init_snoc]
    · simp only [Fin.snoc_last]
  right_inv z := Subtype.ext (Prod.ext rfl (Fin.snoc_init_self ..))

variable {q : BoxFrame M} {start : ι → α} {toTile : α → Tile M}

/-- The number of boxes is bounded by the number of original indices times the number
of bit words on the path, even if multiple boxes have the same center. -/
theorem Traced.card_le [Fintype ι] {keep : Fin d → α → Prop} {act : Fin d → α → α}
    (h : q.Traced start toTile keep act) : Fintype.card q.ι ≤ Fintype.card ι * 2 ^ d := by
  obtain ⟨e, _⟩ := h
  have hle := Fintype.card_le_of_injective (fun i ↦ (e i).val)
    (Subtype.val_injective.comp e.injective)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- Start the enumeration from any coordinates for the given boxes. -/
theorem trace_empty (p : BoxFrame M) (start : p.ι → α) (toTile : α → Tile M)
    (h : ∀ i, p.boxes.center i = toTile (start i))
    (keep : Fin 0 → α → Prop) (act : Fin 0 → α → α) :
    p.Traced start toTile keep act := by
  let e : p.ι ≃ History start keep act :=
    { toFun := fun i ↦ ⟨(i, Fin.elim0), trivial⟩
      invFun := fun z ↦ z.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }
  exact ⟨e, h⟩

/-- It suffices to check the ordered side test at the surviving incoming centers.
Both children keep the original index and append the actual mirror bit. -/
theorem Traced.child (s : Seam M × Bool) {keep : Fin (d + 1) → α → Prop}
    {act : Fin (d + 1) → α → α}
    (h : q.Traced start toTile (Fin.init keep) (Fin.init act))
    (side : ∀ z : History start (Fin.init keep) (Fin.init act),
      let x := applyMirrors z.val.2 (Fin.init act) (start z.val.1)
      Retains s (toTile x) ↔ keep (Fin.last d) x)
    (mirror : ∀ x, mirrorTile s.1.1 s.1.2 (toTile x) = toTile (act (Fin.last d) x)) :
    (q.child s.1 s.2).Traced start toTile keep act := by
  obtain ⟨e, he⟩ := h
  let f := e.subtypeEquiv
    (p := fun i ↦ Retains s (q.boxes.center i))
    (q := fun z ↦ keep (Fin.last d) (applyMirrors z.val.2 (Fin.init act) (start z.val.1)))
    (fun i ↦ by rw [he]; exact side (e i))
  refine ⟨((q.childEquiv s).trans (f.prodCongr (Equiv.refl Bool))).trans
    (extendHistory start keep act), fun i ↦ ?_⟩
  let z := q.childEquiv s i
  change _ = toTile (applyMirrors (Fin.snoc (e z.1.val).val.2 z.2) act (start (e z.1.val).val.1))
  rw [child_center, he, applyMirrors, Fin.init_snoc, Fin.snoc_last]
  change (if z.2 then _ else _) = _
  split
  · exact mirror _
  · rfl

private theorem follow_succ (p : BoxFrame M) (cs : Fin (d + 1) → Seam M × Bool) :
    p.follow (List.ofFn cs) =
      (p.follow (List.ofFn (Fin.init cs))).child (cs (Fin.last d)).1 (cs (Fin.last d)).2 := by
  rw [List.ofFn_succ', List.concat_eq_append, follow_append]
  rfl

/-- For any axis sequence on the torus, retain exactly those histories passing the
actual half tests. No separation or geometric clearance is required for this identity. -/
theorem trace_ofFn (p : BoxFrame M) (cs : Fin d → Seam M × Bool) :
    (p.follow (List.ofFn cs)).Traced p.boxes.center id (fun i ↦ Retains (cs i))
      (fun i ↦ mirrorTile (cs i).1.1 (cs i).1.2) := by
  induction d with
  | zero => exact trace_empty p p.boxes.center id (fun _ ↦ rfl) _ _
  | succ d ih =>
    rw [follow_succ]
    exact Traced.child (cs (Fin.last d)) (ih (Fin.init cs)) (fun _ ↦ Iff.rfl) (fun _ ↦ rfl)

/-- Enumerate the actual boxes after following any chronological list of cuts. -/
theorem trace_follow (p : BoxFrame M) (cs : List (Seam M × Bool)) :
    (p.follow cs).Traced p.boxes.center id (fun i ↦ Retains (cs.get i))
      (fun i ↦ mirrorTile (cs.get i).1.1 (cs.get i).1.2) := by
  have h := p.trace_ofFn cs.get
  rw [List.ofFn_get] at h
  exact h

/-- A menu path and subsequent terminal cuts share one history, with no off-path bits. -/
theorem trace_node_follow (p : BoxFrame M) (cut : List Bool → Seam M) (h : List Bool)
    (cs : List (Seam M × Bool)) :
    let ds := branchCuts cut h ++ cs
    ((p.node cut h).follow cs).Traced p.boxes.center id (fun i ↦ Retains (ds.get i))
      (fun i ↦ mirrorTile (ds.get i).1.1 (ds.get i).1.2) := by
  rw [node_follow]
  exact p.trace_follow _

variable {B K : ℕ}

/-- Distance from the origin after any sequence of integer cuts, including histories
subsequently discarded. A reflected lower left corner shifts by at most `2*K+1` in
absolute coordinate magnitude at a cut in `[-K,K]`. -/
theorem normal_axisTiles_le (a : Bool) (v r : Fin d → Bool) (c : Fin d → ℤ) (x : ℤ × ℤ)
    (hx : |normal a x| ≤ B) (hc : ∀ i, |c i| ≤ K) :
    |normal a (axisTiles v r c x)| ≤ ((B + d * (2 * K + 1) : ℕ) : ℤ) := by
  have step (b : Bool) (k : ℤ) (hk : |k| ≤ K) (u : ℤ × ℤ) :
      |normal a (reflectTile b k u)| ≤ |normal a u| + 2 * (K : ℤ) + 1 := by
    have := abs_le.mp hk
    have hu := abs_le.mp (le_refl |normal a u|)
    rw [abs_le]
    cases a <;> cases b <;>
      simp only [normal, reflectTile, Bool.false_eq_true, ite_false, ite_true] at hu ⊢ <;> omega
  induction d with
  | zero => simpa [axisTiles, applyMirrors] using hx
  | succ d ih =>
    have h := ih (Fin.init v) (Fin.init r) (Fin.init c) (fun i ↦ hc i.castSucc)
    let u := axisTiles (Fin.init v) (Fin.init r) (Fin.init c) x
    have hs := step (!(v (Fin.last d))) _ (hc (Fin.last d)) u
    change |normal a u| ≤ _ at h
    rw [Nat.succ_mul]
    change |normal a (if r (Fin.last d) then reflectTile (!(v (Fin.last d))) (c (Fin.last d)) u
      else u)| ≤ _
    split <;> omega

/-- Integer cuts in the history convention. `v i` means vertical. `lower i` chooses
which half comes first and `right i` chooses the second child. -/
def latticeCuts (M : ℕ) (v lower right : Fin d → Bool) (c : Fin d → ℤ) (i : Fin d) :
    Seam M × Bool :=
  ((!v i, key M (lower i) (c i)), right i)

/-- The selected side in the integer chart. A tile whose lower left corner is on
the cut belongs to the upper side. -/
def orderedSide (v lower right : Fin d → Bool) (c : Fin d → ℤ) (i : Fin d) (x : ℤ × ℤ) : Prop :=
  if lower i != right i then normal (!v i) x < c i else c i ≤ normal (!v i) x

private theorem retains_lift_iff [NeZero M] (he : Even M) (v lower right : Fin d → Bool)
    (c : Fin d → ℤ) (i : Fin d) (x : ℤ × ℤ)
    (h : |normal (!v i) x| + |c i| < (M / 2 : ℕ)) :
    Retains (latticeCuts M v lower right c i) (Seam.lift M x) ↔
      orderedSide v lower right c i x := by
  have hu : normal (!v i) (Seam.lift M x) = ((normal (!v i) x : ℤ) : ZMod M) := by
    cases hv : v i <;> rfl
  have := abs_le.mp (le_refl |normal (!v i) x|)
  have hc := abs_le.mp (le_refl |c i|)
  have hh := half_iff (c := c i) he (lower i) hu (by omega) (by omega)
  simp only [Retains, latticeCuts, orderedSide, hh]
  cases hl : lower i <;> cases hr : right i <;> simp

/-- Exact ordered history enumeration on a sufficiently large even torus. The room
bound uses only the initial corners, the number of cuts and their maximum magnitude. -/
theorem trace_lattice (p : BoxFrame M) (he : Even M) (x : p.ι → ℤ × ℤ)
    (hx : ∀ i, p.boxes.center i = Seam.lift M (x i)) (hB : ∀ i a, |normal a (x i)| ≤ B)
    (v lower right : Fin d → Bool) (c : Fin d → ℤ) (hc : ∀ i, |c i| ≤ K)
    (hM : B + d * (2 * K + 1) < M / 2) :
    (p.follow (List.ofFn (latticeCuts M v lower right c))).Traced x (Seam.lift M)
      (orderedSide v lower right c) (fun i ↦ reflectTile (!v i) (c i)) := by
  induction d with
  | zero => exact trace_empty p x (Seam.lift M) hx _ _
  | succ d ih =>
    rw [Nat.succ_mul] at hM
    rw [follow_succ]
    apply Traced.child (latticeCuts M v lower right c (Fin.last d))
    · exact ih (Fin.init v) (Fin.init lower) (Fin.init right) (Fin.init c)
        (fun i ↦ hc i.castSucc) (by omega)
    · intro z
      have : NeZero M := ⟨by omega⟩
      apply retains_lift_iff he v lower right c (Fin.last d)
      have h := normal_axisTiles_le (!(v (Fin.last d))) (Fin.init v) z.val.2 (Fin.init c)
        (x z.val.1) (hB _ _) (K := K) (fun i ↦ hc i.castSucc)
      have hl := hc (Fin.last d)
      apply lt_of_le_of_lt (add_le_add h hl)
      omega
    · exact mirrorTile_lift he _ _ _

/-- On an actual menu path followed by terminal folds, each final box corresponds to
exactly one surviving pair of original index and reflection word. Its torus tile and its
scaled center are computed from that same word, at any mesh size. -/
theorem lattice_histories (p : BoxFrame M) (cut : List Bool → Seam M) (h : List Bool)
    (cs : List (Seam M × Bool)) (he : Even M) (x : p.ι → ℤ × ℤ)
    (hx : ∀ i, p.boxes.center i = Seam.lift M (x i)) (hB : ∀ i a, |normal a (x i)| ≤ B)
    (v lower right : Fin d → Bool) (c : Fin d → ℤ) (hc : ∀ i, |c i| ≤ K)
    (hM : B + d * (2 * K + 1) < M / 2)
    (path : branchCuts cut h ++ cs = List.ofFn (latticeCuts M v lower right c)) :
    let q := (p.node cut h).follow cs
    ∃ e : q.ι ≃ History x (orderedSide v lower right c) (fun i ↦ reflectTile (!v i) (c i)),
      ∀ i, let z := (e i).val
           let u := axisTiles v z.2 c (x z.1)
           q.boxes.center i = Seam.lift M u ∧
             ∀ μ, scaledCenter μ u =
               AxisHistory.position v z.2 (fun j ↦ μ * c j) (scaledCenter μ (x z.1)) := by
  rw [node_follow, path]
  obtain ⟨e, hc'⟩ := p.trace_lattice he x hx hB v lower right c hc hM
  exact ⟨e, fun i ↦ ⟨hc' i, fun μ ↦ scaledCenter_axisTiles μ _ _ _ _⟩⟩

end StatMech.Tiles.Diagram.BoxFrame
