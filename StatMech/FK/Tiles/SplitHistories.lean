module

public import StatMech.FK.Tiles.GridReadout
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Row and column histories of the same marker

Horizontal cuts test and change only the ordinate. The subsequent vertical cuts see
the original abscissa. Concatenating the two reflection words therefore counts copies
by their histories, even if some of their final coordinates agree.
-/

@[expose] public section
noncomputable section
namespace StatMech.Tiles.SplitHistories

open Diagram Diagram.BoxFrame Diagram.Seam

variable {X Y : Type} {m n d : ℕ}

/-- The two words are recoverable independently of all coordinates and side tests. -/
theorem bits_injective : Function.Injective
    (fun b : (Fin m → Bool) × (Fin n → Bool) ↦ Fin.append b.1 b.2) :=
  (Fin.appendEquiv m n).injective

private theorem append_zero (a : Fin m → X) (b : Fin 0 → X) : Fin.append a b = a :=
  Fin.append_right_nil a b rfl

private theorem append_succ (a : Fin m → X) (b : Fin (n + 1) → X) :
    Fin.append a b = Fin.snoc (Fin.append a (Fin.init b)) (b (Fin.last n)) := by
  rw [← Fin.append_snoc, Fin.snoc_init_self]

/-- For consecutive blocks the second starts at the output of the first. The test at
the first cut of the second block is still performed before applying its bit. -/
theorem append (a : Fin m → X → Prop) (b : Fin n → X → Prop)
    (f : Fin m → X → X) (g : Fin n → X → X) (r : Fin m → Bool) (s : Fin n → Bool) (x : X) :
    (Survives (Fin.append a b) (Fin.append f g) (Fin.append r s) x ↔
      Survives a f r x ∧ Survives b g s (applyMirrors r f x)) ∧
    applyMirrors (Fin.append r s) (Fin.append f g) x = applyMirrors s g (applyMirrors r f x) := by
  induction n with
  | zero => simp only [append_zero, Survives, applyMirrors, and_true, iff_self, and_self]
  | succ n ih =>
    obtain ⟨hs, he⟩ := ih (Fin.init b) (Fin.init g) (Fin.init s)
    rw [append_succ a b, append_succ f g, append_succ r s]
    simp only [Survives, applyMirrors, Fin.init_snoc, Fin.snoc_last, hs, he, and_assoc,
      iff_self, and_self]

private theorem transport (e : X → Y) (a : Fin d → X → Prop) (b : Fin d → Y → Prop)
    (f : Fin d → X → X) (g : Fin d → Y → Y) (r : Fin d → Bool) (x : X)
    (test : ∀ i z, b i (e z) ↔ a i z) (step : ∀ i z, g i (e z) = e (f i z)) :
    (Survives b g r (e x) ↔ Survives a f r x) ∧
      applyMirrors r g (e x) = e (applyMirrors r f x) := by
  induction d with
  | zero => exact ⟨Iff.rfl, rfl⟩
  | succ d ih =>
    obtain ⟨hs, he⟩ := ih (Fin.init a) (Fin.init b) (Fin.init f) (Fin.init g) (Fin.init r)
      (fun i ↦ test i.castSucc) (fun i ↦ step i.castSucc)
    constructor
    · rw [Survives, Survives, hs, he, test]
    rw [applyMirrors, applyMirrors, he, step]
    split <;> rfl

/-- Separate row and column histories give exactly the surviving joint histories.
Their two outputs use the very same bits as the joint history. -/
theorem product (a : Fin m → Y → Prop) (b : Fin n → X → Prop)
    (f : Fin m → Y → Y) (g : Fin n → X → X) (r : Fin m → Bool) (s : Fin n → Bool)
    (p : X × Y) :
    let keep := Fin.append (fun i (q : X × Y) ↦ a i q.2) (fun i q ↦ b i q.1)
    let act := Fin.append (fun i (q : X × Y) ↦ (q.1, f i q.2)) (fun i q ↦ (g i q.1, q.2))
    (Survives keep act (Fin.append r s) p ↔ Survives a f r p.2 ∧ Survives b g s p.1) ∧
      applyMirrors (Fin.append r s) act p = (applyMirrors s g p.1, applyMirrors r f p.2) := by
  obtain ⟨x, y⟩ := p
  dsimp only
  obtain ⟨hr, hy⟩ := transport (fun t ↦ (x, t)) a (fun i q ↦ a i q.2)
    f (fun i q ↦ (q.1, f i q.2)) r y (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  obtain ⟨hc, hx⟩ := transport (fun t ↦ (t, applyMirrors r f y)) b (fun i q ↦ b i q.1)
    g (fun i q ↦ (g i q.1, q.2)) s x (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  rw [(append ..).1, (append (fun i (q : X × Y) ↦ a i q.2)
    (fun i (q : X × Y) ↦ b i q.1) ..).2, hr, hy, hc, hx]
  exact ⟨Iff.rfl, rfl⟩

/-- Horizontal seams first, vertical seams last, in the convention of `axisTiles`. -/
def axes (m n : ℕ) : Fin (m + n) → Bool :=
  Fin.append (fun _ : Fin m ↦ false) (fun _ : Fin n ↦ true)

/-- On integer lower left corners the prefix excludes the cut and the suffix includes it.
The second child reverses the side chosen for the first. -/
def side (lower right : Fin d → Bool) (k : Fin d → ℤ) (i : Fin d) (z : ℤ) : Prop :=
  if lower i != right i then z < k i else k i ≤ z

/-- Reflect a unit interval in its cut, recording the new lower endpoint. -/
def reflect (k : Fin d → ℤ) (i : Fin d) (z : ℤ) : ℤ := 2 * k i - 1 - z

variable (loR riR : Fin m → Bool) (loC riC : Fin n → Bool) (a : Fin m → ℤ) (b : Fin n → ℤ)

/-- The product calculation on integer corners with the side convention of
`BoxFrame.lattice_histories`. This includes all choices of children on either axis. -/
theorem integer (r : Fin m → Bool) (s : Fin n → Bool) (p : ℤ × ℤ) :
    let keep := orderedSide (axes m n) (Fin.append loR loC) (Fin.append riR riC) (Fin.append a b)
    let act := fun i ↦ reflectTile (!(axes m n i)) (Fin.append a b i)
    (Survives keep act (Fin.append r s) p ↔
      Survives (side loR riR a) (reflect a) r p.2 ∧ Survives (side loC riC b) (reflect b) s p.1) ∧
    axisTiles (axes m n) (Fin.append r s) (Fin.append a b) p =
      (applyMirrors s (reflect b) p.1, applyMirrors r (reflect a) p.2) := by
  have hk : orderedSide (axes m n) (Fin.append loR loC) (Fin.append riR riC) (Fin.append a b) =
      Fin.append (fun i (q : ℤ × ℤ) ↦ side loR riR a i q.2) (fun i q ↦ side loC riC b i q.1) := by
    funext i q
    cases i using Fin.addCases <;> simp [orderedSide, side, axes, normal]
  have ha : (fun i ↦ reflectTile (!(axes m n i)) (Fin.append a b i)) =
      Fin.append (fun i (q : ℤ × ℤ) ↦ (q.1, reflect a i q.2))
        (fun i q ↦ (reflect b i q.1, q.2)) := by
    funext i q
    cases i using Fin.addCases <;> simp [reflectTile, reflect, axes]
  dsimp only [axisTiles]
  rw [hk, ha]
  exact product _ _ _ _ r s p

private theorem single_axis (v : Bool) (lo ri : Fin d → Bool) (k : Fin d → ℤ)
    (r : Fin d → Bool) (p : ℤ × ℤ) :
    (Survives (orderedSide (fun _ ↦ v) lo ri k) (fun i ↦ reflectTile (!v) (k i)) r p ↔
      Survives (side lo ri k) (reflect k) r (normal (!v) p)) ∧
    normal (!v) (axisTiles (fun _ ↦ v) r k p) = applyMirrors r (reflect k) (normal (!v) p) := by
  obtain ⟨hs, he⟩ := transport (normal (!v)) (orderedSide (fun _ ↦ v) lo ri k) (side lo ri k)
    (fun i ↦ reflectTile (!v) (k i)) (reflect k) r p (fun _ _ ↦ Iff.rfl)
    (by intro i z; cases v <;> rfl)
  exact ⟨hs.symm, he.symm⟩

/-- Join the separate lattice tests on the same original marker. In particular the
column test can be checked once at the original point, independently of the row bits. -/
theorem integer_pair (r : Fin m → Bool) (s : Fin n → Bool) (p : ℤ × ℤ) :
    let keep := orderedSide (axes m n) (Fin.append loR loC) (Fin.append riR riC) (Fin.append a b)
    let act := fun i ↦ reflectTile (!(axes m n i)) (Fin.append a b i)
    (Survives keep act (Fin.append r s) p ↔
      Survives (orderedSide (fun _ ↦ false) loR riR a) (fun i ↦ reflectTile true (a i)) r p ∧
      Survives (orderedSide (fun _ ↦ true) loC riC b) (fun i ↦ reflectTile false (b i)) s p) ∧
    axisTiles (axes m n) (Fin.append r s) (Fin.append a b) p =
      ((axisTiles (fun _ ↦ true) s b p).1, (axisTiles (fun _ ↦ false) r a p).2) := by
  obtain ⟨hr, hy⟩ := single_axis false loR riR a r p
  obtain ⟨hc, hx⟩ := single_axis true loC riC b s p
  obtain ⟨hs, he⟩ := integer loR riR loC riC a b r s p
  exact ⟨hs.trans (and_congr hr.symm hc.symm), he.trans (Prod.ext hx.symm hy.symm)⟩

variable {M B K : ℕ}

/-- The combined cut vector describes the chronological list of the two blocks. -/
theorem cuts (M : ℕ) :
    List.ofFn (latticeCuts M (axes m n) (Fin.append loR loC) (Fin.append riR riC)
      (Fin.append a b)) =
      List.ofFn (latticeCuts M (fun _ ↦ false) loR riR a) ++
      List.ofFn (latticeCuts M (fun _ ↦ true) loC riC b) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  cases i using Fin.addCases <;> simp [axes, latticeCuts]

/-- The torus and integer side tests agree on each individual reflection word, so
their identification can preserve the original index even at coincident centers. -/
theorem survives_lift (he : Even M) (p : ℤ × ℤ) (hp : ∀ u, |normal u p| ≤ B)
    (v lo ri : Fin d → Bool) (k : Fin d → ℤ) (hk : ∀ i, |k i| ≤ K)
    (room : B + d * (2 * K + 1) < M / 2) (r : Fin d → Bool) :
    Survives (fun i ↦ Retains (latticeCuts M v lo ri k i))
        (fun i ↦ mirrorTile (!v i) (key M (lo i) (k i))) r (Diagram.Seam.lift M p) ↔
      Survives (orderedSide v lo ri k) (fun i ↦ reflectTile (!v i) (k i)) r p := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [Nat.succ_mul] at room
    have hk' : ∀ i, |Fin.init k i| ≤ K := fun i ↦ hk i.castSucc
    rw [Survives, Survives]
    refine and_congr (ih (Fin.init v) (Fin.init lo) (Fin.init ri) (Fin.init k) hk'
      (by omega) (Fin.init r)) ?_
    let j := Fin.last d
    let q := axisTiles (Fin.init v) (Fin.init r) (Fin.init k) p
    have e := lift_axisTiles he (Fin.init v) (Fin.init r) (Fin.init lo) (Fin.init k) p
    suffices Retains (latticeCuts M v lo ri k j) (Diagram.Seam.lift M q) ↔
        orderedSide v lo ri k j q by
      unfold q at this
      rw [e] at this
      exact this
    have : NeZero M := ⟨by omega⟩
    have hu : normal (!v j) (Diagram.Seam.lift M q) = ((normal (!v j) q : ℤ) : ZMod M) := by
      cases v j <;> rfl
    have hq := abs_le.mp (normal_axisTiles_le (!v j) (Fin.init v) (Fin.init r)
      (Fin.init k) p (hp _) hk')
    have hj := abs_le.mp (hk j)
    have hh := half_iff (c := k j) he (lo j) hu (by unfold q; omega) (by unfold q; omega)
    simp only [Retains, latticeCuts, orderedSide, hh]
    cases lo j <;> cases ri j <;> simp

/-- The shared original index followed by the surviving row and column words.
Both separate tests use the original point. -/
abbrev Pairs {ι : Type} (x : ι → ℤ × ℤ) :=
  {z : ι × (Fin m → Bool) × (Fin n → Bool) //
    Survives (orderedSide (fun _ ↦ false) loR riR a) (fun i ↦ reflectTile true (a i))
      z.2.1 (x z.1) ∧
    Survives (orderedSide (fun _ ↦ true) loC riC b) (fun i ↦ reflectTile false (b i))
      z.2.2 (x z.1)}

private theorem copies_ofFn (p : BoxFrame M) (ds : List (BoxFrame.Seam M × Bool))
    (cs : Fin d → BoxFrame.Seam M × Bool) (h : ds = List.ofFn cs) :
    let act := fun i ↦ mirrorTile (cs i).1.1 (cs i).1.2
    ∃ e : History p.boxes.center (fun i ↦ Retains (cs i)) act ≃ p.Copies ds, ∀ z,
      (e z).val.1 = z.val.1 ∧ List.ofFn (e z).val.2 = List.ofFn z.val.2 ∧
      destination (e z) = applyMirrors z.val.2 act (p.boxes.center z.val.1) := by
  have hd : d = ds.length := by simp [h]
  subst d
  have hcs : cs = ds.get := List.ofFn_injective (h.symm.trans (List.ofFn_get ds).symm)
  subst cs
  exact ⟨Equiv.refl _, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- On a sufficiently large even torus, row and column pairs enumerate all the
surviving boxes, preserving the original marker, chronological bits and exact destination.
The path can in particular be the menu path followed by its terminal cuts. -/
theorem copies (p : BoxFrame M) (he : Even M) (x : p.ι → ℤ × ℤ)
    (hx : ∀ i, p.boxes.center i = Diagram.Seam.lift M (x i))
    (hp : ∀ i u, |normal u (x i)| ≤ B) (ha : ∀ i, |a i| ≤ K) (hb : ∀ i, |b i| ≤ K)
    (room : B + (m + n) * (2 * K + 1) < M / 2) (ds : List (BoxFrame.Seam M × Bool))
    (path : ds = List.ofFn (latticeCuts M (axes m n) (Fin.append loR loC) (Fin.append riR riC)
      (Fin.append a b))) :
    ∃ e : Pairs loR riR loC riC a b x ≃ p.Copies ds, ∀ z,
      (e z).val.1 = z.val.1 ∧
      List.ofFn (e z).val.2 = List.ofFn z.val.2.1 ++ List.ofFn z.val.2.2 ∧
      destination (e z) = Diagram.Seam.lift M
        ((axisTiles (fun _ ↦ true) z.val.2.2 b (x z.val.1)).1,
         (axisTiles (fun _ ↦ false) z.val.2.1 a (x z.val.1)).2) := by
  let cs := latticeCuts M (axes m n) (Fin.append loR loC) (Fin.append riR riC) (Fin.append a b)
  let act := fun i ↦ mirrorTile (cs i).1.1 (cs i).1.2
  have hk (i) : |Fin.append a b i| ≤ K := by
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact ha j
    | right j => rw [Fin.append_right]; exact hb j
  let e : Pairs loR riR loC riC a b x ≃ History p.boxes.center (fun i ↦ Retains (cs i)) act :=
    ((Equiv.refl p.ι).prodCongr (Fin.appendEquiv m n)).subtypeEquiv (by
      rintro ⟨i, r, s⟩
      change _ ↔ Survives (fun j ↦ Retains (cs j)) act (Fin.append r s) (p.boxes.center i)
      rw [hx i]
      exact (integer_pair loR riR loC riC a b r s (x i)).1.symm.trans
        (survives_lift he (x i) (hp i) _ _ _ _ hk room _).symm)
  obtain ⟨f, hf⟩ := copies_ofFn p ds cs path
  refine ⟨e.trans f, fun z ↦ ⟨(hf (e z)).1, (hf (e z)).2.1.trans
    (List.ofFn_fin_append z.val.2.1 z.val.2.2), (hf (e z)).2.2.trans ?_⟩⟩
  change applyMirrors (Fin.append z.val.2.1 z.val.2.2) act (p.boxes.center z.val.1) = _
  rw [hx]
  exact (lift_axisTiles he (axes m n) _ (Fin.append loR loC) (Fin.append a b) _).symm.trans
    (congrArg (Diagram.Seam.lift M) (integer_pair loR riR loC riC a b _ _ _).2)

end StatMech.Tiles.SplitHistories
