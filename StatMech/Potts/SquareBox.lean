module

public import StatMech.Potts.VolumeLimit

/-!
# Free square boxes for the three-state Potts model

The radius counts lattice spacings. A bond is stored once, oriented east or north.
At mesh `1 / (k + 1)` every fixed mark eventually lies in the box as the radius grows.
The site map outside the box is a totalization and has no effect on these eventual values.
The resulting infinite-volume moments at each fixed mesh are translation invariant and
strictly positive exactly for neutral words. No continuum limit is assumed.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology
namespace StatMech.ThreeState.SquareBox
open SpinExhaustion

def box (r : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r

abbrev Vertex (r : ℕ) := ↥(box r)

def Forward (x y : ℤ × ℤ) : Prop :=
  (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1)

abbrev Edge (r : ℕ) := {p : Vertex r × Vertex r // Forward p.1.val p.2.val}

def net (r : ℕ) : Network (Vertex r) (Edge r) where
  src e := e.val.1
  dst e := e.val.2

variable {r : ℕ}

def Joins (e : Edge r) (x y : Vertex r) : Prop :=
  ((net r).src e = x ∧ (net r).dst e = y) ∨ ((net r).src e = y ∧ (net r).dst e = x)

private theorem forward_asymm {x y : ℤ × ℤ} (h : Forward x y) : ¬Forward y x := by
  unfold Forward at *
  omega

private theorem joins_unique {x y : Vertex r} (h : Forward x.val y.val) :
    ∃! e, Joins e x y := by
  refine ⟨⟨(x, y), h⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨⟨u, v⟩, huv⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact (forward_asymm h huv).elim

/-- Every nearest-neighbour pair in the box has exactly one bond. There are no others. -/
theorem edge_iff (x y : Vertex r) :
    (∃! e, Joins e x y) ↔ |x.val.1 - y.val.1| + |x.val.2 - y.val.2| = 1 := by
  have h : Forward x.val y.val ∨ Forward y.val x.val ↔
      |x.val.1 - y.val.1| + |x.val.2 - y.val.2| = 1 := by
    simp only [Forward, abs_eq_max_neg]
    omega
  rw [← h]
  constructor
  · rintro ⟨e, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact Or.inl e.property
    · exact Or.inr e.property
  rintro (hxy | hyx)
  · exact joins_unique hxy
  simpa only [Joins, or_comm] using joins_unique hyx

private def corner (r : ℕ) : Vertex r :=
  ⟨(-(r : ℤ), -(r : ℤ)), by simp only [box, Finset.mem_product, Finset.mem_Icc]; omega⟩

private def depth (x : Vertex r) : ℕ := (x.val.1 + r).toNat + (x.val.2 + r).toNat

private theorem predecessor (x : Vertex r) (hx : x ≠ corner r) :
    ∃ y : Vertex r, Forward y.val x.val ∧ depth y < depth x := by
  have hb := x.property
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hb
  by_cases h : x.val.1 = -(r : ℤ)
  · have hn : x.val.2 ≠ -(r : ℤ) := fun h' ↦ hx (Subtype.ext (Prod.ext h h'))
    refine ⟨⟨(x.val.1, x.val.2 - 1), ?_⟩, ?_⟩
    · simp only [box, Finset.mem_product, Finset.mem_Icc]
      omega
    simp [Forward, depth]
    omega
  refine ⟨⟨(x.val.1 - 1, x.val.2), ?_⟩, ?_⟩
  · simp only [box, Finset.mem_product, Finset.mem_Icc]
    omega
  simp [Forward, depth]
  omega

private theorem linked_corner (x : Vertex r) :
    (net r).Linked Finset.univ x (corner r) := by
  induction x using (measure (@depth r)).wf.induction with
  | h x ih =>
    by_cases h : x = corner r
    · subst x
      rfl
    obtain ⟨y, hy, hlt⟩ := predecessor x h
    let e : Edge r := ⟨(y, x), hy⟩
    exact Eq.trans (Eq.symm ((net r).edge_linked _ (Finset.mem_univ e))) (ih y hlt)

/-- The all-open bond configuration has just one component, including at radius zero. -/
theorem connected (x y : Vertex r) : (net r).Linked Finset.univ x y :=
  Eq.trans (linked_corner x) (Eq.symm (linked_corner y))

theorem box_mono : Monotone box := by
  intro m n h p hp
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  omega

def vert (r : ℕ) : Vertex r ↪ Vertex (r + 1) :=
  (Function.Embedding.refl _).subtypeMap (box_mono (Nat.le_succ r))

def edge (r : ℕ) : Edge r ↪ Edge (r + 1) :=
  ((vert r).prodMap (vert r)).subtypeMap (fun _ h ↦ h)

/-- Lattice coordinates of the lower left corner. -/
def cell (k : ℕ) (z : ℂ) : ℤ × ℤ :=
  (⌊(k + 1 : ℝ) * z.re⌋, ⌊(k + 1 : ℝ) * z.im⌋)

theorem cell_point (k : ℕ) (p : ℤ × ℤ) : cell k (squarePoint k p) = p := by
  have h : (k + 1 : ℝ) ≠ 0 := by positivity
  simp only [cell, squarePoint, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add,
    mul_div_cancel₀ _ h, Int.floor_intCast, Prod.mk.eta]

theorem cell_snap (k : ℕ) (z : ℂ) : cell k (squareSnap k z) = cell k z :=
  cell_point k (cell k z)

def mark (r : ℕ) (p : ℤ × ℤ) : Vertex r :=
  if h : p ∈ box r then ⟨p, h⟩ else ⟨(0, 0), by simp [box]⟩

def site (k r : ℕ) (z : ℂ) : Vertex r := mark r (cell k z)

theorem site_val {k : ℕ} {z : ℂ} (h : cell k z ∈ box r) :
    (site k r z).val = cell k z := by
  simp [site, mark, h]

theorem site_snap (k r : ℕ) (z : ℂ) : site k r (squareSnap k z) = site k r z :=
  congrArg (mark r) (cell_snap k z)

theorem eventually_mem (p : ℤ × ℤ) : ∀ᶠ r in atTop, p ∈ box r := by
  filter_upwards [eventually_ge_atTop (p.1.natAbs + p.2.natAbs)] with r hr
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  omega

/-- At fixed mesh the marked vertex is preserved by all sufficiently large inclusions. -/
theorem stable (k : ℕ) (z : ℂ) :
    ∀ᶠ r in atTop, vert r (site k r z) = site k (r + 1) z := by
  filter_upwards [eventually_mem (cell k z)] with r hr
  exact Subtype.ext ((site_val hr).trans (site_val (box_mono (Nat.le_succ r) hr)).symm)

variable (a : ℕ → ℝ) (ha : ∀ k, 0 < a k)

/-- Free boundaries, self-dual activity and a positive field factor per insertion. -/
def mesh (k r : ℕ) : SpinMesh where
  V := Vertex r
  E := Edge r
  net := net r
  v _ := Real.sqrt 3
  nonneg _ := Real.sqrt_nonneg _
  site := site k r
  scale := a k
  pos := ha k

def exhaustion : SpinExhaustion (mesh a ha) :=
  SpinExhaustion.square fun k ↦ Eventually.of_forall fun r z _ ↦ site_snap k r z

private theorem event_pos (M : SpinMesh) (hv : ∀ e, 0 < M.v e) (n : ℕ)
    (P : Finset M.E → Prop) (h : P Finset.univ) : 0 < M.event n P := by
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  refine mul_pos (pow_pos M.pos _) ?_
  unfold Weight.expect
  simp only [smul_eq_mul]
  refine mul_pos (inv_pos.mpr μ.total_pos) (Finset.sum_pos' ?_ ?_)
  · exact fun A _ ↦ mul_nonneg (μ.nonneg A) (by split <;> simp)
  refine ⟨Finset.univ, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left h, mul_one]
  exact mul_pos (Finset.prod_pos fun e _ ↦ hv e) (pow_pos (by norm_num) _)

/-- The selection rule is sharp in every box. Even marks sharing a site are allowed. -/
theorem moment_pos_iff (k r : ℕ) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    0 < ((mesh a ha k r).moment n s x).re ↔ ∑ i, clock (s i) = 0 := by
  constructor
  · intro hp
    by_contra h
    simp [(mesh a ha k r).selection s x h] at hp
  intro h
  rw [SpinMesh.moment_eq, Complex.ofReal_re]
  apply event_pos _ (fun _ ↦ Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  intro b
  refine Quotient.inductionOn b (fun y ↦ ?_)
  have hb (i : Fin n) :
      (net r).block Finset.univ (site k r (x i)) = (net r).block Finset.univ y :=
    connected _ _
  change (∑ i with (net r).block Finset.univ (site k r (x i)) =
    (net r).block Finset.univ y, clock (s i)) = 0
  simpa only [hb, Finset.filter_true] using h

def nested (k : ℕ) : NestedSpinMeshes (mesh a ha k) where
  step r := ⟨vert r, edge r, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, rfl⟩
  stable := stable k

/-- Strict positivity persists at fixed mesh because the marked moments eventually increase. -/
theorem volume_pos_iff (k : ℕ) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) :
    0 < (volumeLimit (mesh a ha k) n s x).re ↔ ∑ i, clock (s i) = 0 := by
  have ht := (Complex.continuous_re.tendsto _).comp ((nested a ha k).tendsto s x)
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (ht.eventually (lt_mem_nhds hp)).exists
    exact (moment_pos_iff a ha k r s x).mp hr
  intro h
  let f (r : ℕ) := ((mesh a ha k r).moment n s x).re
  have hs : ∀ᶠ r in atTop, f r ≤ f (r + 1) := by
    filter_upwards [eventually_all.mpr (fun i ↦ stable k (x i))] with r hr
    exact ((nested a ha k).step r).moment_mono s x x hr
  obtain ⟨r, hr⟩ := eventually_atTop.mp hs
  refine lt_of_lt_of_le ((moment_pos_iff a ha k r s x).mpr h) (ge_of_tendsto ht ?_)
  filter_upwards [eventually_ge_atTop r] with t ht
  exact monotoneOn_nat_Ici_of_le_succ hr (Nat.le_refl r) ht ht

theorem cell_translate (k : ℕ) (z : ℂ) (p : ℤ × ℤ) :
    cell k (z + squarePoint k p) = cell k z + p := by
  have h : (k + 1 : ℝ) ≠ 0 := by positivity
  simp only [cell, squarePoint, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add,
    mul_add, mul_div_cancel₀ _ h, Int.floor_add_intCast]
  rfl

variable {t : ℕ}

private def shiftVert (p : ℤ × ℤ) (h : ∀ x : Vertex r, x.val + p ∈ box t) :
    Vertex r ↪ Vertex t :=
  (⟨(· + p), fun _ _ he ↦ add_right_cancel he⟩ : (ℤ × ℤ) ↪ (ℤ × ℤ)).subtypeMap
    (fun x hx ↦ h ⟨x, hx⟩)

private def shiftEdge (p : ℤ × ℤ) (h : ∀ x : Vertex r, x.val + p ∈ box t) :
    Edge r ↪ Edge t :=
  ((shiftVert p h).prodMap (shiftVert p h)).subtypeMap (by
    intro e he
    change Forward (e.1.val + p) (e.2.val + p)
    simp only [Forward, Prod.fst_add, Prod.snd_add] at he ⊢
    omega)

private theorem cofinal (k : ℕ) {n : ℕ} (x y : Fin n → ℂ) (p : ℤ × ℤ)
    (hxy : ∀ i, cell k (y i) = cell k (x i) + p) :
    ∀ᶠ r in atTop, ∀ᶠ t in atTop, ∃ j : (mesh a ha k r).Extension (mesh a ha k t),
      ∀ i, j.vert (site k r (x i)) = site k t (y i) := by
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_mem (cell k (x i)))] with r hr
  filter_upwards [eventually_all.mpr (fun v : Vertex r ↦ eventually_mem (v.val + p))] with t ht
  refine ⟨⟨shiftVert p ht, shiftEdge p ht, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, rfl⟩, ?_⟩
  intro i
  apply Subtype.ext
  change (site k r (x i)).val + p = (site k t (y i)).val
  have he := ht (site k r (x i))
  rw [site_val (hr i), ← hxy] at he ⊢
  exact (site_val he).symm

/-- Infinite-volume spin words are invariant under all translations by lattice vectors. -/
theorem volume_translate (k : ℕ) {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ) (p : ℤ × ℤ) :
    volumeLimit (mesh a ha k) n s (fun i ↦ x i + squarePoint k p) =
      volumeLimit (mesh a ha k) n s x := by
  apply (nested a ha k).volumeLimit_eq (nested a ha k)
  · apply cofinal a ha k _ _ (-p)
    intro i
    simp [cell_translate]
  exact cofinal a ha k _ _ p (fun i ↦ cell_translate k (x i) p)

/-- The physical window from the abstract exhaustion is exactly a box of lattice cells. -/
theorem mem_window (k : ℕ) (z : ℂ) :
    squareSnap k z ∈ squareWindow k ↔ cell k z ∈ box ((k + 1) ^ 2) := by
  have hw : squareWindow k = (box ((k + 1) ^ 2)).image (squarePoint k) := by
    simp [squareWindow, box]
  rw [hw, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← cell_snap k z, ← he, cell_point]
    exact hp
  exact fun hz ↦ ⟨_, hz, rfl⟩

variable {R : ℕ → ℕ}

theorem eventually_site (hR : ∀ᶠ k in atTop, (k + 1) ^ 2 ≤ R k) (z : ℂ) :
    ∀ᶠ k in atTop, squarePoint k ((mesh a ha k (R k)).site z).val = squareSnap k z := by
  filter_upwards [hR, (exhaustion a ha).covers z] with k hr hz
  exact congrArg (squarePoint k) (site_val (box_mono hr ((mem_window k z).mp hz)))

theorem site_tendsto (hR : ∀ᶠ k in atTop, (k + 1) ^ 2 ≤ R k) (z : ℂ) :
    Tendsto (fun k ↦ squarePoint k ((mesh a ha k (R k)).site z).val) atTop (𝓝 z) :=
  (squareSnap_tendsto z).congr' ((eventually_site a ha hR z).mono fun _ h ↦ h.symm)

/-- On every diagonal containing the growing windows, no two distinct marks in a fixed
finite list are ever identified once the mesh is sufficiently fine. -/
theorem site_injective (hR : ∀ᶠ k in atTop, (k + 1) ^ 2 ≤ R k)
    {n : ℕ} {x : Fin n → ℂ} (hx : Function.Injective x) :
    ∀ᶠ k in atTop, Function.Injective ((mesh a ha k (R k)).site ∘ x) := by
  filter_upwards [squareSnap_injective hx,
    eventually_all.mpr (fun i ↦ eventually_site a ha hR (x i))] with k hk hs i j hij
  apply hk
  change squareSnap k (x i) = squareSnap k (x j)
  rw [← hs i, ← hs j]
  exact congrArg (fun v : Vertex (R k) ↦ squarePoint k v.val) hij

/-- At fixed mesh a tuple whose rounded sites are distinct stays separated in large boxes. -/
theorem volume_injective (k : ℕ) {n : ℕ} {x : Fin n → ℂ}
    (hx : Function.Injective (squareSnap k ∘ x)) :
    ∀ᶠ r in atTop, Function.Injective ((mesh a ha k r).site ∘ x) := by
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_mem (cell k (x i)))] with r h i j hij
  apply hx
  apply congrArg (squarePoint k)
  change cell k (x i) = cell k (x j)
  rw [← site_val (h i), ← site_val (h j)]
  exact congrArg (fun v : Vertex r ↦ v.val) hij

end StatMech.ThreeState.SquareBox
