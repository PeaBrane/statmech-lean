module

public import StatMech.Percolation.HalfSpace.Colour
public import StatMech.Percolation.HalfSpace.Parity
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# At most one infinite one-colour cluster in the half-plane

A random colouring of the half-plane `ℤ × ℕ` with finitely many colours, whose law is invariant
under horizontal translations. If every site can have every colour, with conditional probability at
least `δ > 0` given all other sites, then almost surely there is at most one infinite one-colour
cluster for all colours together. Two infinite clusters of different colours would both have sites
in the bottom row, arbitrarily far to the left and to the right, and this is impossible in the
plane.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function SimpleGraph Filter
open StatMech.CMR.BK
open scoped ENNReal
namespace StatMech.HalfSpace

variable {K : Type*} {a : K}

/-- A horizontal translation of the colouring translates the infinite clusters. -/
theorem infiniteAt_translate {k : ℕ} (v : Fin k → ℤ) (c : Site k → K) (x : Site k) :
    InfiniteAt (colourGraph (lattice k) (fun y ↦ c (translate v y)) a) x ↔
      InfiniteAt (colourGraph (lattice k) c a) (translate v x) := by
  let e : colourGraph (lattice k) (fun y ↦ c (translate v y)) a ≃g colourGraph (lattice k) c a :=
    ⟨(translate v).toEquiv, and_congr (translate v).map_adj_iff Iff.rfl⟩
  exact (InvariantTail.infiniteAt_iff e x).symm

variable [MeasurableSpace K] [MeasurableSingletonClass K] {μ : Measure (Site 1 → K)}

theorem measurableSet_infiniteAt (a : K) (x : Site 1) :
    MeasurableSet {c : Site 1 → K | InfiniteAt (colourGraph (lattice 1) c a) x} := by
  refine (measurable_infiniteAt (fun x y ↦ ?_) x).setOf
  refine measurableSet_colourGraph_adj (G := fun _ ↦ lattice 1) (q := fun c ↦ c)
    (fun _ _ ↦ .const _) (fun x ↦ ?_) x y
  exact cylinderEvents_le_pi _ (measurableSet_label_eq (Set.mem_univ x) a)

/-- If a site is in an infinite cluster, then so are infinitely many of its translates by the
positive multiples of `v`. -/
theorem ae_frequently_infiniteAt [IsFiniteMeasure μ]
    (hinv : ∀ v, MeasurePreserving (fun c x ↦ c (translate v x)) μ μ) (a : K) (x : Site 1)
    (v : Fin 1 → ℤ) : ∀ᵐ c ∂μ, InfiniteAt (colourGraph (lattice 1) c a) x →
      ∃ᶠ n : ℕ in atTop, InfiniteAt (colourGraph (lattice 1) c a) (x.1 + (n : ℤ) • v, x.2) := by
  have h := (hinv v).conservative.ae_mem_imp_frequently_image_mem
    (measurableSet_infiniteAt a x).nullMeasurableSet
  have hiter (n : ℕ) : ∀ (c : Site 1 → K) (y : Site 1),
      InfiniteAt (colourGraph (lattice 1) ((fun c x ↦ c (translate v x))^[n] c) a) y ↔
        InfiniteAt (colourGraph (lattice 1) c a) (y.1 + (n : ℤ) • v, y.2) := by
    induction n with
    | zero => intro c y; simp
    | succ n ih =>
      intro c y
      rw [iterate_succ_apply, ih, infiniteAt_translate]
      have he : translate v (y.1 + (n : ℤ) • v, y.2) = (y.1 + ((n + 1 : ℕ) : ℤ) • v, y.2) := by
        refine Prod.ext ?_ rfl
        change y.1 + (n : ℤ) • v + v = _
        rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
      rw [he]
  filter_upwards [h] with c hc hx
  exact (hc hx).mono fun n hn ↦ (hiter n c x).mp hn

/-- An infinite cluster of the colour `a` implies that there is one with a site in the bottom
row. -/
theorem ae_exists_bottom [IsFiniteMeasure μ]
    (hinv : ∀ v, MeasurePreserving (fun c x ↦ c (translate v x)) μ μ)
    (hpos : ∀ x A, MeasurableSet A → Off x A → 0 < μ A → 0 < μ (A ∩ {c | c x = a})) :
    ∀ᵐ c ∂μ, ∀ x, InfiniteAt (colourGraph (lattice 1) c a) x →
      ∃ y : Site 1, y.2 = 0 ∧ InfiniteAt (colourGraph (lattice 1) c a) y := by
  classical
  refine ae_all_iff.mpr fun x ↦ ?_
  -- the event that no infinite cluster of the colour `a` meets the bottom row
  let A : Set (Site 1 → K) :=
    {c | ∀ y : Site 1, y.2 = 0 → ¬ InfiniteAt (colourGraph (lattice 1) c a) y}
  have hA : MeasurableSet A := by
    refine Measurable.setOf (Measurable.forall fun y ↦ measurable_const.imp ?_)
    exact (measurableSet_setOfPred.mp (measurableSet_infiniteAt a y)).not
  have hAσ (v : Fin 1 → ℤ) (c : Site 1 → K) : (fun x ↦ c (slide v x)) ∈ A ↔ c ∈ A := by
    constructor
    · intro h y hy hi
      refine h ((slide v).symm y) (by simpa using hy) ((infiniteAt_translate v c _).mpr ?_)
      rwa [show translate v ((slide v).symm y) = y from (slide v).apply_symm_apply y]
    · exact fun h y hy hi ↦ h (translate v y) hy ((infiniteAt_translate v c y).mp hi)
  -- join `x` to the bottom row in a finite connected set
  obtain ⟨B, hB, hxB, h₀⟩ := exists_connected_pair (preconnected_lattice 1 x (0, 0))
  filter_upwards [ae_setOn_mem (σ := slide) hinv hpos B
    (fun C ↦ exists_slide_notMem one_pos C B) hA hAσ] with c hc hx
  by_contra! hno
  have hle : colourGraph (lattice 1) c a ≤ colourGraph (lattice 1) (setOn a B c) a := by
    refine fun u w h ↦ ⟨h.1, ?_, ?_⟩
    · by_cases hu : u ∈ B
      · exact setOn_of_mem hu c
      · rw [setOn_of_notMem hu, h.2.1]
    · by_cases hw : w ∈ B
      · exact setOn_of_mem hw c
      · rw [setOn_of_notMem hw, h.2.2]
  have hcon : ConnectedInside (colourGraph (lattice 1) (setOn a B c) a) B :=
    connectedInside_of_inner hB fun u hu w hw h ↦ ⟨h, setOn_of_mem hu c, setOn_of_mem hw c⟩
  have hinf : InfiniteAt (colourGraph (lattice 1) (setOn a B c) a) x :=
    Set.Infinite.mono (fun _ h ↦ Reachable.mono hle h) hx
  exact hc hno (0, 0) rfl (hinf.of_reachable
    ((hcon x hxB (0, 0) h₀ ∅ (Finset.disjoint_empty_right _)).mono (exterior_le _ _)))

/-- **All colours together in the half-plane.** A random colouring of `ℤ × ℕ` with finitely many
colours. The conditional probability that a site has the colour `a`, given all other sites, is at
least `δ > 0` for every colour `a`. Then there is almost surely at most one infinite one-colour
cluster in all. -/
theorem ae_atMostOne_all_colours {K : Type*} [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {μ : Measure (Site 1 → K)} [IsProbabilityMeasure μ]
    (hinv : ∀ v, MeasurePreserving (fun c x ↦ c (translate v x)) μ μ)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hins : ∀ a x A, MeasurableSet A → (∀ c b, update c x b ∈ A ↔ c ∈ A) →
      δ * μ A ≤ μ (A ∩ {c | c x = a})) :
    ∀ᵐ c ∂μ, AtMostOne (SimpleGraph.fromRel fun x y ↦ (lattice 1).Adj x y ∧ c x = c y) := by
  have hone := ae_all_iff.mpr fun a ↦ ae_atMostOne_colour one_pos hinv a hδ (hins a)
  have hbottom := ae_all_iff.mpr fun a ↦ ae_exists_bottom (a := a) hinv fun x A hA hx hμ ↦
    (ENNReal.mul_pos hδ.ne' hμ.ne').trans_le (hins a x A hA hx)
  have hright := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun x ↦
    ae_frequently_infiniteAt hinv a x fun _ ↦ 1
  have hleft := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun x ↦
    ae_frequently_infiniteAt hinv a x fun _ ↦ -1
  filter_upwards [hone, hbottom, hright, hleft] with c hone hbottom hright hleft
  have hc : Compatible (SimpleGraph.fromRel fun x y ↦ (lattice 1).Adj x y ∧ c x = c y) c :=
    fun x y h ↦ by
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
      · exact h.2
      · exact h.2.symm
  have hle (a : K) : colourGraph (lattice 1) c a ≤
      SimpleGraph.fromRel fun x y ↦ (lattice 1).Adj x y ∧ c x = c y := fun x y h ↦
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h.1.ne, .inl ⟨h.1, h.2.1.trans h.2.2.symm⟩⟩
  have hinf {x : Site 1}
      (h : InfiniteAt (SimpleGraph.fromRel fun x y ↦ (lattice 1).Adj x y ∧ c x = c y) x) :
      InfiniteAt (colourGraph (lattice 1) c (c x)) x := by
    have hsub : colourGraph (SimpleGraph.fromRel fun x y ↦ (lattice 1).Adj x y ∧ c x = c y) c
        (c x) ≤ colourGraph (lattice 1) c (c x) := fun u v huv ↦ by
      refine ⟨?_, huv.2⟩
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp huv.1).2 with h | h
      · exact h.1
      · exact h.1.symm
    exact Set.Infinite.mono (fun y hy ↦ Reachable.mono hsub (hc.reachable hy rfl).2) h
  intro x y hx hy
  by_cases hxy : c x = c y
  · exact (hone (c y) x y (hxy ▸ hinf hx) (hinf hy)).mono (hle _)
  -- two infinite clusters of different colours
  exfalso
  obtain ⟨v, hv₀, hv⟩ := hbottom _ y (hinf hy)
  obtain ⟨u, hu₀, hu⟩ := hbottom _ x (hinf hx)
  obtain ⟨n, hn, hs⟩ := frequently_atTop.mp (hleft _ u hu) (u.1 0 - v.1 0).toNat
  obtain ⟨m, hm, ht⟩ := frequently_atTop.mp (hright _ u hu) (v.1 0 - u.1 0 + 1).toNat
  refine not_infiniteAt_between hxy (v := v) (s := (u.1 + (n : ℤ) • fun _ ↦ -1, u.2))
    (t := (u.1 + (m : ℤ) • fun _ ↦ 1, u.2)) hu₀ hu₀ hv₀ ?_ ?_ (hone _ _ _ hs ht) hv
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega

end StatMech.HalfSpace
