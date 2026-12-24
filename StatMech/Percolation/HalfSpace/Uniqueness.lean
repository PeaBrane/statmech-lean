module

public import StatMech.Percolation.HalfSpace.Cuts
public import StatMech.Percolation.HalfSpace.Independent
public import StatMech.Percolation.HalfSpace.Layers
import Mathlib.Data.Nat.Nth

/-!
# At most one infinite cluster in the half-space

Percolation on `ℤ^k × ℕ`, `k ≥ 1`, whose law is invariant under horizontal translations only;
nothing is assumed about how it depends on the height. Every edge can be open whatever happens
elsewhere, uniformly for the horizontal edges at infinitely many heights. Then there is almost
surely at most one infinite cluster. The usual proof counts trifurcation points in large boxes and
uses translations in all directions. Here the pieces of clusters near the bottom are followed up to
each of many heights, where they form trifurcation sets again.

For edges the theorem can also be derived from T. Hutchcroft and M. Pan, *Percolation at the
uniqueness threshold via subgroup relativization*, arXiv:2409.12283, Theorem 3.1, with an argument
of T. S. Gunaratnam, C. Panagiotis, R. Panis and F. Severo, *The supercritical phase of the φ⁴ model
is well behaved*, arXiv:2501.05353v2, proof of Lemma 3.7, which counts branching boxes at many
heights. The proof here follows Y. R. Pei, *Uniqueness of the infinite cluster without invariance in
one direction*, <https://doi.org/10.5281/zenodo.25604335>.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function
open StatMech.CMR.BK
open scoped ENNReal
namespace StatMech.HalfSpace

/-! ## The half-space -/

/-- The sites `(x, h)` with horizontal position `x ∈ ℤ^k` and height `h ≥ 0`. -/
abbrev Site (k : ℕ) := (Fin k → ℤ) × ℕ

/-- The nearest-neighbour graph: one step in one horizontal direction, or one step up or down. -/
def lattice (k : ℕ) : SimpleGraph (Site k) where
  Adj x y := (x.2 = y.2 ∧ ∑ i, |x.1 i - y.1 i| = 1) ∨
    (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1))
  symm := ⟨by
    rintro x y (⟨h, hs⟩ | ⟨h, hs⟩)
    · exact .inl ⟨h.symm, by simpa only [abs_sub_comm] using hs⟩
    · exact .inr ⟨h.symm, hs.symm⟩⟩
  loopless := ⟨by rintro x (⟨-, h⟩ | ⟨-, h⟩) <;> simp at h⟩

/-- The edges of the lattice. -/
abbrev Edge (k : ℕ) := (lattice k).edgeSet

/-- The horizontal translation by `v`. -/
def translate {k : ℕ} (v : Fin k → ℤ) : lattice k ≃g lattice k where
  toEquiv := (Equiv.addRight v).prodCongr (Equiv.refl ℕ)
  map_rel_iff' := by intro x y; simp [lattice]

/-- The horizontal cube of side `n` at height `h`. -/
def cube (k n h : ℕ) : Finset (Site k) :=
  (Finset.Icc (0 : Fin k → ℤ) fun _ ↦ (n : ℤ) - 1) ×ˢ {h}

theorem steps_lattice (k : ℕ) : Steps (lattice k) fun h h' ↦ h = h' + 1 ∨ h' = h + 1 :=
  fun _ _ ↦ Iff.rfl

instance (k : ℕ) : (lattice k).LocallyFinite := fun x ↦
  ((steps_lattice k).finite_neighborSet
    (fun h ↦ (Set.finite_Iic (h + 1)).subset fun h' hh ↦ by
      change h' ≤ h + 1
      rcases hh with hh | hh <;> omega) x).fintype

theorem preconnected_lattice (k : ℕ) : (lattice k).Preconnected := by
  refine (steps_lattice k).preconnected ?_
  have h₀ (h : ℕ) : Relation.ReflTransGen (fun h h' ↦ h = h' + 1 ∨ h' = h + 1) h 0 := by
    induction h with
    | zero => exact .refl
    | succ h ih => exact .head (.inl rfl) ih
  have h₁ (h : ℕ) : Relation.ReflTransGen (fun h h' ↦ h = h' + 1 ∨ h' = h + 1) 0 h := by
    induction h with
    | zero => exact .refl
    | succ h ih => exact .tail ih (.inr rfl)
  exact fun h h' ↦ (h₀ h).trans (h₁ h')

theorem cube_eq_layer (k n h : ℕ) : cube k n h = layer k n h := by
  ext x
  simp only [cube, layer, Finset.mem_product, Finset.mem_Icc, Pi.le_def, mem_box, Pi.zero_apply,
    ← forall_and, Int.le_sub_one_iff]

/-- Single heights in an infinite set cut the half-space. -/
theorem exists_cuts (k : ℕ) {𝓗 : Set ℕ} (h𝓗 : 𝓗.Infinite) : ∃ D C : ℕ → Finset ℕ,
    (∀ j, Cut (lattice k) (D j) (C j)) ∧ (∀ j, (C j).card ≤ 1) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    (∀ Z : Finset ℕ, ∀ᶠ j in Filter.atTop, Z ⊆ D j ∧ Disjoint Z (C j)) ∧
    ∀ j, ∀ h ∈ C j, h ∈ 𝓗 := by
  have hmono : StrictMono (Nat.nth (· ∈ 𝓗)) := Nat.nth_strictMono h𝓗
  refine ⟨fun j ↦ Finset.Iic (Nat.nth (· ∈ 𝓗) j), fun j ↦ {Nat.nth (· ∈ 𝓗) j}, ?_, fun j ↦ by simp,
    fun i j h ↦ by simpa using hmono.injective.ne h, fun Z ↦ ?_, fun j h hh ↦ ?_⟩
  · intro j x y hxy hx hy
    rw [Finset.mem_Iic] at hx hy
    rw [Finset.mem_singleton]
    rcases hxy with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  · filter_upwards [Filter.eventually_gt_atTop (Z.sup id)] with j hj
    have hlt (z) (hz : z ∈ Z) : z < Nat.nth (· ∈ 𝓗) j :=
      ((Finset.le_sup (f := id) hz).trans_lt hj).trans_le (hmono.le_apply (x := j))
    exact ⟨fun z hz ↦ Finset.mem_Iic.mpr (hlt z hz).le,
      Finset.disjoint_singleton_right.mpr fun h ↦ (hlt _ h).ne rfl⟩
  · rw [Finset.mem_singleton.mp hh]
    exact Nat.nth_mem_of_infinite h𝓗 j

/-! ## The core -/

/-- The main step for any random subgraph `G` of the half-space that is invariant under horizontal
translations. The map `T F` opens `F`: it adds edges that touch `F`, and no others. If opening a
horizontal cube at infinitely many heights is uniformly absolutely continuous, then almost surely no
finite set is a trifurcation set. -/
theorem ae_twoEnds_of_opening {k : ℕ} (hk : 0 < k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → SimpleGraph (Site k)} (hle : ∀ ω, G ω ≤ lattice k)
    (hm : ∀ x y, MeasurableSet {ω | (G ω).Adj x y}) {τ : (Fin k → ℤ) → Ω → Ω}
    (hτ : ∀ v, MeasurePreserving (τ v) P P)
    (hG : ∀ v ω x y, (G (τ v ω)).Adj x y ↔ (G ω).Adj (translate v x) (translate v y))
    (T : Finset (Site k) → Ω → Ω) (hmono : ∀ F ω, G ω ≤ G (T F ω))
    (hext : ∀ F ω, exterior (G (T F ω)) F = exterior (G ω) F)
    (hconn : ∀ n h ω, ConnectedInside (G (T (cube k n h) ω)) (cube k n h))
    {𝓗 : Set ℕ} (h𝓗 : 𝓗.Infinite)
    (hunif : ∀ n : ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ h ∈ 𝓗, ∀ B, MeasurableSet B → P B ≤ δ → P (T (cube k n h) ⁻¹' B) ≤ ε)
    (F : Finset (Site k)) : ∀ᵐ ω ∂P, ConnectedInside (G ω) F → TwoEnds (G ω) F := by
  simp only [cube_eq_layer] at hconn hunif
  obtain ⟨D, C, hcut, hcard, hdisj, hexh, hC⟩ := exists_cuts k h𝓗
  refine ae_twoEnds_of_cuts hk (steps_lattice k).layered hle hm hτ hG T hmono hext hconn hcut hcard
    hdisj hexh (fun n ε hε ↦ ?_) F
  obtain ⟨δ, hδ, h⟩ := hunif n ε hε
  exact ⟨δ, hδ, fun j y hy ↦ h y (hC j y hy)⟩

/-! ## The theorems for edges -/

section Edges

variable {k : ℕ} {μ : Measure (Edge k → Bool)} [IsProbabilityMeasure μ]

/-- **Uniqueness, edge version.** A random set of edges of `ℤ^k × ℕ`, `k ≥ 1`, whose law is
invariant under horizontal translations. Every edge can be open whatever happens elsewhere, and for
the horizontal edges at infinitely many heights this holds uniformly. Then there is almost surely at
most one infinite cluster. -/
theorem ae_atMostOne_of_heights (hk : 0 < k)
    (hinv : ∀ v, MeasurePreserving (fun ω e ↦ ω ((translate v).mapEdgeSet e)) μ μ)
    (hpos : ∀ e A, MeasurableSet A → Off e A → 0 < μ A → 0 < μ (A ∩ {ω | ω e = true}))
    {𝓗 : Set ℕ} (h𝓗 : 𝓗.Infinite)
    (hunif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ h ∈ 𝓗, ∀ e : Edge k, (∀ x ∈ (e : Sym2 (Site k)), x.2 = h) →
        ∀ A, MeasurableSet A → Off e A → ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω e = true})) :
    ∀ᵐ ω ∂μ, AtMostOne (openGraph ω) := by
  obtain ⟨D, C, hcut, hcard, hdisj, hexh, hC⟩ := exists_cuts k h𝓗
  exact ae_atMostOne_of_cuts hk (steps_lattice k).layered (preconnected_lattice k)
    (steps_lattice k).connectedInside_layer (fun _ _ ↦ rfl) hinv hpos hcut hcard hdisj hexh hC hunif

/-- **Uniqueness, simple form.** The conditional probability that an edge is open, given all other
edges, is at least `δ > 0` for every edge. -/
theorem ae_atMostOne (hk : 0 < k)
    (hinv : ∀ v, MeasurePreserving (fun ω e ↦ ω ((translate v).mapEdgeSet e)) μ μ)
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hins : ∀ e A, MeasurableSet A → Off e A → δ * μ A ≤ μ (A ∩ {ω | ω e = true})) :
    ∀ᵐ ω ∂μ, AtMostOne (openGraph ω) :=
  ae_atMostOne_of_heights hk hinv
    (fun e A hA he hμ ↦ (ENNReal.mul_pos hδ.ne' hμ.ne').trans_le (hins e A hA he))
    Set.infinite_univ fun ε hε ↦ ⟨δ * ε, ENNReal.mul_pos hδ.ne' hε.ne', fun _ _ e _ A hA he hμ ↦
      (mul_le_mul_right hμ δ).trans (hins e A hA he)⟩

end Edges

/-- **Independent edges.** The edge `e` is open with probability `p e > 0`, the function `p` is
invariant under horizontal translations, and `p e ≥ δ > 0` for the horizontal edges at infinitely
many heights. Nothing else is assumed about the dependence on the height. -/
theorem ae_atMostOne_independent {k : ℕ} (hk : 0 < k) (p : Edge k → unitInterval)
    (hinv : ∀ v e, p ((translate v).mapEdgeSet e) = p e) (hpos : ∀ e, 0 < p e)
    {𝓗 : Set ℕ} (h𝓗 : 𝓗.Infinite) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ h ∈ 𝓗, ∀ e : Edge k, (∀ x ∈ (e : Sym2 (Site k)), x.2 = h) → δ ≤ p e) :
    ∀ᵐ ω ∂(Measure.infinitePi fun e ↦ bernoulliMeasure true false (p e)),
      AtMostOne (openGraph ω) := by
  refine ae_atMostOne_of_heights hk (fun v ↦ measurePreserving_relabel _
    (translate v).mapEdgeSet fun e ↦ by rw [hinv v e]) (fun e A hA he hμ ↦ ?_) h𝓗 fun ε hε ↦
      ⟨ENNReal.ofReal δ * ε, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hε.ne',
        fun h hh e hhe A hA he hμ ↦ ?_⟩
  · rw [infinitePi_inter_true p e hA he]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hpos e)).ne' hμ.ne'
  · rw [infinitePi_inter_true p e hA he]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hp h hh e hhe)) hμ

end StatMech.HalfSpace
