module

public import StatMech.Percolation.HalfSpace.Uniqueness
import Mathlib.Data.Nat.Nth

/-!
# At most one infinite cluster when one direction of the full space is not homogeneous

The two-sided version of the uniqueness theorem in the half-space: percolation on `ℤ^k × ℤ`,
`k ≥ 1`, whose law is invariant under translations in the first `k` directions only, for example
layered media. The uniform condition is needed at heights that are unbounded above and below. The
space is cut by pairs of heights.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function
open StatMech.CMR.BK
open scoped ENNReal
namespace StatMech.HalfSpace.TwoSided

/-- The sites `(x, h)` with horizontal position `x ∈ ℤ^k` and height `h ∈ ℤ`. -/
abbrev Site (k : ℕ) := (Fin k → ℤ) × ℤ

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
  toEquiv := (Equiv.addRight v).prodCongr (Equiv.refl ℤ)
  map_rel_iff' := by intro x y; simp [lattice]

theorem steps_lattice (k : ℕ) : Steps (lattice k) fun h h' ↦ h = h' + 1 ∨ h' = h + 1 :=
  fun _ _ ↦ Iff.rfl

instance (k : ℕ) : (lattice k).LocallyFinite := fun x ↦
  ((steps_lattice k).finite_neighborSet
    (fun h ↦ (Set.finite_Icc (h - 1) (h + 1)).subset fun h' hh ↦ by
      change h - 1 ≤ h' ∧ h' ≤ h + 1
      rcases hh with hh | hh <;> omega) x).fintype

theorem preconnected_lattice (k : ℕ) : (lattice k).Preconnected := by
  refine (steps_lattice k).preconnected fun h h' ↦ ?_
  have hup (h : ℤ) (n : ℕ) :
      Relation.ReflTransGen (fun h h' : ℤ ↦ h = h' + 1 ∨ h' = h + 1) h (h + n) := by
    induction n with
    | zero => simpa using .refl
    | succ n ih => exact .tail ih (.inr (by push_cast; ring))
  have hdown (h : ℤ) (n : ℕ) :
      Relation.ReflTransGen (fun h h' : ℤ ↦ h = h' + 1 ∨ h' = h + 1) (h + n) h := by
    induction n with
    | zero => simpa using .refl
    | succ n ih => exact .head (.inl (by push_cast; ring)) ih
  rcases le_total h h' with hle | hle
  · simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using hup h (h' - h).toNat
  · simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using hdown h' (h - h').toNat

/-- Pairs of heights in a set that is unbounded above and below cut the space. -/
theorem exists_cuts (k : ℕ) {𝓗 : Set ℤ} (ha : ¬ BddAbove 𝓗) (hb : ¬ BddBelow 𝓗) :
    ∃ D C : ℕ → Finset ℤ,
      (∀ j, Cut (lattice k) (D j) (C j)) ∧ (∀ j, (C j).card ≤ 2) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ Z : Finset ℤ, ∀ᶠ j in Filter.atTop, Z ⊆ D j ∧ Disjoint Z (C j)) ∧
      ∀ j, ∀ h ∈ C j, h ∈ 𝓗 := by
  have hinf {f : ℕ → ℤ} (h : ∀ n : ℕ, ∃ m, n < m ∧ f m ∈ 𝓗) : {m | f m ∈ 𝓗}.Infinite :=
    Set.infinite_of_forall_exists_gt fun n ↦ by
      obtain ⟨m, hm, h⟩ := h n
      exact ⟨m, h, hm⟩
  -- the heights above zero and the heights below zero, in order
  have hu : {m : ℕ | (m : ℤ) + 1 ∈ 𝓗}.Infinite := hinf fun n ↦ by
    obtain ⟨h, hh, hn⟩ := not_bddAbove_iff.mp ha (n + 1)
    exact ⟨(h - 1).toNat, by omega, by
      rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel]⟩
  have hl : {m : ℕ | -(m : ℤ) - 1 ∈ 𝓗}.Infinite := hinf fun n ↦ by
    obtain ⟨h, hh, hn⟩ := not_bddBelow_iff.mp hb (-n - 1)
    exact ⟨(-h - 1).toNat, by omega, by
      rwa [Int.toNat_of_nonneg (by omega), show -(-h - 1) - 1 = h by ring]⟩
  obtain ⟨u, hu₁, hu₂⟩ : ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ j, (u j : ℤ) + 1 ∈ 𝓗 :=
    ⟨_, Nat.nth_strictMono hu, Nat.nth_mem_of_infinite hu⟩
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ j, -(l j : ℤ) - 1 ∈ 𝓗 :=
    ⟨_, Nat.nth_strictMono hl, Nat.nth_mem_of_infinite hl⟩
  refine ⟨fun j ↦ Finset.Icc (-(l j : ℤ) - 1) (u j + 1), fun j ↦ {-(l j : ℤ) - 1, (u j : ℤ) + 1},
    ?_, fun j ↦ Finset.card_le_two, fun i j h ↦ ?_, fun Z ↦ ?_, fun j h hh ↦ ?_⟩
  · intro j x y hxy hx hy
    rw [Finset.mem_Icc] at hx hy
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hxy with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  · have h₁ := hu₁.injective.ne h
    have h₂ := hl₁.injective.ne h
    refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    omega
  · filter_upwards [Filter.eventually_gt_atTop (Z.sup Int.natAbs)] with j hj
    have hlt (z) (hz : z ∈ Z) : z.natAbs < j := (Finset.le_sup (f := Int.natAbs) hz).trans_lt hj
    have h₁ : j ≤ u j := hu₁.le_apply
    have h₂ : j ≤ l j := hl₁.le_apply
    refine ⟨fun z hz ↦ Finset.mem_Icc.mpr ?_, Finset.disjoint_left.mpr fun z hz hz' ↦ ?_⟩
    · have := hlt z hz
      omega
    · have := hlt z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz'
      omega
  · rw [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact hl₂ j
    · exact hu₂ j

section Edges

variable {k : ℕ} {μ : Measure (Edge k → Bool)} [IsProbabilityMeasure μ]

/-- **Uniqueness, edge version.** A random set of edges of `ℤ^k × ℤ`, `k ≥ 1`, whose law is
invariant under horizontal translations. Every edge can be open whatever happens elsewhere, and for
the horizontal edges at heights that are unbounded above and below this holds uniformly. Then there
is almost surely at most one infinite cluster. -/
theorem ae_atMostOne_of_heights (hk : 0 < k)
    (hinv : ∀ v, MeasurePreserving (fun ω e ↦ ω ((translate v).mapEdgeSet e)) μ μ)
    (hpos : ∀ e A, MeasurableSet A → Off e A → 0 < μ A → 0 < μ (A ∩ {ω | ω e = true}))
    {𝓗 : Set ℤ} (habove : ¬ BddAbove 𝓗) (hbelow : ¬ BddBelow 𝓗)
    (hunif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ h ∈ 𝓗, ∀ e : Edge k, (∀ x ∈ (e : Sym2 (Site k)), x.2 = h) →
        ∀ A, MeasurableSet A → Off e A → ε ≤ μ A → δ ≤ μ (A ∩ {ω | ω e = true})) :
    ∀ᵐ ω ∂μ, AtMostOne (openGraph ω) := by
  obtain ⟨D, C, hcut, hcard, hdisj, hexh, hC⟩ := exists_cuts k habove hbelow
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
    (𝓗 := Set.univ) not_bddAbove_univ not_bddBelow_univ fun ε hε ↦
      ⟨δ * ε, ENNReal.mul_pos hδ.ne' hε.ne', fun _ _ e _ A hA he hμ ↦
        (mul_le_mul_right hμ δ).trans (hins e A hA he)⟩

end Edges

/-- **Independent edges.** The edge `e` is open with probability `p e > 0`, the function `p` is
invariant under horizontal translations, and `p e ≥ δ > 0` for the horizontal edges at heights that
are unbounded above and below. Nothing else is assumed about the dependence on the height. -/
theorem ae_atMostOne_independent {k : ℕ} (hk : 0 < k) (p : Edge k → unitInterval)
    (hinv : ∀ v e, p ((translate v).mapEdgeSet e) = p e) (hpos : ∀ e, 0 < p e)
    {𝓗 : Set ℤ} (habove : ¬ BddAbove 𝓗) (hbelow : ¬ BddBelow 𝓗) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ h ∈ 𝓗, ∀ e : Edge k, (∀ x ∈ (e : Sym2 (Site k)), x.2 = h) → δ ≤ p e) :
    ∀ᵐ ω ∂(Measure.infinitePi fun e ↦ bernoulliMeasure true false (p e)),
      AtMostOne (openGraph ω) := by
  refine ae_atMostOne_of_heights hk (fun v ↦ measurePreserving_relabel _
    (translate v).mapEdgeSet fun e ↦ by rw [hinv v e]) (fun e A hA he hμ ↦ ?_) habove hbelow
      fun ε hε ↦ ⟨ENNReal.ofReal δ * ε, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hε.ne',
        fun h hh e hhe A hA he hμ ↦ ?_⟩
  · rw [infinitePi_inter_true p e hA he]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hpos e)).ne' hμ.ne'
  · rw [infinitePi_inter_true p e hA he]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hp h hh e hhe)) hμ

end StatMech.HalfSpace.TwoSided
