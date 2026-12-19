module

public import StatMech.Percolation.Boolean.Cells
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Deterministic discretization for the Poisson failure comparison, §3.
Joining cells whenever any representatives are adjacent preserves every path, including tangencies.
For a finite cloud and a closed adjacency relation, all spurious edges disappear at fine scales. -/
@[expose] public section
noncomputable section
open Filter
namespace StatMech.Boolean

variable {X Y : Type*} {R : X → X → Prop} {S T : Set X} {o : X}

theorem coarse_eq (q : X → Y) (R : X → X → Prop) (S : Set X) (o : X) (T : Set X) :
    coarse q R S o T = hits (near q R) (q '' S) (q o) (q '' T) := by
  unfold coarse site
  rw [show {v | occupied q S v = true} = q '' S by ext; simp [occupied]]

theorem coarse_of_hits (q : X → Y) (h : hits R S o T) : coarse q R S o T := by
  rw [coarse_eq]
  obtain ⟨y, hy, hp⟩ := h
  refine ⟨q y, Set.mem_image_of_mem q hy, ?_⟩
  clear hy
  induction hp with
  | refl => exact .refl
  | @tail x z _ he ih =>
    exact ih.tail ⟨Set.mem_image_of_mem q he.1, Set.mem_image_of_mem q he.2.1,
      x, z, rfl, rfl, he.2.2⟩

/-- To lift a coarse path, any occupant of each visited cell will do. -/
theorem hits_of_coarse (q : X → Y) (ho : o ∈ S)
    (hR : ∀ x ∈ S, ∀ y ∈ S, near q R (q x) (q y) → R x y)
    (hT : ∀ y ∈ S, q y ∈ q '' T → y ∈ T) (h : coarse q R S o T) : hits R S o T := by
  rw [coarse_eq] at h
  obtain ⟨j, hj, hp⟩ := h
  have lift : ∃ y ∈ S, q y = j ∧
      Relation.ReflTransGen (fun x z ↦ x ∈ S ∧ z ∈ S ∧ R x z) o y := by
    clear hj
    induction hp with
    | refl => exact ⟨o, ho, rfl, .refl⟩
    | tail _ he ih =>
      obtain ⟨x, hx, rfl, path⟩ := ih
      obtain ⟨_, ⟨y, hy, rfl⟩, edge⟩ := he
      exact ⟨y, hy, rfl, path.tail ⟨hx, hy, hR x hx y hy edge⟩⟩
  obtain ⟨y, hy, rfl, path⟩ := lift
  exact ⟨y, hT y hy hj, path⟩

variable [MetricSpace X] {V : ℕ → Type*} (q : ∀ n, X → V n)
  (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y, q n x = q n y → dist x y < ε)

include hmesh

/-- Each nonedge has an open product neighborhood of nonedges. Take a common scale over all
pairs of occupants, with no uniform separation assumption on the random cloud. -/
theorem eventually_near_imp (hR : IsClosed {p : X × X | R p.1 p.2}) (hS : S.Finite) :
    ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, near (q n) R (q n x) (q n y) → R x y := by
  refine hS.eventually_all.mpr fun x _ ↦ hS.eventually_all.mpr fun y _ ↦ ?_
  by_cases h : R x y
  · exact Eventually.of_forall fun _ _ ↦ h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hR.isOpen_compl (x, y) h
  filter_upwards [hmesh ε hε] with n hn
  rintro ⟨u, v, hu, hv, huv⟩
  have hdist : (u, v) ∈ Metric.ball (x, y) ε :=
    Metric.mem_ball.mpr (max_lt (hn u x hu) (hn v y hv))
  exact (hb hdist huv).elim

/-- Arbitrary targets may be resolved by splitting each cell along the target set. -/
theorem eventually_coarse_iff_hits (hR : IsClosed {p : X × X | R p.1 p.2})
    (hS : S.Finite) (ho : o ∈ S) (hT : ∀ n x y, q n x = q n y → (x ∈ T ↔ y ∈ T)) :
    ∀ᶠ n in atTop, coarse (q n) R S o T ↔ hits R S o T := by
  filter_upwards [eventually_near_imp q hmesh hR hS] with n hn
  refine ⟨hits_of_coarse (q n) ho hn ?_, coarse_of_hits (q n)⟩
  rintro y _ ⟨x, hx, hxy⟩
  exact (hT n x y hxy).mp hx

/-- A closed target, in particular a finite set of fixed points, needs no cell splitting. -/
theorem eventually_coarse_iff_hits_of_isClosed (hR : IsClosed {p : X × X | R p.1 p.2})
    (hS : S.Finite) (ho : o ∈ S) (hT : IsClosed T) :
    ∀ᶠ n in atTop, coarse (q n) R S o T ↔ hits R S o T := by
  have ht : ∀ᶠ n in atTop, ∀ y ∈ S, q n y ∈ q n '' T → y ∈ T := by
    refine hS.eventually_all.mpr fun y _ ↦ ?_
    by_cases h : y ∈ T
    · exact Eventually.of_forall fun _ _ ↦ h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hT.isOpen_compl y h
    filter_upwards [hmesh ε hε] with n hn
    rintro ⟨x, hx, hxy⟩
    exact (hb (Metric.mem_ball.mpr (hn x y hxy)) hx).elim
  filter_upwards [eventually_near_imp q hmesh hR hS, ht] with n hn ht'
  exact ⟨hits_of_coarse (q n) ho hn ht', coarse_of_hits (q n)⟩

end StatMech.Boolean
