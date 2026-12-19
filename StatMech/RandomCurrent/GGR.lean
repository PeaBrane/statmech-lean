module

public import StatMech.RandomCurrent.ExplorationBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The fixed-environment two-arm identity from §3 of the Ising one-arm paper.
The boundary is an arbitrary finite set. The law outside the active bonds can be
any product law, including deterministic open and closed bonds. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent.GGR

variable {V E : Type*} (G : Network V E) (I : Finset E) (D : Finset V) (A : Finset E)

/-- Clusters reaching the designated boundary, counted only once each. -/
def clusters : Finset (G.Cluster A) := D.image (G.block A)

/-- Active bonds touching a cluster, including closed bonds across its boundary. -/
def incident (c : G.Cluster A) : Finset E :=
  I.filter fun e ↦ G.block A (G.src e) = c ∨ G.block A (G.dst e) = c

/-- At least one endpoint can reach the boundary. -/
def Attached (e : E) : Prop :=
  G.block A (G.src e) ∈ clusters G D A ∨ G.block A (G.dst e) ∈ clusters G D A

/-- Edges whose endpoints lie in two distinct boundary clusters. -/
def twoArm : Finset E :=
  I.filter fun e ↦ G.block A (G.src e) ∈ clusters G D A ∧
    G.block A (G.dst e) ∈ clusters G D A ∧ ¬G.Linked A (G.src e) (G.dst e)

theorem mem_twoArm {e : E} :
    e ∈ twoArm G I D A ↔ e ∈ I ∧ e ∉ A ∧ (∃ x ∈ D, G.Linked A x (G.src e)) ∧
      (∃ y ∈ D, G.Linked A y (G.dst e)) ∧ ¬G.Linked A (G.src e) (G.dst e) := by
  simp only [twoArm, mem_filter, clusters, mem_image, Network.Linked]
  refine ⟨fun ⟨hi, hx, hy, hn⟩ ↦ ⟨hi, fun he ↦ hn (G.edge_linked A he), hx, hy, hn⟩, ?_⟩
  exact fun ⟨hi, _, h⟩ ↦ ⟨hi, h⟩

private theorem sum_hits {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) (w : ℝ) :
    (∑ c ∈ S, if x = c ∨ y = c then w else 0) =
      (if x ∈ S ∨ y ∈ S then w else 0) + (if x ∈ S ∧ y ∈ S ∧ x ≠ y then w else 0) := by
  by_cases h : x = y
  · subst y
    simp
  have heq : ∀ c, (if x = c ∨ y = c then w else 0) =
      (if x = c then w else 0) + (if y = c then w else 0) := by
    intro c
    by_cases hx : x = c
    · subst c
      simp [Ne.symm h]
    simp [hx]
  simp_rw [heq]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy, h]

theorem sum_card_incident_le :
    (∑ c ∈ clusters G D A, (incident G I A c).card) ≤ 2 * I.card := by
  suffices (∑ c ∈ clusters G D A, ((incident G I A c).card : ℝ)) ≤ 2 * I.card by
    exact_mod_cast this
  simp only [incident, natCast_card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ I, (2 : ℝ) := by
      apply sum_le_sum
      intro e _
      rw [sum_hits]
      split_ifs <;> norm_num
    _ = _ := by simp [mul_comm]

/-- Changing an edge cannot affect whether at least one of its endpoints
reaches the boundary. Color each vertex by membership in the union of the
two endpoint clusters after the change. -/
theorem attached_of_agree {A B : Finset E} (e : E)
    (h : ∀ f, f ≠ e → f ∈ A → f ∈ B) (ha : Attached G D A e) : Attached G D B e := by
  let σ (x : V) : Prop := G.Linked B (G.src e) x ∨ G.Linked B (G.dst e) x
  have hσ : G.Compatible A σ := by
    intro f hf
    by_cases hfe : f = e
    · subst f
      simp [σ, Network.Linked]
    have hlink : G.block B (G.src f) = G.block B (G.dst f) :=
      G.edge_linked B (h f hfe hf)
    simp only [σ, Network.Linked, hlink]
  have hv : ∃ x ∈ D, σ x := by
    rcases ha with hs | ht
    · obtain ⟨x, hx, hxs⟩ := mem_image.mp hs
      refine ⟨x, hx, ?_⟩
      rw [G.eq_of_compatible A hσ hxs]
      exact Or.inl rfl
    · obtain ⟨x, hx, hxt⟩ := mem_image.mp ht
      refine ⟨x, hx, ?_⟩
      rw [G.eq_of_compatible A hσ hxt]
      exact Or.inr rfl
  obtain ⟨x, hx, hs | ht⟩ := hv
  · exact Or.inl (mem_image.mpr ⟨x, hx, hs.symm⟩)
  · exact Or.inr (mem_image.mpr ⟨x, hx, ht.symm⟩)

variable [Fintype E]

def totalDelta (p : ℝ) (b : E → Bool) : ℝ :=
  ∑ c ∈ clusters G D (bonds univ b), delta p (incident G I (bonds univ b) c) b

/-- The active bonds revealed in exploring the cluster of a vertex. -/
def query (x : V) (b : E → Bool) : Finset E :=
  incident G I (bonds univ b) (G.block (bonds univ b) x)

theorem query_subset (x : V) (b : E → Bool) : query G I x b ⊆ I := filter_subset _ _

/-- The final cluster is determined by frozen bonds and the queried active bonds. -/
theorem incident_stable (x : V) (b b' : E → Bool)
    (h : ∀ e, e ∉ I ∨ e ∈ query G I x b → b' e = b e) :
    query G I x b' = query G I x b := by
  let A := bonds univ b
  let B := bonds univ b'
  have hmem (e : E) (he : G.Linked A (G.src e) x ∨ G.Linked A (G.dst e) x) :
      e ∈ B ↔ e ∈ A := by
    have heq : b' e = b e := h e (or_iff_not_imp_left.mpr fun hi ↦
      mem_filter.mpr ⟨not_not.mp hi, he⟩)
    simp [A, B, bonds, heq]
  have hab : G.Compatible B (fun v ↦ G.Linked A v x) := by
    intro e he
    by_cases hv : G.Linked A (G.src e) x ∨ G.Linked A (G.dst e) x
    · have hed : G.block A (G.src e) = G.block A (G.dst e) :=
        G.edge_linked A ((hmem e hv).mp he)
      simp only [Network.Linked, hed]
    exact propext ⟨fun h₁ ↦ (hv (.inl h₁)).elim, fun h₂ ↦ (hv (.inr h₂)).elim⟩
  have hba : G.Compatible A (fun v ↦ G.Linked A v x ∧ G.Linked B v x) := by
    intro e he
    have hed : G.block A (G.src e) = G.block A (G.dst e) := G.edge_linked A he
    by_cases hv : G.Linked A (G.dst e) x
    · have hed' : G.block B (G.src e) = G.block B (G.dst e) :=
        G.edge_linked B ((hmem e (.inr hv)).mpr he)
      simp only [Network.Linked, hed, hed']
    simp only [Network.Linked] at hv ⊢
    simp [hed, hv]
  have hiff (v : V) : G.Linked B v x ↔ G.Linked A v x := by
    constructor
    · intro hv
      exact (G.eq_of_compatible B hab hv).mpr rfl
    · intro hv
      exact ((G.eq_of_compatible A hba hv).mpr ⟨rfl, rfl⟩).2
  ext e
  simp only [query, incident, mem_filter]
  exact and_congr_right' (or_congr (hiff _) (hiff _))

omit [Fintype E] in
private theorem delta_sum (p : ℝ) (b : E → Bool) (s : Finset E) :
    delta p s b = ∑ e ∈ s, (p - if b e then 1 else 0) := by
  rw [delta, bonds, natCast_card_filter, sum_sub_distrib]
  simp [mul_comm]

/-- Pointwise decomposition into centered attached-edge scores and the contribution
of edges incident to two different boundary clusters. -/
theorem totalDelta_eq (p : ℝ) (b : E → Bool) :
    totalDelta G I D p b =
      (∑ e ∈ I, if Attached G D (bonds univ b) e then p - (if b e then 1 else 0) else 0) +
      p * (twoArm G I D (bonds univ b)).card := by
  simp only [totalDelta, incident, delta_sum, sum_filter]
  rw [sum_comm, twoArm, natCast_card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [sum_hits]
  set A : Finset E := bonds univ b
  refine congrArg₂ (· + ·) ?_ ?_
  · split <;> rename_i hh <;> simp [Attached, hh]
  by_cases hc : G.block A (G.src e) ∈ clusters G D A ∧
      G.block A (G.dst e) ∈ clusters G D A ∧ ¬G.Linked A (G.src e) (G.dst e)
  · have hb : b e ≠ true := by
      intro ho
      exact hc.2.2 (G.edge_linked A (mem_filter.mpr ⟨mem_univ _, ho⟩))
    simp only [Network.Linked, Ne] at hc ⊢
    simp [hc, hb]
  simp only [Network.Linked, Ne] at hc ⊢
  simp [hc]

variable [DecidableEq E]

theorem attached_update (e : E) (b : E → Bool) (v : Bool) :
    Attached G D (bonds univ (Function.update b e v)) e ↔ Attached G D (bonds univ b) e := by
  constructor <;> apply attached_of_agree G D e <;> intro f hf <;>
    simp [bonds, Function.update_of_ne hf]

private theorem expect_attached (p : Set.Icc (0 : ℝ) 1) (μ : E → Weight Bool) (e : E)
    (he : μ e = Weight.bernoulli p) :
    (Weight.product μ).expect (fun b ↦ if Attached G D (bonds univ b) e then
      p.val - (if b e then 1 else 0) else 0) = 0 := by
  rw [← Weight.resample μ μ e (fun _ _ ↦ rfl), he, Weight.expect_prob]
  refine sum_eq_zero fun b _ ↦ ?_
  rw [Weight.bernoulli_expect]
  simp only [attached_update, Function.update_self, Bool.false_eq_true, ite_false, ite_true]
  split <;> ring

/-- Gandolfi–Grimmett–Russo identity for active bonds at a common density.
The multiplication form also covers the two degenerate Bernoulli laws. -/
theorem expect_totalDelta (p : Set.Icc (0 : ℝ) 1) (μ : E → Weight Bool)
    (hμ : ∀ e ∈ I, μ e = Weight.bernoulli p) :
    (Weight.product μ).expect (totalDelta G I D p.val) =
      p.val * (Weight.product μ).expect (fun b ↦ ((twoArm G I D (bonds univ b)).card : ℝ)) := by
  rw [Weight.expect_prob, Weight.expect_prob]
  simp only [totalDelta_eq, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm]
  have hzero := fun e he ↦ expect_attached G D p μ e (hμ e he)
  simp only [Weight.expect_prob] at hzero
  rw [sum_eq_zero hzero, zero_add]
  exact sum_congr rfl fun b _ ↦ mul_left_comm _ _ _

end StatMech.RandomCurrent.GGR
