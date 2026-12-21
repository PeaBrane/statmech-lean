module

public import StatMech.Potts.WiredAnnuli

/-!
# Adaptive dual exploration

The lower answers determine which faces have been reached through closed bonds.
Query a fresh edge across that frontier, stopping immediately upon hitting the
protected region. A successful history determines the entire reached set and
leaves every bond internal to its complement unobserved.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.DualFlood
open Reveal

variable {F E : Type*} (D : Network F E) (S P : Set F)

/-- Faces accessible from the seeds using edges in the closed set `L`. -/
def reach (L : Finset E) : Set F := {y | ∃ x ∈ S, D.Linked L x y}

theorem reach_mono : Monotone (reach D S) := by
  rintro L M h y ⟨x, hx, hxy⟩
  exact ⟨x, hx, D.linked_mono L h hxy⟩

/-- Edges crossing between the two classes, irrespective of orientation. -/
def Across (R : Set F) (e : E) : Prop := ¬(D.src e ∈ R ↔ D.dst e ∈ R)

theorem Across.not_closed {L : Finset E} {e : E} (h : Across D (reach D S L) e) : e ∉ L := by
  intro he
  apply h
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, Eq.trans hxy (D.edge_linked L he)⟩
  rintro ⟨x, hx, hxy⟩
  exact ⟨x, hx, Eq.trans hxy (Eq.symm (D.edge_linked L he))⟩

/-- The unseen set is `N`. On its complement, exactly the edges in `L` are closed. -/
def Answers (N L A : Finset E) : Prop := ∀ e ∉ N, e ∉ A ↔ e ∈ L

private theorem answers_erase {N L M A : Finset E} {e : E} (he : e ∈ N)
    (h : ∀ f, f ≠ e → (f ∈ M ↔ f ∈ L)) :
    Answers (N.erase e) M A ↔ Answers N L A ∧ (e ∉ A ↔ e ∈ M) := by
  constructor
  · intro ha
    refine ⟨fun f hf ↦ ?_, ha e (notMem_erase _ _)⟩
    exact (ha f (fun h' ↦ hf (mem_of_mem_erase h'))).trans (h f (by rintro rfl; contradiction))
  rintro ⟨ha, ha'⟩ f hf
  by_cases hfe : f = e
  · exact hfe.symm ▸ ha'
  exact (ha f (fun h' ↦ hf (mem_erase.mpr ⟨hfe, h'⟩))).trans (h f hfe).symm

private theorem answers_open {N L : Finset E} {e : E} (he : e ∈ N) (hl : e ∉ L) :
    Answers (N.erase e) L = fun A ↦ Answers N L A ∧ e ∈ A := by
  funext A
  apply propext
  rw [answers_erase (L := L) he (fun _ _ ↦ Iff.rfl)]
  simp [hl]

private theorem answers_closed {N : Finset E} {e : E} (he : e ∈ N) (L : Finset E) :
    Answers (N.erase e) (insert e L) = fun A ↦ Answers N L A ∧ e ∉ A := by
  funext A
  apply propext
  rw [answers_erase (L := L) he (fun f h ↦ by simp [h])]
  simp

/-- Invariants on every prefix, including the first step to a protected face. -/
structure Prefix (N L : Finset E) : Prop where
  queried : ∀ e ∈ L, e ∉ N
  untouched : ∀ e, D.src e ∈ P → D.dst e ∈ P → e ∈ N
  touched : ∀ e ∉ N, D.src e ∈ reach D S L ∨ D.dst e ∈ reach D S L

private theorem Prefix.step {N L : Finset E} (h : Prefix D S P N L)
    (safe : Disjoint (reach D S L) P) {e : E} (he : Across D (reach D S L) e)
    {M : Finset E} (lo : L ⊆ M) (hi : M ⊆ insert e L) :
    Prefix D S P (N.erase e) M := by
  have ht : D.src e ∈ reach D S L ∨ D.dst e ∈ reach D S L := by
    by_contra! hh
    exact he (iff_of_false hh.1 hh.2)
  constructor
  · intro f hf hn
    rcases mem_insert.mp (hi hf) with rfl | h'
    · exact (notMem_erase _ _) hn
    exact h.queried f h' (mem_of_mem_erase hn)
  · intro f hs hd
    refine mem_erase.mpr ⟨?_, h.untouched _ hs hd⟩
    rintro rfl
    exact ht.elim (fun h' ↦ Set.disjoint_left.mp safe h' hs)
      (fun h' ↦ Set.disjoint_left.mp safe h' hd)
  intro f hf
  have hf' : D.src f ∈ reach D S L ∨ D.dst f ∈ reach D S L := by
    by_cases hfe : f = e
    · exact hfe.symm ▸ ht
    exact h.touched f (fun hn ↦ hf (mem_erase.mpr ⟨hfe, hn⟩))
  exact hf'.imp (fun h' ↦ reach_mono D S lo h') (fun h' ↦ reach_mono D S lo h')

/-- Only a successful stop requires exhaustion. Both stops preserve the protected bonds. -/
structure Leaf (N L : Finset E) (flag : Bool) : Prop extends Prefix D S P N L where
  outcome : flag = true ↔ Disjoint (reach D S L) P
  exhausted : flag = true → ∀ e, Across D (reach D S L) e → e ∉ N

/-- Continue with unseen edges `N` and observed closed bonds `L`. -/
def build (N L : Finset E) : Reveal.Tree E :=
  if Disjoint (reach D S L) P then
    if h : ∃ e ∈ N, Across D (reach D S L) e then
      .test h.choose (build (N.erase h.choose) (insert h.choose L)) (build (N.erase h.choose) L)
    else .stop true
  else .stop false
termination_by N.card
decreasing_by all_goals exact card_erase_lt_of_mem h.choose_spec.1

variable [Fintype E]

/-- The tree uses only the graph, seeds and protected faces. It sees no configuration. -/
def tree : Reveal.Tree E := build D S P univ ∅

/-- Paired induction follows the lower exploration. The only upper restriction besides its
initial event `Z` is the cylinder of its own answers. Every lower positive remains positive. -/
theorem paired_induction (Z : Finset E → Prop)
    (M : Reveal.Tree E → (Finset E → Prop) → (Finset E → Prop) → Prop)
    (stop : ∀ (N L U : Finset E) (flag : Bool), Leaf D S P N L flag → U ⊆ L →
      M (.stop flag) (Answers N L) (fun A ↦ Z A ∧ Answers N U A))
    (step : ∀ e l r H K,
      M r (fun A ↦ H A ∧ e ∈ A) (fun A ↦ K A ∧ e ∈ A) →
      M l (fun A ↦ H A ∧ e ∉ A) (fun A ↦ K A ∧ e ∈ A) →
      M l (fun A ↦ H A ∧ e ∉ A) (fun A ↦ K A ∧ e ∉ A) →
      M (.test e l r) H K) :
    M (tree D S P) (fun _ ↦ True) Z := by
  suffices aux : ∀ N L U, Prefix D S P N L → U ⊆ L →
      M (build D S P N L) (Answers N L) (fun A ↦ Z A ∧ Answers N U A) by
    have h : Prefix D S P univ ∅ := by constructor <;> simp
    have ha : Answers (univ : Finset E) ∅ = fun _ ↦ True := by ext; simp [Answers]
    simpa only [tree, ha, and_true] using aux univ ∅ ∅ h (Finset.Subset.refl _)
  intro N
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    intro L U hp hu
    rw [build]
    split
    case isFalse h =>
      exact stop _ _ _ _ ⟨hp, by simp [h], by simp⟩ hu
    case isTrue safe =>
      split
      case isFalse h =>
        exact stop _ _ _ _ ⟨hp, by simp [safe], fun _ e he hn ↦ h ⟨e, hn, he⟩⟩ hu
      case isTrue h =>
        let e := h.choose
        have hn : e ∈ N := h.choose_spec.1
        have hc : Across D (reach D S L) e := h.choose_spec.2
        have hl : e ∉ L := fun h' ↦ hp.queried _ h' hn
        have hu' : e ∉ U := fun h' ↦ hl (hu h')
        have op := Prefix.step D S P hp safe hc (Finset.Subset.refl L) (subset_insert e L)
        have cl := Prefix.step D S P hp safe hc (subset_insert e L) (Finset.Subset.refl _)
        have descend := ih (N.erase e) (erase_ssubset hn)
        apply step
        · simpa only [answers_open hn hl, answers_open hn hu', and_assoc] using
            descend L U op hu
        · simpa only [answers_closed hn, answers_open hn hu', and_assoc] using
            descend _ U cl (hu.trans (subset_insert _ _))
        · simpa only [answers_closed hn, and_assoc] using
            descend _ (insert e U) cl (insert_subset_insert e hu)

variable {N L U A : Finset E} {flag : Bool}

/-- Recover the minimal reached region from the lower history alone. -/
def visited (H : Finset E → Prop) : Set F :=
  {x | ∀ A, H A → x ∈ reach D S (univ \ A)}

theorem Prefix.subset_closed (h : Prefix D S P N L) (ha : Answers N L A) : L ⊆ univ \ A :=
  fun e he ↦ mem_sdiff.mpr ⟨mem_univ _, (ha e (h.queried e he)).mpr he⟩

theorem Prefix.visited_eq (h : Prefix D S P N L) :
    visited D S (Answers N L) = reach D S L := by
  ext x
  constructor
  · intro hx
    have hA : Answers N L (univ \ L) := by intro e _; simp
    simpa using hx _ hA
  exact fun hx _ ha ↦ reach_mono D S (h.subset_closed D S P ha) hx

/-- The primal edges crossing the dual frontier. -/
def interface (R : Set F) : Finset E := univ.filter (Across D R)

theorem Leaf.open_interface (h : Leaf D S P N L flag) (hs : flag = true)
    (hu : U ⊆ L) (ha : Answers N U A) : interface D (reach D S L) ⊆ A := by
  intro e he
  have hc := (mem_filter.mp he).2
  by_contra hn
  exact Across.not_closed D S hc (hu ((ha e (h.exhausted hs _ hc)).mp hn))

/-- A region containing the seeds and surrounded by open edges traps every closed path. -/
theorem reach_subset {R : Set F} (hS : S ⊆ R) (hA : interface D R ⊆ A) :
    reach D S (univ \ A) ⊆ R := by
  have h : D.Compatible (univ \ A) (fun y ↦ y ∈ R) := by
    intro e he
    apply propext
    by_contra hn
    exact (mem_sdiff.mp he).2 (hA (mem_filter.mpr ⟨mem_univ _, hn⟩))
  rintro y ⟨x, hx, hxy⟩
  exact (D.eq_of_compatible _ h hxy).mp (hS hx)

theorem Leaf.reach_eq (h : Leaf D S P N L flag) (hs : flag = true) (ha : Answers N L A) :
    reach D S (univ \ A) = reach D S L := by
  refine Set.Subset.antisymm ?_ (reach_mono D S (h.toPrefix.subset_closed D S P ha))
  exact reach_subset D S (fun x hx ↦ ⟨x, hx, rfl⟩)
    (h.open_interface D S P hs (Finset.Subset.refl _) ha)

/-- Exact stopping event, including the case of a seed in the protected region. -/
theorem success_iff (A : Finset E) :
    (tree D S P).success A ↔ Disjoint (reach D S (univ \ A)) P := by
  refine paired_induction D S P (fun _ ↦ True)
    (fun T H _ ↦ H A → (T.success A ↔ Disjoint (reach D S (univ \ A)) P)) ?_ ?_ trivial
  · intro N L U flag h _ ha
    rw [Reveal.Tree.success]
    constructor
    · intro hs
      rw [h.reach_eq D S P hs ha]
      exact h.outcome.mp hs
    exact fun hd ↦ h.outcome.mpr (hd.mono_left (reach_mono D S (h.toPrefix.subset_closed D S P ha)))
  intro e l r H K op _ cl ha
  rw [Reveal.Tree.success]
  split
  · next he => exact op ⟨ha, he⟩
  · next he => exact cl ⟨ha, he⟩

/-- Any separating open interface guarantees success. -/
theorem success_of_separator {R : Set F} (hS : S ⊆ R) (hP : Disjoint R P)
    (hA : interface D R ⊆ A) : (tree D S P).success A :=
  (success_iff D S P A).mpr (hP.mono_left (reach_subset D S hS hA))

/-- Deterministic dual barrier criterion with a witness on the successful side. -/
theorem success_iff_separator (A : Finset E) :
    (tree D S P).success A ↔ ∃ R, S ⊆ R ∧ Disjoint R P ∧ interface D R ⊆ A := by
  constructor
  · intro hs
    refine ⟨reach D S (univ \ A), fun x hx ↦ ⟨x, hx, rfl⟩, (success_iff D S P A).mp hs, ?_⟩
    intro e he
    by_contra hn
    exact Across.not_closed D S (mem_filter.mp he).2 (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  rintro ⟨_, hS, hP, hA⟩
  exact success_of_separator D S P hS hP hA

theorem success_mono : Monotone (tree D S P).success := by
  intro A B h hs
  obtain ⟨_, hS, hP, hA⟩ := (success_iff_separator D S P A).mp hs
  exact success_of_separator D S P hS hP (hA.trans h)

/-- No conditioning or FK assumptions are needed to evaluate the failure event. -/
theorem failure_eq (μ : Weight (Finset E)) :
    (tree D S P).failureProbability μ =
      event μ (fun A ↦ ∃ x ∈ S, ∃ y ∈ P, D.Linked (univ \ A) x y) := by
  unfold Reveal.Tree.failureProbability
  apply congrArg (event μ)
  funext A
  apply propext
  rw [success_iff, Set.not_disjoint_iff]
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, hy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ⟨y, ⟨x, hx, hxy⟩, hy⟩

section History

variable {V : Type*} {G : Network V E} (C : G.WiredCut)

omit [Fintype E] in
private theorem wired_mono {B : Finset E} (h : A ⊆ B) (hw : C.Wired A) : C.Wired B := by
  have hh : A \ C.edges ⊆ B \ C.edges := by
    intro e he
    obtain ⟨ha, hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨h ha, hn⟩
  intro e he
  exact ⟨fun hs ↦ G.linked_mono _ hh ((hw e he).1 hs),
    fun hd ↦ G.linked_mono _ hh ((hw e he).2 hd)⟩

/-- Only the geometry of the cut remains. Its interior bonds lie between unvisited
faces, and its wiring is witnessed by the edges crossing the reached set. -/
theorem Leaf.history (h : Leaf D S P N L true) (hu : U ⊆ L)
    (inside : ∀ e ∈ C.edges, D.src e ∉ reach D S L ∧ D.dst e ∉ reach D S L)
    (wire : C.Wired (interface D (reach D S L)))
    {X T : Set V} (ht : Disjoint T C.inside) {Z : Finset E → Prop}
    (hz : ∀ A, Z A ↔ Network.WiredCut.Arm G X T A) :
    C.History X (fun A ↦ Z A ∧ Answers N U A) := by
  have exterior (A : Finset E) : Answers N U (A \ C.edges) ↔ Answers N U A := by
    unfold Answers
    refine forall_congr' fun e ↦ forall_congr' fun he ↦ ?_
    have ho : e ∉ C.edges := by
      intro hi
      exact (h.touched e he).elim (inside e hi).1 (inside e hi).2
    simp [ho]
  refine ⟨T, Answers N U, ht, ?_⟩
  intro A
  simp only [exterior, hz]
  constructor
  · rintro ⟨ha, hk⟩
    exact ⟨hk, wired_mono C (h.open_interface D S P rfl hu hk) wire, ha⟩
  exact fun hk ↦ ⟨hk.2.2, hk.1⟩

end History

end StatMech.DualFlood

namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Network Reveal

variable {F : Type*} {m : ℕ} {u v R b : ℝ} (D : Network F (Edge m)) (S P : Set F)

/-- Apply the very same cut rule at each target. The geometry is deterministic, and the
failure estimate only needs to handle answer cylinders outside the protected bonds. -/
theorem flood_traces (cut : Set F → (net m).WiredCut) (W : Reference (squareFK m) b)
    (protect : ∀ e, e ∉ W.far → D.src e ∈ P ∧ D.dst e ∈ P)
    (geometry : ∀ L, Disjoint (reach D S L) P →
      let B := reach D S L
      let C := cut B
      disc v m ⊆ C.inside ∧ C.inside ⊆ disc R m ∧
        (∀ e ∈ C.edges, D.src e ∉ B ∧ D.dst e ∉ B) ∧ C.Wired (interface D B))
    (arm : ∀ A, (cross u R).atBox m A ↔ WiredCut.Arm (net m) (disc u m) (disc R m)ᶜ A)
    (failure : ∀ {N U : Finset (Edge m)} {K : Finset (Edge m) → Prop},
      (∀ e ∉ N, e ∈ W.far) → (∀ A, K A ↔ (cross u R).atBox m A ∧ Answers N U A) →
      W.Covers (fun A ↦ K A ∧ (point v).atBox m A) K) :
    Traces u v (fun H ↦ cut (visited D S H)) W (tree D S P) (fun _ ↦ True)
      ((cross u R).atBox m) := by
  refine paired_induction D S P _ _ ?_ ?_
  · intro N L U flag h hu
    rw [Traces]
    intro _ _
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine failure (N := N) (U := U) ?_ (fun _ ↦ Iff.rfl)
      intro e he
      by_contra hf
      exact he (h.untouched _ (protect e hf).1 (protect e hf).2)
    simp only [↓reduceIte, h.toPrefix.visited_eq D S P]
    obtain ⟨hv, hr, hi, hw⟩ := geometry L (h.outcome.mp rfl)
    refine ⟨hv, h.history D S P _ hu hi hw ?_ arm⟩
    exact Set.disjoint_left.mpr fun _ hn hx ↦ hn (hr hx)
  intro e l r H K op mix cl
  rw [Traces]
  exact ⟨op, mix, cl⟩

end StatMech.ThreeState.SquareBox.Increasing
