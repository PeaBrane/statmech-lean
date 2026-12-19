module

public import StatMech.Percolation.Boolean.Cells

/-! Failure comparison for independent site percolation, including deterministic sites.
The incidence hypergraph has one edge for each site. Distinct labels at the same site force
even a path of length zero in the site graph to use that site's bit. -/
@[expose] public section
open OAI.HyperedgeComparison
namespace StatMech.Boolean

variable {V : Type*} (R : V → V → Prop)

namespace Incidence

abbrev Token (V : Type*) := (V × Option Bool) ⊕ (V × V)

def label (i : Option Bool) (v : V) : Token V := .inl (v, i)

/-- Shared tokens represent edges of the underlying graph. A private token belongs to a
single site, so a closed site always leaves that token isolated. -/
def graph : Hypergraph (Token V) V := fun v ↦ {t |
  match t with
  | .inl (x, _) => x = v
  | .inr (x, y) => R x y ∧ (x = v ∨ y = v)}

variable (hs : ∀ x y, R x y → R y x)

include hs in
theorem overlap {t : Token V} {x y : V} (hx : t ∈ graph R x) (hy : t ∈ graph R y) :
    x = y ∨ R x y := by
  rcases t with ⟨z, i⟩ | ⟨u, v⟩
  · exact Or.inl ((show z = x from hx).symm.trans hy)
  · obtain ⟨h, h₁⟩ : R u v ∧ (u = x ∨ v = x) := hx
    have h₂ : u = y ∨ v = y := (show R u v ∧ (u = y ∨ v = y) from hy).2
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr h
    · exact Or.inr (hs _ _ h)
    · exact Or.inl rfl

include hs in
theorem connected_iff (ω : V → Bool) (x y : V) (i j : Option Bool) :
    Connected (graph R) ω ∅ (label i x) (label j y) ↔
      (i ≠ j → ω x = true) ∧
        Relation.ReflTransGen (fun u v ↦ ω u = true ∧ ω v = true ∧ R u v) x y := by
  constructor
  · intro h
    have lift (t : Token V) (ht : Connected (graph R) ω ∅ (label i x) t) :
        t = label i x ∨ ∃ z, t ∈ graph R z ∧ ω x = true ∧ ω z = true ∧
          Relation.ReflTransGen (fun u v ↦ ω u = true ∧ ω v = true ∧ R u v) x z := by
      induction ht with
      | refl => exact .inl rfl
      | @tail u v _ step ih =>
        obtain ⟨e, he, _, hu, hv⟩ := step
        right
        refine ⟨e, hv, ?_⟩
        rcases ih with rfl | ⟨z, hz, hx, ho, path⟩
        · have hxe : x = e := hu
          subst e
          exact ⟨he, he, .refl⟩
        · refine ⟨hx, he, ?_⟩
          rcases overlap R hs hz hu with rfl | hze
          · exact path
          · exact path.tail ⟨ho, he, hze⟩
    rcases lift _ h with hxy | ⟨z, hz, hx, _, path⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hxy)
      exact ⟨fun hne ↦ (hne rfl).elim, .refl⟩
    · have hyz : y = z := hz
      subst z
      exact ⟨fun _ ↦ hx, path⟩
  · rintro ⟨h, path⟩
    induction path with
    | refl =>
      by_cases hij : i = j
      · subst j
        exact .refl
      · exact Relation.ReflTransGen.single ⟨x, h hij, Set.disjoint_empty _, rfl, rfl⟩
    | @tail u v _ step ih =>
      obtain ⟨hu, hv, huv⟩ := step
      have ha : Adj (graph R) ω ∅ (label j u) (.inr (u, v)) :=
        ⟨u, hu, Set.disjoint_empty _, rfl, huv, Or.inl rfl⟩
      have hb : Adj (graph R) ω ∅ (.inr (u, v)) (label j v) :=
        ⟨v, hv, Set.disjoint_empty _, ⟨huv, Or.inr rfl⟩, rfl⟩
      exact (ih.tail ha).tail hb

include hs in
theorem meets_iff (ω : V → Bool) (x : V) (T : Set V) (i j : Option Bool) :
    Meets (graph R) ω ∅ (label i x) (label j '' T) ↔
      (i ≠ j → ω x = true) ∧ site R ω x T := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, path⟩
    obtain ⟨ho, hxy⟩ := (connected_iff R hs ω x y i j).mp path
    exact ⟨ho, y, hy, hxy⟩
  · rintro ⟨ho, y, hy, hxy⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (connected_iff R hs ω x y i j).mpr ⟨ho, hxy⟩⟩

end Incidence

open Incidence

variable [Fintype V] (hs : ∀ x y, R x y → R y x) (p : V → Set.Icc (0 : ℝ) 1)
  (o : V) (A T : Set V) (b : ℝ)

include hs in
/-- Failure comparison with reflexive connectivity, suitable for fixed occupied anchors. -/
theorem site_failure_comparison_mul
    (hb : ∀ a ∈ A, 1 - b ≤ eventProb p (fun ω ↦ site R ω a T)) :
    eventProb p (fun ω ↦ site R ω o A ∧ ¬site R ω o T) ≤
      b * eventProb p (fun ω ↦ site R ω o A) := by
  have hc := failure_comparison_mul (graph R) p (label none o) (label none '' A)
    (label none '' T) b (by
      rintro _ ⟨a, ha, rfl⟩
      simpa [meets_iff R hs] using hb a ha)
  simpa [meets_iff R hs] using hc

include hs in
theorem site_failure_comparison (hb0 : 0 ≤ b)
    (hb : ∀ a ∈ A, 1 - b ≤ eventProb p (fun ω ↦ site R ω a T)) :
    eventProb p (fun ω ↦ site R ω o A ∧ ¬site R ω o T) ≤ b :=
  (site_failure_comparison_mul R hs p o A T b hb).trans
    (mul_le_of_le_one_right hb0 (eventProb_le_one _ _))

include hs in
/-- The finite site version of the Boolean paper's failure comparison, with the convention
that even a singleton path requires an open site. The three labels distinguish the origin,
the intermediate sites and the target, which may overlap in the underlying graph. -/
theorem open_site_failure_comparison_mul
    (hb : ∀ a ∈ A, 1 - b ≤ eventProb p (fun ω ↦ ω a = true ∧ site R ω a T)) :
    eventProb p (fun ω ↦ (ω o = true ∧ site R ω o A) ∧ ¬(ω o = true ∧ site R ω o T)) ≤
      b * eventProb p (fun ω ↦ ω o = true ∧ site R ω o A) := by
  have hc := failure_comparison_mul (graph R) p (label none o) (label (some false) '' A)
    (label (some true) '' T) b (by
      rintro _ ⟨a, ha, rfl⟩
      simpa [meets_iff R hs] using hb a ha)
  simpa [meets_iff R hs] using hc

include hs in
theorem open_site_failure_comparison (hb0 : 0 ≤ b)
    (hb : ∀ a ∈ A, 1 - b ≤ eventProb p (fun ω ↦ ω a = true ∧ site R ω a T)) :
    eventProb p (fun ω ↦ (ω o = true ∧ site R ω o A) ∧ ¬(ω o = true ∧ site R ω o T)) ≤ b :=
  (open_site_failure_comparison_mul R hs p o A T b hb).trans
    (mul_le_of_le_one_right hb0 (eventProb_le_one _ _))

end StatMech.Boolean
