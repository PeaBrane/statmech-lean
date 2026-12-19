module

public import StatMech.Percolation.Boolean.Cells
public import OAI.Probability.CriticalZ3.ProductCylinder

/-! The shared-bit counterexample in the Boolean paper. Each bit opens both opposite
edges of a square in one direction. This keeps positive association but can violate
failure comparison. -/
@[expose] public section
noncomputable section
open Classical MeasureTheory OAI OAI.HyperedgeComparison
namespace StatMech.Boolean.SharedBits

abbrev Vertex := Bool × Bool
abbrev Bits := Bool → Bool

def o : Vertex := (false, false)
def a₁ : Vertex := (false, true)
def a₂ : Vertex := (true, false)
def t : Vertex := (true, true)
def A : Set Vertex := {a₁, a₂}
def T : Set Vertex := {t}

/-- The bit indexed by false controls edges changing the first coordinate. -/
def adj (z : Bits) (x y : Vertex) : Prop :=
  (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ z false = true) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ z true = true)

theorem adj_symm (z : Bits) (x y : Vertex) (h : adj z x y) : adj z y x := by
  rcases h with ⟨h₁, h₂, hz⟩ | ⟨h₁, h₂, hz⟩
  · exact .inl ⟨h₁.symm, h₂.symm, hz⟩
  · exact .inr ⟨h₁.symm, h₂.symm, hz⟩

def edges (z : Bits) : Set (Vertex × Vertex) := {e | adj z e.1 e.2}

theorem edges_mono : Monotone edges := by
  intro z w hzw e he
  rcases he with ⟨h₁, h₂, hz⟩ | ⟨h₁, h₂, hz⟩
  · exact .inl ⟨h₁, h₂, Bool.le_iff_imp.mp (hzw false) hz⟩
  · exact .inr ⟨h₁, h₂, Bool.le_iff_imp.mp (hzw true) hz⟩

/-- Arbitrary increasing real observables of the edge process are positively correlated. -/
theorem associated (p : Bool → Set.Icc (0 : ℝ) 1)
    {f g : Set (Vertex × Vertex) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    FiniteAssociation.mean p (fun z ↦ f (edges z)) *
      FiniteAssociation.mean p (fun z ↦ g (edges z)) ≤
      FiniteAssociation.mean p (fun z ↦ f (edges z) * g (edges z)) :=
  FiniteAssociation.increasing p _ _ (hf.comp edges_mono) (hg.comp edges_mono)

/-- A closed bit prevents any change of its coordinate along the path. Conversely,
changing the coordinates one at a time suffices. -/
theorem path_iff (z : Bits) (x y : Vertex) :
    Relation.ReflTransGen (adj z) x y ↔
      (x.1 = y.1 ∨ z false = true) ∧ (x.2 = y.2 ∨ z true = true) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.inl rfl, .inl rfl⟩
    | tail _ h ih =>
      rcases h with ⟨_, h₂, hz⟩ | ⟨h₁, _, hz⟩
      · exact ⟨.inr hz, h₂ ▸ ih.2⟩
      · exact ⟨h₁ ▸ ih.1, .inr hz⟩
  · rintro ⟨h₁, h₂⟩
    apply Relation.ReflTransGen.trans (b := (y.1, x.2))
    · by_cases he : x.1 = y.1
      · rw [← he]
      · exact .single (.inl ⟨he, rfl, h₁.resolve_left he⟩)
    · by_cases he : x.2 = y.2
      · rw [he]
      · exact .single (.inr ⟨rfl, he, h₂.resolve_left he⟩)

def reaches (z : Bits) (x : Vertex) (S : Set Vertex) : Prop := hits (adj z) Set.univ x S

theorem reaches_target (z : Bits) (x : Vertex) :
    reaches z x T ↔ (x.1 = true ∨ z false = true) ∧ (x.2 = true ∨ z true = true) := by
  simp [reaches, hits, T, t, path_iff]

theorem reaches_intermediate (z : Bits) :
    reaches z o A ↔ z true = true ∨ z false = true := by
  simp [reaches, hits, o, A, a₁, a₂, path_iff]

/-- Both independent bits have closed probability y. -/
def params (y : Set.Icc (0 : ℝ) 1) : Bool → Set.Icc (0 : ℝ) 1 :=
  fun _ ↦ ⟨1 - y.val, sub_nonneg.mpr y.property.2, sub_le_self _ y.property.1⟩

private def bits : Bool × Bool ≃ Bits where
  toFun z i := if i then z.2 else z.1
  invFun z := (z false, z true)
  left_inv _ := rfl
  right_inv z := by funext i; cases i <;> rfl

private theorem probability (y : Set.Icc (0 : ℝ) 1) (P : Bits → Prop) :
    eventProb (params y) P =
      ∑ a : Bool, ∑ b : Bool, (if a then 1 - y.val else y.val) *
        (if b then 1 - y.val else y.val) * (if P (bits (a, b)) then 1 else 0) := by
  rw [eventProb, integral_fintype (Integrable.of_finite), ← bits.sum_comp, Fintype.sum_prod_type]
  simp [law_mass, params, bits, smul_eq_mul, mul_comm]

theorem anchor_probability (y : Set.Icc (0 : ℝ) 1) (x : Vertex) (hx : x ∈ A) :
    eventProb (params y) (fun z ↦ reaches z x T) = 1 - y.val := by
  rcases (show x = a₁ ∨ x = a₂ from hx) with rfl | rfl <;>
    simp [probability, reaches_target, bits, a₁, a₂] <;> ring

theorem failure_probability (y : Set.Icc (0 : ℝ) 1) :
    eventProb (params y) (fun z ↦ reaches z o A ∧ ¬reaches z o T) = 2 * y.val * (1 - y.val) := by
  simp only [reaches_target, reaches_intermediate]
  simp [probability, bits, o]
  ring

/-- The two anchor hypotheses hold with equality, yet the probability of reaching an
anchor without reaching the target is strictly larger than the permitted error. -/
theorem failure_comparison_fails (y : Set.Icc (0 : ℝ) 1) (hp : 0 < y.val) (hy : y.val < 1 / 2) :
    (∀ a ∈ A, eventProb (params y) (fun z ↦ reaches z a T) = 1 - y.val) ∧
      y.val < eventProb (params y) (fun z ↦ reaches z o A ∧ ¬reaches z o T) := by
  refine ⟨anchor_probability y, ?_⟩
  rw [failure_probability]
  nlinarith [mul_pos hp (show 0 < 1 - 2 * y.val by linarith)]

end StatMech.Boolean.SharedBits
