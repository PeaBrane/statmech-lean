module

public import StatMech.CMR.Forward
public import StatMech.CMR.AlmostSure
public import StatMech.CMR.Escape
public import StatMech.CMR.LocalSupport
import StatMech.Percolation.InvariantTail.Local

/-! A uniform lower bound under every finite observation gives almost-sure
percolation of each overlap sign. No translation or ergodicity hypothesis is
needed for this implication. -/
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace StatMech.CMR

variable {d : ℕ} {β : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Ω → (Fin d → ℤ) → Bool}
  {b : Ω → SimpleGraph (Fin d → ℤ)}

namespace LocalLimit

variable (L : LocalLimit (Torus.grid d) β (2*d) μ q b)
  (hβ : 0 < β) (hd : 16 ≤ d)
  (hp : 2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ blueFloor β (2*d))
  (hq : ∀ x, Measurable fun ω => q ω x)
  (hb : ∀ x y, MeasurableSet {ω | (b ω).Adj x y})

include hβ hd hp in
omit [IsProbabilityMeasure μ] in
theorem eventually_escape {S : Finset (Fin d → ℤ)}
    {P : ((Fin d → ℤ) → Bool) → SimpleGraph (Fin d → ℤ) → Prop} (hP : LocalOn S P)
    (o : Fin d → ℤ) (s : Bool)
    (ho : ∀ n, ∀ x ∈ Network.orientedBox d n, o + x ∉ S) (K : Finset (Fin d → ℤ)) :
    ∀ᶠ n in atTop, labelFloor β (2*d) / 2 * (L.vol n).prob (Torus.grid d) β P ≤
      (L.vol n).prob (Torus.grid d) β (fun r g => P r g ∧ r o = s ∧ Escapes o K g) := by
  let W := S ∪ ((Forward.finite_box d K.card).image (o + ·)).toFinset
  have hS : S ⊆ W := subset_union_left
  have hbox : ∀ x ∈ Network.orientedBox d K.card, o + x ∈ W := by
    intro x hx
    refine mem_union_right _ ?_
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, hx, rfl⟩
  filter_upwards [L.bounded, L.faithful W, L.faithful K] with n hD hW hK
  let F := L.vol n
  rw [LocalVolume.prob_eq, LocalVolume.prob_eq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (Forward.large F hβ hd hp hP o s K.card (ho _) hD hW hS hbox).trans ?_
  refine sum_le_sum fun A _ => ?_
  split
  next h =>
    have hesc := hK.escapes o A h
    refine sum_le_sum fun σ _ => sum_le_sum fun τ _ => sum_le_sum fun η _ => ?_
    simp only [F, LocalVolume.pull, hesc, and_true]
    split <;> simp_all only [F, and_true, ite_true, ite_false, le_refl]
  exact restrictedBlue_nonneg _ _ _ hβ.le A

include L hβ hd hp hq hb in
/-- A conditional root estimate in a forward orthant missing the observation. -/
theorem forward_percolation {S : Finset (Fin d → ℤ)}
    {P : ((Fin d → ℤ) → Bool) → SimpleGraph (Fin d → ℤ) → Prop} (hP : LocalOn S P)
    (o : Fin d → ℤ) (s : Bool)
    (ho : ∀ n, ∀ x ∈ Network.orientedBox d n, o + x ∉ S) :
    labelFloor β (2*d) / 2 * μ.real {ω | P (q ω) (b ω)} ≤
      μ.real {ω | P (q ω) (b ω) ∧ q ω o = s ∧ BK.InfiniteAt (b ω) o} :=
  L.infinite_lower L.ae_le (InvariantTail.measurableSet_localOn hq hb) hP o s _
    (L.eventually_escape hβ hd hp hP o s ho)

include L hβ hd hp hq hb in
theorem root_percolation (o : Fin d → ℤ) (s : Bool) :
    labelFloor β (2*d) / 2 ≤ μ.real {ω | q ω o = s ∧ BK.InfiniteAt (b ω) o} := by
  simpa using L.forward_percolation hβ hd hp hq hb (S := ∅) (P := fun _ _ => True)
    (by intro _ _ _ _ _ _; rfl) o s (by simp)

include L hβ hd hp hq hb in
theorem ae_both_blue :
    ∀ᵐ ω ∂μ, ∀ s, ∃ x, q ω x = s ∧ BK.InfiniteAt (b ω) x := by
  refine ae_all_iff.mpr fun s => ae_exists_infiniteAt hq hb s
    (half_pos (labelFloor_pos β (2*d))) ?_
  intro S P hP
  obtain ⟨o, ho⟩ := Forward.exists_origin (by omega : 0 < d) S
  exact ⟨o, L.forward_percolation hβ hd hp hq hb hP o s ho⟩

end LocalLimit
end StatMech.CMR
