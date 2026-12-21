module

public import StatMech.Potts.OrderedResponse

/-! Equality of conditional responses by swapping parts of two configurations. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Reveal

/-- If an involution preserves the product of the masses and transfers a test from the first
configuration to the second, the two histories give the same conditional probability of the test.
Only pairs satisfying both histories need to obey the swap law. -/
theorem swap_response {Ω : Type*} [Fintype Ω] (μ : Weight Ω) (s : Ω × Ω → Ω × Ω)
    (hs : Function.Involutive s) (H K P : Ω → Prop) (hH : 0 < event μ H) (hK : 0 < event μ K)
    (hc : ∀ a b, H a → K b → H (s (a, b)).1 ∧ K (s (a, b)).2 ∧
      μ.mass (s (a, b)).1 * μ.mass (s (a, b)).2 = μ.mass a * μ.mass b ∧
      (P (s (a, b)).2 ↔ P a)) :
    event μ (fun a ↦ H a ∧ P a) / event μ H = event μ (fun b ↦ K b ∧ P b) / event μ K := by
  have filtered (J : Ω → Prop) : event μ J = ∑ x ∈ univ.filter J, μ.prob x := by
    rw [sum_filter, event_sum]
  rw [div_eq_div_iff hH.ne' hK.ne', mul_comm _ (event μ H)]
  simp only [filtered, sum_mul_sum, ← sum_product']
  refine sum_nbij' s s ?_ ?_ (fun x _ ↦ hs x) (fun x _ ↦ hs x) ?_ <;>
    simp only [mem_product, mem_filter, mem_univ, true_and]
  · rintro ⟨a, b⟩ ⟨⟨ha, hp⟩, hb⟩
    obtain ⟨ha', hb', _, hp'⟩ := hc a b ha hb
    exact ⟨ha', hb', hp'.mpr hp⟩
  · rintro ⟨a, b⟩ ⟨ha, hb, hp⟩
    obtain ⟨ha', hb', _, _⟩ := hc a b ha hb
    have h := (hc _ _ ha' hb').2.2.2
    rw [Prod.mk.eta, hs] at h
    exact ⟨⟨ha', h.mp hp⟩, hb'⟩
  · rintro ⟨a, b⟩ ⟨⟨ha, _⟩, hb⟩
    simp only [Weight.prob]
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (μ.mass (s (a, b)).1), (hc a b ha hb).2.2.1]

end StatMech.Reveal
