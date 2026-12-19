module

public import StatMech.RandomCurrent.FieldBound
public import StatMech.RandomCurrent.Spin

/-! # Odd-cluster bound for finite Ising spin moments -/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.RandomCurrent

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (J : E → ℝ) (h : V → ℝ)

/-- Finite Ising moment with nonuniform field, evaluated directly by summing over spins. -/
def fieldMoment (A : Finset V) : ℝ :=
  (∑ σ, (∏ x ∈ A, spin (σ x)) * fieldWeight G J h σ) / ∑ σ, fieldWeight G J h σ

variable [DecidableEq E]

theorem corr_ghost_eq_fieldMoment (A : Finset V) :
    corr (ghostNetwork G) (ghostCoupling J h) (sources none (A.map .some)) =
      fieldMoment G J h A := by
  let a := fun σ : V → Bit ↦ ∑ x ∈ A, σ x
  have ha : ∀ σ τ, a (σ + τ) = a σ + a τ := by
    intros
    simp [a, sum_add_distrib]
  have hs : sources none (A.map .some) = a ∘ relative := by
    funext σ
    rw [sources, sum_map, Finset.sum_apply]
    rfl
  rw [hs, corr_ghost_eq_field G J h a ha]
  simp only [fieldMoment, a, spin_sum]

theorem corr_ghost_eq_fieldMoment_singleton (x : V) :
    corr (ghostNetwork G) (ghostCoupling J h) (pair (some x) none) =
      fieldMoment G J h {x} := by
  rw [corr_ghost_eq_magnetization]
  simp [fieldMoment]

omit [DecidableEq E] in
/-- The change in any spin moment when a nonnegative field is applied is bounded by
a sum of products of moments at that field. This includes the even case of Lemma 6.1. -/
theorem fieldMoment_bound (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) (A : Finset V) :
    0 ≤ fieldMoment G J h A - fieldMoment G J 0 A ∧
    fieldMoment G J h A - fieldMoment G J 0 A ≤
      ∑ x ∈ A, fieldMoment G J h {x} * fieldMoment G J h (A.erase x) := by
  have hn : ∀ e, 0 ≤ ghostCoupling J h e := by
    rintro (e | x)
    · exact hJ e
    · exact hh x
  have hg : ∀ e, e ∉ (univ : Finset E).map (.inl (β := V)) →
      (ghostNetwork G).src e = none ∨ (ghostNetwork G).dst e = none := by
    rintro (e | x) he
    · exact False.elim (he (mem_map.mpr ⟨e, mem_univ _, rfl⟩))
    · exact Or.inr rfl
  have hb := field_bound (ghostNetwork G) hn _ none (A.map .some) hg
  have hu : mask univ J = J := by ext; simp [mask]
  rw [mask_ghostCoupling, hu, sum_map] at hb
  simp only [← map_erase] at hb
  simpa only [corr_ghost_eq_fieldMoment,
    Function.Embedding.some_apply, corr_ghost_eq_fieldMoment_singleton] using hb

end StatMech.RandomCurrent
