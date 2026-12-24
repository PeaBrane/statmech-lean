module

public import StatMech.FK.Tiles.Nesting

/-!
# The number of loops of a capped diagram

* `Diagram.card_counted_le`: if the wall sides are joined in pairs, a high side with the low side
  after it, then every strand with the factor `2 cos lam` is in a loop of its own.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {r : ℕ} {D : Diagram M} {σ : Tile M → Bool} {f : Flag M} {cap : Flag M → Flag M}

/-- The steps of a loop: along a strand, or by a cap. -/
def CapLink (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool) (f g : Flag M) : Prop :=
  D.Link σ f g ∨ D.wall f ∧ g = cap f

/-- The loop of a flag, after the wall sides are joined in pairs. -/
def loopOf (D : Diagram M) (cap : Flag M → Flag M) (σ : Tile M → Bool) (f : Flag M) :
    Finset (Flag M) := univ.filter (Relation.ReflTransGen (D.CapLink cap σ) f)

theorem mem_loopOf {g : Flag M} :
    g ∈ D.loopOf cap σ f ↔ Relation.ReflTransGen (D.CapLink cap σ) f g := by simp [loopOf]

theorem mem_loopOf_self : f ∈ D.loopOf cap σ f := mem_loopOf.2 .refl

theorem loops_eq : D.loops cap σ = #(univ.image (D.loopOf cap σ)) := rfl

/-- A closed strand is a loop. -/
theorem loopOf_closed (hw : ∀ g ∈ D.strand σ f, D.wall g = false) {g : Flag M}
    (hg : g ∈ D.loopOf cap σ f) : g ∈ D.strand σ f := by
  rw [mem_loopOf] at hg
  induction hg with
  | refl => exact mem_strand_self
  | tail _ hxy ih =>
    rcases hxy with h | ⟨h, -⟩
    · exact mem_strand.2 ((mem_strand.1 ih).tail h)
    · rw [hw _ ih] at h; exact absurd h (by simp)

namespace SmallArc

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}

/-- A strand from a wall side between the ends of an arc, or from an end, ends there. -/
theorem wall_below (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (hk : 0 < k) {i : ℤ}
    (hi₀ : 0 ≤ i) (hi : i ≤ k) {g : Flag M} (hg : g ∈ D.strand σ (along f i))
    (hw : D.wall g = true) : ∃ j, 0 ≤ j ∧ j ≤ k ∧ g = along f j := by
  have ends : g ∈ D.strand σ f → ∃ j, 0 ≤ j ∧ j ≤ k ∧ g = along f j := fun hg ↦ by
    rcases h.wall_left hd hg hw with rfl | rfl
    · exact ⟨0, le_rfl, hk.le, (along_zero _).symm⟩
    · exact ⟨k, hk.le, le_rfl, rfl⟩
  rcases hi₀.eq_or_lt with rfl | hi₀
  · exact ends (by rwa [along_zero] at hg)
  rcases hi.eq_or_lt with rfl | hi
  · refine ends ?_
    have hm := h.runs.last_mem
    rw [(h.last_eq hd).2] at hm
    rwa [strand_eq h.reg.wall_opp hm] at hg
  · obtain ⟨j, h₁, h₂, e⟩ := h.nested hd hk hi₀ hi hg hw
    exact ⟨j, h₁.le, h₂.le, e⟩

/-- The loop of a high left end meets the wall between the ends of the arc only. -/
theorem wall_loopOf (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (hk : 0 < k)
    (hh : D.high f = true) (hm : ∀ i : ℕ, i < k → ¬D.Mark (along f i)) (hcap : D.Caps cap)
    {g : Flag M} (hg : g ∈ D.loopOf cap σ f) (hw : D.wall g = true) :
    ∃ j, 0 ≤ j ∧ j ≤ k ∧ g = along f j := by
  have hodd := h.parity hd
  have hwall : ∀ i : ℤ, 0 ≤ i → i ≤ k → D.wall (along f i) = true := fun i h₁ h₂ ↦
    h.between (.inl ⟨h₁, h₂⟩)
  have hhigh : ∀ m : ℕ, (m : ℤ) ≤ k → D.high (along f m) = !m.bodd := fun m hmk ↦ by
    rw [(h.reg.flat_run (m := m) (fun i hi ↦ hwall i (by omega) (by omega))
      fun i hi ↦ hm i (by omega)).2, hh, Bool.true_xor]
  have hbodd : ∀ m : ℕ, m.bodd = true ↔ Odd (m : ℤ) := fun m ↦ by
    rw [Int.odd_natCast, Nat.odd_iff, Nat.mod_two_of_bodd]
    cases m.bodd <;> simp
  have hnext : ∀ m : ℕ, (m : ℤ) < k → m.bodd = false →
      cap (along f m) = along f (m + 1 : ℕ) := fun m hmk hb ↦ by
    have e : along (along f m) 1 = along f (m + 1 : ℕ) := by rw [along_add]; push_cast; rfl
    rw [← e]
    refine hcap.next _ (hwall _ (by omega) hmk.le) (by rw [hhigh m hmk.le, hb]; rfl) ?_ ?_ <;>
      rw [e]
    · exact hwall _ (by omega) (by push_cast; omega)
    · rw [hhigh _ (by push_cast; omega), Nat.bodd_succ, hb]; rfl
  have key : ∃ i, 0 ≤ i ∧ i ≤ k ∧ g ∈ D.strand σ (along f i) := by
    rw [mem_loopOf] at hg
    clear hw
    induction hg with
    | refl => exact ⟨0, le_rfl, hk.le, by rw [along_zero]; exact mem_strand_self⟩
    | @tail x y _ hxy ih =>
      obtain ⟨i, h₁, h₂, hx⟩ := ih
      rcases hxy with h' | ⟨hxw, rfl⟩
      · exact ⟨i, h₁, h₂, mem_strand.2 ((mem_strand.1 hx).tail h')⟩
      · obtain ⟨j, h₃, h₄, rfl⟩ := h.wall_below hd hk h₁ h₂ hx hxw
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, by omega⟩
        cases hb : m.bodd
        · have hne : (m : ℤ) ≠ k := fun e ↦ by
            rw [← e, ← hbodd, hb] at hodd
            exact absurd hodd (by simp)
          exact ⟨(m + 1 : ℕ), by omega, by push_cast; omega, by
            rw [hnext m (by omega) hb]; exact mem_strand_self⟩
        · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by
            rcases m with _ | m
            · simp at hb
            · rfl⟩
          rw [Nat.bodd_succ] at hb
          have := hnext l (by push_cast at h₄; omega) (by simpa using hb)
          exact ⟨l, by omega, by push_cast at h₄; omega, by
            rw [← this, (hcap.wall _ (hwall l (by omega) (by push_cast at h₄; omega))).2.1]
            exact mem_strand_self⟩
  obtain ⟨i, h₁, h₂, hg'⟩ := key
  exact h.wall_below hd hk h₁ h₂ hg' hw

end SmallArc

/-- The first side of a strand with the factor `2 cos lam`. -/
private def Leads (D : Diagram M) (r : ℕ) (σ : Tile M → Bool) (S : Finset (Flag M))
    (f : Flag M) : Prop := D.strand σ f = S ∧ ((∀ g ∈ S, D.wall g = false) ∨
  ∃ A d b n k, D.SmallArc r σ f A d b n k ∧ d n = 1 ∧ 0 < k ∧ D.high f = true ∧
    ∀ i : ℕ, i < k → ¬D.Mark (along f i))

private theorem exists_leads (hD : D.Regular r) {S : Finset (Flag M)} (hS : S ∈ D.strands σ)
    (h : D.Counted r σ S) : ∃ f, D.Leads r σ S f := by
  rcases h with ⟨h, -⟩ | ⟨hsm, hs, f, hf, k, hk, hkr, hfk, hw, hwk, hh, hm⟩
  · obtain ⟨f, -, rfl⟩ := mem_image.1 hS
    exact ⟨f, rfl, .inl fun g hg ↦ (h g hg).1⟩
  · obtain rfl := ((strand_eq_iff hD.wall_opp hS).2 hf).symm
    refine ⟨f, rfl, .inr ?_⟩
    obtain ⟨A, d, b, n, k', h⟩ := exists_smallArc hD hw hs hsm
    have hM := hD.size
    have hk' := h.abs_lt
    rw [abs_lt] at hk'
    have hne : along f k ≠ f := fun e ↦ by
      have := along_inj (e.trans (along_zero f).symm) (by rw [abs_lt]; omega)
      omega
    have e := ((h.runs.wall_iff hD.wall_opp hw hfk).1 hwk).resolve_left hne
    rcases h.ends with ⟨-, hd, e'⟩ | ⟨-, -, e'⟩ <;> rw [e'] at e
    · obtain rfl := along_inj e (by rw [abs_lt]; omega)
      exact ⟨A, d, b, n, k, h, hd, hk, hh, hm⟩
    · have : ∀ q : Fin 4, q ≠ q + 2 := by decide
      exact absurd (congrArg Prod.snd e) (this f.2)

/-- **Every strand with the factor `2 cos lam` is in a loop of its own.** -/
theorem card_counted_le (hD : D.Regular r) (hcap : D.Caps cap) (σ : Tile M → Bool) :
    #{S ∈ D.strands σ | D.Counted r σ S} ≤ D.loops cap σ := by
  have hex : ∀ S, ∃ f, S ∈ D.strands σ ∧ D.Counted r σ S → D.Leads r σ S f := fun S ↦ by
    by_cases h : S ∈ D.strands σ ∧ D.Counted r σ S
    · obtain ⟨f, hf⟩ := exists_leads hD h.1 h.2
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨default, fun h' ↦ absurd h' h⟩
  choose rep hrep using hex
  rw [loops_eq]
  refine card_le_card_of_injOn (fun S ↦ D.loopOf cap σ (rep S))
    (fun S _ ↦ mem_coe.2 (mem_image_of_mem _ (mem_univ _))) fun S hS S' hS' e ↦ ?_
  obtain ⟨e₁, h₁⟩ := hrep S (by simpa using hS)
  obtain ⟨e₂, h₂⟩ := hrep S' (by simpa using hS')
  simp only at e
  generalize rep S = f at *
  generalize rep S' = f' at *
  subst e₁ e₂
  have m₁ : f' ∈ D.loopOf cap σ f := e ▸ mem_loopOf_self
  have m₂ : f ∈ D.loopOf cap σ f' := e ▸ mem_loopOf_self
  rcases h₁ with h₁ | ⟨A, d, b, n, k, a₁, hd, hk, hh, hm⟩
  · exact (strand_eq hD.wall_opp (loopOf_closed h₁ m₁)).symm
  rcases h₂ with h₂ | ⟨A', d', b', n', k', a₂, hd', hk', hh', hm'⟩
  · exact strand_eq hD.wall_opp (loopOf_closed h₂ m₂)
  obtain ⟨j, h₃, h₄, rfl⟩ := a₁.wall_loopOf hd hk hh hm hcap m₁ a₂.wall
  obtain ⟨j', h₅, h₆, e'⟩ := a₂.wall_loopOf hd' hk' hh' hm' hcap m₂ a₁.wall
  have hM := hD.size
  have b₁ := a₁.abs_lt
  have b₂ := a₂.abs_lt
  rw [abs_lt] at b₁ b₂
  rw [along_add] at e'
  have := along_inj ((along_zero f).trans e') (by rw [abs_lt]; omega)
  obtain rfl : j = 0 := by omega
  rw [along_zero]

end Diagram
end StatMech.Tiles
