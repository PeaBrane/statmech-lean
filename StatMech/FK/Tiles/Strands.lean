module

public import StatMech.FK.Tiles.Frame

/-!
# The strands of a choice of switches

A strand which starts at a wall ends at a wall, and all others are closed.

* `Diagram.Runs`: the strand from `f` has the sides `run σ f j` and `pass σ (run σ f j)`, `j < n`.
* `Diagram.exists_runs`, `Diagram.mem_strand_iff`, `Diagram.prod_strand`.
-/
@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {D : Diagram M} {σ : Tile M → Bool} {f g : Flag M}

omit [NeZero M] in
theorem link_symm (hw : ∀ f, D.wall (opp f) = D.wall f) (h : D.Link σ f g) : D.Link σ g f := by
  rcases h with rfl | ⟨h, rfl⟩
  · exact .inl (pass_pass σ f).symm
  · exact .inr ⟨by rw [hw, h], (opp_opp f).symm⟩

omit [NeZero M] in
theorem link_pass (σ : Tile M → Bool) (f : Flag M) : D.Link σ f (pass σ f) := .inl rfl

theorem mem_strand : g ∈ D.strand σ f ↔ Relation.ReflTransGen (D.Link σ) f g := by simp [strand]

theorem mem_strand_self : f ∈ D.strand σ f := mem_strand.2 .refl

theorem strand_eq (hw : ∀ f, D.wall (opp f) = D.wall f) (h : g ∈ D.strand σ f) :
    D.strand σ g = D.strand σ f := by
  rw [mem_strand] at h
  have h' : Relation.ReflTransGen (D.Link σ) g f := by
    induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.head (link_symm hw hxy)
  ext x
  rw [mem_strand, mem_strand]
  exact ⟨h.trans, h'.trans⟩

theorem strand_mem (D : Diagram M) (σ : Tile M → Bool) (f : Flag M) : D.strand σ f ∈ D.strands σ :=
  mem_image_of_mem _ (mem_univ _)

theorem strand_eq_iff (hw : ∀ f, D.wall (opp f) = D.wall f) {S : Finset (Flag M)}
    (hS : S ∈ D.strands σ) : D.strand σ f = S ↔ f ∈ S := by
  obtain ⟨g, -, rfl⟩ := mem_image.1 hS
  exact ⟨fun e ↦ e ▸ mem_strand_self, fun h ↦ strand_eq hw h⟩

theorem pass_mem {S : Finset (Flag M)} (hS : S ∈ D.strands σ) (hf : f ∈ S) : pass σ f ∈ S := by
  obtain ⟨g, -, rfl⟩ := mem_image.1 hS
  exact mem_strand.2 ((mem_strand.1 hf).tail (link_pass σ f))

theorem opp_mem {S : Finset (Flag M)} (hS : S ∈ D.strands σ) (hf : f ∈ S)
    (h : D.wall f = false) : opp f ∈ S := by
  obtain ⟨g, -, rfl⟩ := mem_image.1 hS
  exact mem_strand.2 ((mem_strand.1 hf).tail (.inr ⟨h, rfl⟩))

/-- The strand from `f` has `n` steps: it is an arc between two walls, or it is closed. -/
structure Runs (D : Diagram M) (σ : Tile M → Bool) (f : Flag M) (n : ℕ) : Prop where
  pos : 0 < n
  inner : ∀ j, j + 1 < n → D.wall (pass σ (run σ f j)) = false
  ends : (D.wall f ∧ D.wall (pass σ (run σ f (n - 1)))) ∨
    D.wall f = false ∧ D.wall (pass σ (run σ f (n - 1))) = false ∧ run σ f n = f
  inj : ∀ i j, i < n → j < n → run σ f i = run σ f j → i = j

omit [NeZero M] in
theorem run_cancel {i j : ℕ} (h : run σ f (i + j) = run σ f i) : run σ f j = f := by
  induction i with
  | zero => simpa [run] using h
  | succ i ih =>
    apply ih
    rw [show i + 1 + j = i + j + 1 by ring, run, run] at h
    have := congrArg opp h
    rw [opp_opp, opp_opp] at this
    have := congrArg (pass σ) this
    rwa [pass_pass, pass_pass] at this

theorem run_mem (hin : ∀ j, D.wall (pass σ (run σ f j)) = false) (j : ℕ) :
    run σ f j ∈ D.strand σ f := by
  induction j with
  | zero => exact mem_strand_self
  | succ j ih => exact opp_mem (strand_mem D σ f) (pass_mem (strand_mem D σ f) ih) (hin j)

theorem exists_runs (hw : ∀ f, D.wall (opp f) = D.wall f)
    (hf : D.wall f = true ∨ ∀ g ∈ D.strand σ f, D.wall g = false) : ∃ n, D.Runs σ f n := by
  have hex : ∃ j, D.wall (pass σ (run σ f j)) = true ∨ run σ f (j + 1) = f := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (run σ f)
    wlog h : i < j generalizing i j
    · exact this j i hij.symm e.symm (by omega)
    · refine ⟨j - i - 1, .inr (run_cancel (i := i) ?_)⟩
      rw [show i + (j - i - 1 + 1) = j by omega, e]
  have hlt : ∀ j < Nat.find hex, D.wall (pass σ (run σ f j)) = false ∧ run σ f (j + 1) ≠ f :=
    fun j hj ↦ by simpa [not_or] using Nat.find_min hex hj
  refine ⟨Nat.find hex + 1, by omega, fun j hj ↦ (hlt j (by omega)).1, ?_, fun i j hi hj e ↦ ?_⟩
  · rw [Nat.add_sub_cancel]
    rcases Nat.find_spec hex with h | h
    · rcases hf with hf | hf
      · exact .inl ⟨hf, h⟩
      · have hin : ∀ j ≤ Nat.find hex, run σ f j ∈ D.strand σ f := by
          intro j hj
          induction j with
          | zero => exact mem_strand_self
          | succ j ih =>
            exact opp_mem (strand_mem D σ f) (pass_mem (strand_mem D σ f) (ih (by omega)))
              (hlt j (by omega)).1
        rw [hf _ (pass_mem (strand_mem D σ f) (hin _ le_rfl))] at h
        exact absurd h (by simp)
    · have h' : D.wall (pass σ (run σ f (Nat.find hex))) = D.wall f := by
        rw [← hw, ← run, h]
      cases c : D.wall f
      · exact .inr ⟨rfl, h'.trans c, h⟩
      · exact .inl ⟨rfl, h'.trans c⟩
  · by_contra hne
    wlog h : i < j generalizing i j
    · exact this j i hj hi e.symm (fun e ↦ hne e.symm) (by omega)
    · refine (hlt (j - i - 1) (by omega)).2 (run_cancel (i := i) ?_)
      rw [show i + (j - i - 1 + 1) = j by omega, e]

namespace Runs

variable {n : ℕ}

omit [NeZero M] in
theorem wall_run (h : D.Runs σ f n) (hw : ∀ f, D.wall (opp f) = D.wall f) {j : ℕ} (h₀ : 0 < j)
    (hj : j < n) : D.wall (run σ f j) = false := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [run, hw, h.inner i hj]

theorem mem_iff (h : D.Runs σ f n) :
    g ∈ D.strand σ f ↔ ∃ j < n, g = run σ f j ∨ g = pass σ (run σ f j) := by
  have hpos := h.pos
  constructor
  · intro hg
    rw [mem_strand] at hg
    induction hg with
    | refl => exact ⟨0, hpos, .inl rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨j, hj, e⟩ := ih
      rcases hxy with rfl | ⟨hx, rfl⟩
      · rcases e with rfl | rfl
        · exact ⟨j, hj, .inr rfl⟩
        · exact ⟨j, hj, .inl (pass_pass σ _)⟩
      · rcases e with rfl | rfl
        · obtain rfl | ⟨i, rfl⟩ : j = 0 ∨ ∃ i, j = i + 1 := by
            rcases j with _ | i
            · exact .inl rfl
            · exact .inr ⟨i, rfl⟩
          · rcases h.ends with ⟨e, -⟩ | ⟨-, -, e⟩
            · rw [run, e] at hx; exact absurd hx (by simp)
            · refine ⟨n - 1, by omega, .inr ?_⟩
              rw [show n = n - 1 + 1 by omega, run] at e
              nth_rw 1 [run, ← e]
              rw [opp_opp]
          · exact ⟨i, by omega, .inr (by rw [run, opp_opp])⟩
        · by_cases c : j + 1 < n
          · exact ⟨j + 1, c, .inl rfl⟩
          · obtain rfl : j = n - 1 := by omega
            rcases h.ends with ⟨-, e⟩ | ⟨-, -, e⟩
            · rw [e] at hx; exact absurd hx (by simp)
            · refine ⟨0, hpos, .inl ?_⟩
              have e' : run σ f (n - 1 + 1) = f := by rw [show n - 1 + 1 = n by omega, e]
              exact e'
  · rintro ⟨j, hj, hg⟩
    have key : ∀ i < n, run σ f i ∈ D.strand σ f := by
      intro i hi
      induction i with
      | zero => exact mem_strand_self
      | succ i ih =>
        exact opp_mem (strand_mem D σ f) (pass_mem (strand_mem D σ f) (ih (by omega)))
          (h.inner i hi)
    rcases hg with rfl | rfl
    · exact key j hj
    · exact pass_mem (strand_mem D σ f) (key j hj)

omit [NeZero M] in
theorem run_ne_pass (he : Even M) (i j : ℕ) : run σ f i ≠ pass σ (run σ f j) := by
  intro e
  have := congrArg (colour he) e
  rw [colour_pass, colour_run, colour_run] at this
  exact colour_ne he f this.symm

@[to_additive]
theorem prod_strand (h : D.Runs σ f n) (he : Even M)
    {R : Type*} [CommMonoid R] (F : Flag M → R) :
    ∏ g ∈ D.strand σ f, F g = ∏ j ∈ range n, F (run σ f j) * F (pass σ (run σ f j)) := by
  have hS : D.strand σ f = (range n).image (run σ f) ∪
      (range n).image fun j ↦ pass σ (run σ f j) := by
    ext g
    rw [h.mem_iff]
    simp only [mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl | rfl⟩
      · exact .inl ⟨j, hj, rfl⟩
      · exact .inr ⟨j, hj, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, hj, .inl rfl⟩
      · exact ⟨j, hj, .inr rfl⟩
  have hinj : ∀ i ∈ range n, ∀ j ∈ range n, run σ f i = run σ f j → i = j :=
    fun i hi j hj ↦ h.inj i j (mem_range.1 hi) (mem_range.1 hj)
  rw [hS, prod_union, prod_image hinj, prod_image, prod_mul_distrib]
  · intro i hi j hj e
    refine hinj i hi j hj ?_
    have := congrArg (pass σ) e
    simpa only [pass_pass] using this
  · rw [disjoint_left]
    intro g h₁ h₂
    obtain ⟨i, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨j, -, e⟩ := mem_image.1 h₂
    exact run_ne_pass he i j e.symm

/-- The walls of an arc are its two ends. -/
theorem wall_iff (h : D.Runs σ f n) (hw : ∀ f, D.wall (opp f) = D.wall f) (hf : D.wall f = true)
    (hg : g ∈ D.strand σ f) :
    D.wall g = true ↔ g = f ∨ g = pass σ (run σ f (n - 1)) := by
  constructor
  · intro hwg
    obtain ⟨j, hj, rfl | rfl⟩ := h.mem_iff.1 hg
    · rcases Nat.eq_zero_or_pos j with rfl | h₀
      · exact .inl rfl
      · rw [h.wall_run hw h₀ hj] at hwg; exact absurd hwg (by simp)
    · by_cases c : j + 1 < n
      · rw [h.inner j c] at hwg; exact absurd hwg (by simp)
      · exact .inr (by rw [show j = n - 1 by omega])
  · rintro (rfl | rfl)
    · exact hf
    · rcases h.ends with ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · rw [e] at hf; exact absurd hf (by simp)

end Runs
end Diagram
end StatMech.Tiles
