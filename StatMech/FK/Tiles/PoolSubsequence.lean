module

public import StatMech.FK.Tiles.TermPool

/-!
# A common subsequence for finite pools of summands

At fixed mesh each node of a finite scheme can have a different pool. Record one
index for each occurrence of a summand. The tuple of these bounded words takes
only finitely many values, so one subsequence works for every node.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles.PlaneTrace
open Diagram

/-- Stabilize one witness per index along a single subsequence. The witnesses need
only exist eventually and may come from different finite types. -/
theorem simultaneous_subsequence {ν : Type*} [Finite ν] {σ : ν → Type*} [∀ a, Finite (σ a)]
    {p : ∀ a, σ a → ℕ → Prop} (h : ∀ a, ∀ᶠ j in atTop, ∃ s, p a s j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ w : ∀ a, σ a, ∀ j a, p a (w a) (f j) := by
  have e : ∀ᶠ j in atTop, ∃ w : ∀ a, σ a, ∀ a, p a (w a) j :=
    (eventually_all.mpr h).mono fun _ hj ↦ Classical.axiomOfChoice hj
  obtain ⟨w, hw⟩ := frequently_exists.mp e.frequently
  obtain ⟨f, hf, hw'⟩ := extraction_of_frequently_atTop hw
  exact ⟨f, hf, w, hw'⟩

variable {L : ℕ → ℕ}

/-- Both indices in the agreement condition can be restricted to a subsequence. -/
theorem FixedData.subseq {D : ∀ j, Diagram (L j)} {F : Finset Port} (h : FixedData D F)
    {f : ℕ → ℕ} (hf : StrictMono f) :
    FixedData (L := fun j ↦ L (f j)) (fun j ↦ D (f j)) F :=
  ⟨hf.tendsto_atTop.eventually h.support,
    (hf.tendsto_atTop.eventually h.agree).mono fun _ hj ↦ hf.tendsto_atTop.eventually hj⟩

namespace TermPool

private abbrev Word {N : ∀ j, Comb (L j)} (P : TermPool N) :=
  Σ k : Fin (P.bound + 1), Fin k.val → P.ι

private theorem exists_word {N : ∀ j, Comb (L j)} (P : TermPool N) :
    ∀ᶠ j in atTop, ∃ w : P.Word,
      N j = List.ofFn fun i ↦ (P.coeff (w.2 i), P.term (w.2 i) j) := by
  filter_upwards [P.size, P.cover] with j hj hcov
  choose e he using fun i : Fin (N j).length ↦ hcov _ ((N j).get_mem i)
  refine ⟨⟨⟨_, Nat.lt_succ_of_le hj⟩, e⟩, ?_⟩
  exact (List.ofFn_get (N j)).symm.trans (congrArg List.ofFn (funext he))

/-- A finite family of pools gives fixed sums on one common subsequence, retaining
all occurrences of each summand. -/
theorem simultaneous {ν : Type*} [Finite ν] {N : ∀ j, ν → Comb (L j)}
    (P : ∀ a, TermPool (fun j ↦ N j a)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ a, Nonempty (FixedSum (L := fun j ↦ L (f j)) (fun j ↦ N (f j) a)) := by
  obtain ⟨f, hf, w, hw⟩ := simultaneous_subsequence (σ := fun a ↦ (P a).Word)
    (fun a ↦ (P a).exists_word)
  refine ⟨f, hf, fun a ↦ ⟨?_⟩⟩
  exact {
    size := (w a).1.val
    coeff i := (P a).coeff ((w a).2 i)
    term i j := (P a).term ((w a).2 i) (f j)
    ports i := (P a).ports ((w a).2 i)
    fixed i := ((P a).fixed ((w a).2 i)).subseq hf
    terms := Eventually.of_forall fun j ↦ List.Perm.of_eq (hw j a) }

end TermPool
end StatMech.Tiles.PlaneTrace
