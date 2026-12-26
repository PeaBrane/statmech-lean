module

public import StatMech.FK.Tiles.PoolHistory
public import StatMech.FK.Tiles.PoolChoices
public import StatMech.FK.Tiles.PoolSubsequence

/-!
# One sequence of periods for every norm diagram

At a fixed mesh, an address records a history of axis and diagonal cuts.
The signed integer at each cut can depend on the period. First freeze those
integers together, then freeze the lists of terms at all nodes. Repeated
terms keep their multiplicities. We only use a subsequence of periods.
-/

@[expose] public section
noncomputable section
open Filter
namespace StatMech.Tiles.PlaneTrace
open Diagram

variable {J ν : Type*} {L : ℕ → ℕ} {coord : ℕ → J → ℤ}

/-- A path specifies its seam by index, independently of the period.
The two children can use the same index. The accounting tags are arbitrary. -/
inductive Along (coord : ℕ → J → ℤ) (p : ∀ j, BoxFrame (L j)) : (∀ j, BoxFrame (L j)) → Prop
  | root : Along coord p p
  | axis {q : ∀ j, BoxFrame (L j)} (h : Along coord p q) (a low : Bool) (i : J) (right : Bool) :
    Along coord p (fun j ↦ (q j).child (a, Seam.key (L j) low (coord j i)) right)
  | band {q : ∀ j, BoxFrame (L j)} (h : Along coord p q) (i : J) (s : Bool) (tags : ∀ j, List (FeatureLog (L j))) :
    Along coord p (fun j ↦ (q j).bandSide (coord j i) s (tags j))

variable {p q : ∀ j, BoxFrame (L j)} {N : ∀ j, Comb (L j)}

/-- Freezing all coordinates fixes the history even when the surviving boxes change. -/
theorem Along.freeze (h : Along coord p q) {f : ℕ → ℕ} {c : J → ℤ}
    (hf : ∀ j i, coord (f j) i = c i) :
    Drawn (L := fun j ↦ L (f j)) (fun j ↦ p (f j)) (fun j ↦ q (f j)) := by
  induction h with
  | root => exact .root
  | axis _ a low i right ih =>
    simp only [hf]
    exact ih.axis a low (c i) right
  | band _ i s tags ih =>
    simp only [hf]
    exact ih.band (c i) s (fun j ↦ tags (f j))

/-- A node need only agree with the list of terms up to order on a tail.
An empty combination can be used for an unused node. -/
def Presented (coord : ℕ → J → ℤ) (p : ∀ j, BoxFrame (L j)) (N : ∀ j, Comb (L j)) : Prop :=
  (∀ᶠ j in atTop, N j = []) ∨ ∃ q, Along coord p q ∧ ∀ᶠ j in atTop, (N j).Perm (q j).terms

theorem Presented.freeze (h : Presented coord p N) {f : ℕ → ℕ} {c : J → ℤ}
    (hf : StrictMono f) (he : ∀ j i, coord (f j) i = c i) :
    OnTree (L := fun j ↦ L (f j)) (fun j ↦ p (f j)) (fun j ↦ N (f j)) := by
  rcases h with h | ⟨q, draw, perm⟩
  · exact .inl (hf.tendsto_atTop.eventually h)
  exact .inr ⟨_, draw.freeze he, hf.tendsto_atTop.eventually perm⟩

variable [Finite J] [Finite ν] {seq : ℕ → TorusStencil} {R : Routes} {U : Finset Port}
  {n : ℕ} {ε lam : ℝ} {B : FeatureCosts}
  {T V : ∀ j, Flag (seq j).M → ℝ} {D : ∀ j, ν → Comb (seq j).M}

/-- A single strictly increasing sequence suffices for the eight-term root,
the axis products and every diagonal descendant in a finite graph. -/
theorem Routes.Projects.tree_sums (h : R.Projects seq) (hn : 0 < n)
    (hg : Tendsto (fun j ↦ ((seq j).M : ℕ)) atTop atTop)
    (he : ∀ j, Even ((seq j).M : ℕ)) (hd : FixedData (fun j ↦ (seq j).D) U)
    (x : J → ℝ) (round : ∃ᶠ j in atTop, ∀ i, |(coord j i : ℝ) / n - x i| ≤ ε)
    (tree : ∀ a, Presented coord
      (fun j ↦ (seq j).initial lam (B.G lam n) (T j) (V j)) (fun j ↦ D j a)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∃ c : J → ℤ, (∀ j i, coord (f j) i = c i) ∧ ∀ i, |(c i : ℝ) / n - x i| ≤ ε) ∧
      ∀ a, Nonempty (FixedSum (L := fun j ↦ ((seq (f j)).M : ℕ)) (fun j ↦ D (f j) a)) := by
  obtain ⟨f, hf, c, hc, close⟩ := exists_fixed_seams hn x round
  have proj : R.Projects (fun j ↦ seq (f j)) := hf.tendsto_atTop.eventually h
  have grows := hg.comp hf.tendsto_atTop
  let root := proj.fixedRoot grows (hd.subseq hf) lam B n (fun j ↦ T (f j)) (fun j ↦ V (f j))
  have pools (a : ν) : Nonempty (TermPool (L := fun j ↦ ((seq (f j)).M : ℕ))
      (fun j ↦ D (f j) a)) :=
    ((tree a).freeze hf hc).pool grows (fun j ↦ he (f j))
      (fun j ↦ (seq (f j)).initial_unitDefault lam (B.G lam n) (T (f j)) (V (f j))) root.pool
  obtain ⟨g, hmono, fixed⟩ := TermPool.simultaneous (N := fun j ↦ D (f j))
    (fun a ↦ (pools a).some)
  obtain ⟨strict, same⟩ := fixed_seams_comp hf hc hmono
  exact ⟨f ∘ g, strict, ⟨c, same, close⟩, fixed⟩

end StatMech.Tiles.PlaneTrace
