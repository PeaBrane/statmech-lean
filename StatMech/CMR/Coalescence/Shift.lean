module

public import StatMech.CMR.Coalescence.Measurable
public import StatMech.Percolation.InvariantTail.Local

/-! Move finite observations out of a fixed box. This uses the labelled
graph coordinates only and allows extra randomness in the sample space. -/
@[expose] public section
noncomputable section
open Finset SimpleGraph MeasureTheory
namespace StatMech.CMR.BK
open InvariantTail

variable {Ω V : Type*} {q : Ω → V → Bool} {b : Ω → SimpleGraph V}

theorem exists_windows (V : Type*) [Countable V] :
    ∃ K : ℕ → Finset V, Monotone K ∧ ∀ B : Finset V, ∃ n, B ⊆ K n := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset V)
  refine ⟨fun n => (range (n + 1)).biUnion f, ?_, ?_⟩
  · intro n m h x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i, range_mono (Nat.succ_le_succ h) hi, hx⟩
  · intro B
    obtain ⟨n, rfl⟩ := hf B
    exact ⟨n, fun _ hx => mem_biUnion.mpr ⟨n, mem_range.mpr (Nat.lt_succ_self n), hx⟩⟩

theorem colour_window (q : Ω → V → Bool) (b : Ω → SimpleGraph V)
    (s : Bool) {x y : V} {K : Finset V} (hx : x ∈ K) (hy : y ∈ K) :
    MeasurableSet[window q b K] {ω | (colourGraph (b ω) (q ω) s).Adj x y} := by
  refine ⟨fun q b => (colourGraph b q s).Adj x y, ?_, rfl⟩
  intro u g v h hu hg
  exact (hg x hx y hy).and ((iff_of_eq (congrArg (· = s) (hu x hx))).and
    (iff_of_eq (congrArg (· = s) (hu y hy))))

variable {K : ℕ → Finset V}

theorem colour_local (q : Ω → V → Bool) (b : Ω → SimpleGraph V)
    (hK : ∀ A : Finset V, ∃ i, A ⊆ K i) (s : Bool) (x y : V) :
    MeasurableSet[⨆ i, window q b (K i)] {ω | (colourGraph (b ω) (q ω) s).Adj x y} := by
  classical
  obtain ⟨i, hi⟩ := hK {x, y}
  exact le_iSup (fun n => window q b (K n)) i _
    (colour_window q b s (hi (by simp)) (hi (by simp)))

theorem colour_exterior [DecidableEq V] (q : Ω → V → Bool) (b : Ω → SimpleGraph V)
    (hK : ∀ A : Finset V, ∃ i, A ⊆ K i) (s : Bool) {B : Finset V}
    (x y : V) (hx : x ∉ B) (hy : y ∉ B) :
    MeasurableSet[⨆ i, window q b (K i \ B)] {ω | (colourGraph (b ω) (q ω) s).Adj x y} := by
  obtain ⟨i, hi⟩ := hK {x, y}
  exact le_iSup (fun n => window q b (K n \ B)) i _ (colour_window q b s
    (mem_sdiff.mpr ⟨hi (by simp), hx⟩) (mem_sdiff.mpr ⟨hi (by simp), hy⟩))

variable [AddGroup V] {τ : V → Ω → Ω}
  (htq : ∀ t ω x, q (τ t ω) x = q ω (x + t))
  (htb : ∀ t ω x y, (b (τ t ω)).Adj x y ↔ (b ω).Adj (x + t) (y + t))

include htq htb in
theorem colour_shift (s : Bool) (t : V) (ω : Ω) (x y : V) :
    (colourGraph (b (τ t ω)) (q (τ t ω)) s).Adj x y ↔
      (colourGraph (b ω) (q ω) s).Adj (x + t) (y + t) := by
  simp only [colourGraph, htq, htb]

include htq htb in
theorem shift_window {t : V} {A D : Finset V} (h : ∀ x ∈ A, x + t ∈ D) :
    @Measurable Ω Ω (window q b D) (window q b A) (τ t) := by
  rintro _ ⟨P, hP, rfl⟩
  refine ⟨fun u g => P (fun x => u (x + t)) (g.comap (· + t)), ?_, ?_⟩
  · intro u g v f hu hg
    exact hP _ _ _ _ (fun x hx => hu _ (h x hx)) (fun x hx y hy => hg _ (h x hx) _ (h y hy))
  · ext ω
    exact hP _ _ _ _ (fun x _ => htq t ω x) (fun x _ y _ => htb t ω x y)

include htq htb in
theorem shift_outside [Infinite V] [DecidableEq V] (hK : ∀ A : Finset V, ∃ i, A ⊆ K i)
    (B A : Finset V) :
    ∃ t, @Measurable Ω Ω (⨆ i, window q b (K i \ B)) (window q b A) (τ t) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (A.biUnion fun x => B.image (-x + ·))
  obtain ⟨i, hi⟩ := hK (A.image (· + t))
  have h (x : V) (hx : x ∈ A) : x + t ∈ K i \ B := by
    refine mem_sdiff.mpr ⟨hi (mem_image_of_mem _ hx), fun hm => ht ?_⟩
    exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨x + t, hm, neg_add_cancel_left x t⟩⟩
  exact ⟨t, fun _ hs => le_iSup (fun n => window q b (K n \ B)) i _
    (shift_window htq htb h hs)⟩

end StatMech.CMR.BK
