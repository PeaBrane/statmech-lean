module

public import StatMech.Percolation.OneAttempt
public import StatMech.Percolation.PathMoment
public import StatMech.Percolation.WalkCollision
import Mathlib.Tactic.Linarith

/-! Large physical clusters from a finite oriented box. The ambient network
may be periodic. Only the embedded box needs the positive coordinate edges,
and the site parameters outside it are unrestricted. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace StatMech.Network

variable {T E : Type*} (G : Network T E)

def clusterSize [Fintype T] (A : Finset E) (o : T) : ℕ :=
  (univ.filter fun x => G.Linked A o x).card

def orientedBox (d n : ℕ) : Set (Fin d → ℤ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ (n : ℤ)}

def unitStep {d : ℕ} (i : Fin d) (j : Fin d) : ℤ := if i = j then 1 else 0

/-- Every positive coordinate step in the image of a finite box is present,
in either orientation. Other edges are allowed. -/
def HasBoxEdges {d : ℕ} (n : ℕ) (π : (Fin d → ℤ) → T) : Prop :=
  ∀ x ∈ orientedBox d n, ∀ i : Fin d, x + unitStep i ∈ orientedBox d n →
    ∃ e, (G.src e = π x ∧ G.dst e = π (x + unitStep i)) ∨
         (G.dst e = π x ∧ G.src e = π (x + unitStep i))

namespace Oriented
open PathMoment WalkCollision

variable {d m n : ℕ} (emb : Dir m ↪ Fin d)

private theorem geometry (u : Fin n → Dir m) (k : ℕ) (hk : k ≤ n) :
    (∑ i, pos (WalkCollision.step emb) u k i) = (k : ℤ) ∧
      ∀ i, 0 ≤ pos (WalkCollision.step emb) u k i ∧ pos (WalkCollision.step emb) u k i ≤ (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h, h'⟩ := ih (by omega)
    rw [pos_succ _ _ hk]
    constructor
    · simp [Pi.add_apply, sum_add_distrib, h, WalkCollision.step]
    intro i
    obtain ⟨hl, hr⟩ := h' i
    simp only [Pi.add_apply, WalkCollision.step]
    split <;> omega

private theorem pos_mem (u : Fin n → Dir m) {k : ℕ} (hk : k ≤ n) :
    pos (WalkCollision.step emb) u k ∈ orientedBox d n := by
  intro i
  obtain ⟨hl, hr⟩ := (geometry emb u k hk).2 i
  exact ⟨hl, hr.trans (by exact_mod_cast hk)⟩

variable (π : (Fin d → ℤ) → T) (hinj : Set.InjOn π (orientedBox d n))

include hinj in
private theorem layers (u z : Fin n → Dir m) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : π (pos (WalkCollision.step emb) u i) = π (pos (WalkCollision.step emb) z j)) :
    i = j ∧ pos (WalkCollision.step emb) u i = pos (WalkCollision.step emb) z j := by
  have hpos := hinj (pos_mem emb u hi) (pos_mem emb z hj) h
  refine ⟨?_, hpos⟩
  have hs := (geometry emb u i hi).1
  rw [hpos, (geometry emb z j hj).1] at hs
  omega

variable [Fintype E] [Fintype T] [DecidableEq T] (o : T) (ho : π 0 = o)

include ho hinj in
private theorem occupied_large (hedge : G.HasBoxEdges n π) (u : Fin n → Dir m)
    (X : T → Bool) (hroot : X o = true)
    (hX : ∀ i < n, X (π (pos (WalkCollision.step emb) u (i + 1))) = true) :
    n < G.clusterSize (G.siteEdges X) o := by
  let v k := π (pos (WalkCollision.step emb) u k)
  have h0 : v 0 = o := by simp [v, ho]
  have hlink (k : ℕ) (hk : k ≤ n) :
      X (v k) = true ∧ G.Linked (G.siteEdges X) o (v k) := by
    induction k with
    | zero => rw [h0]; exact ⟨hroot, rfl⟩
    | succ k ih =>
      obtain ⟨hprev, hpath⟩ := ih (by omega)
      have hnext : X (v (k + 1)) = true := hX k hk
      refine ⟨hnext, Eq.trans hpath ?_⟩
      have hs : pos (WalkCollision.step emb) u (k + 1) =
          pos (WalkCollision.step emb) u k + unitStep (emb (u ⟨k, hk⟩)) := pos_succ _ _ hk
      have hmem := pos_mem emb u hk
      rw [hs] at hmem
      obtain ⟨e, he⟩ := hedge _ (pos_mem emb u (Nat.le_of_succ_le hk)) _ hmem
      rw [← hs] at he
      change (G.src e = v k ∧ G.dst e = v (k+1)) ∨
        (G.dst e = v k ∧ G.src e = v (k+1)) at he
      rcases he with ⟨hs', hd'⟩|⟨hd', hs'⟩
      · have he' : e ∈ G.siteEdges X := by simp [siteEdges, hs', hd', hprev, hnext]
        exact hs' ▸ hd' ▸ G.edge_linked _ he'
      · have he' : e ∈ G.siteEdges X := by simp [siteEdges, hs', hd', hprev, hnext]
        exact hd' ▸ hs' ▸ (G.edge_linked _ he').symm
  have hv : Set.InjOn v ↑(range (n+1)) := fun i hi j hj h =>
    (layers emb π hinj u u (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) h).1
  have hsub : (range (n+1)).image v ⊆ univ.filter (fun x => G.Linked (G.siteEdges X) o x) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (hlink k (Nat.le_of_lt_succ (mem_range.mp hk))).2⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hv, card_range] at hcard
  exact hcard

end Oriented

variable [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]
  (p : T → Set.Icc (0 : ℝ) 1) (o : T) (w : Finset E → ℝ)

/-- Transfer any site event witnessing a large cluster to the physical law. -/
theorem ClusterCoupling.large {G : Network T E} {o : T} {w : Finset E → ℝ}
    {μ : Weight (T → Bool)} (c : G.ClusterCoupling o w μ)
    (n : ℕ) (P : (T → Bool) → Prop) [DecidablePred P] {a : ℝ}
    (hs : a ≤ ∑ X, if P X then μ.prob X else 0)
    (hP : ∀ X, μ.prob X ≠ 0 → P X → n < G.clusterSize (G.siteEdges X) o) :
    (∑ A, w A) * a ≤ ∑ A, if n < G.clusterSize A o then w A else 0 := by
  let f (C : Set T) : ℝ := if n < (univ.filter fun x => x ∈ C).card then 1 else 0
  have hf : Monotone f := by
    intro C D hCD
    have hsub : (univ.filter fun x => x ∈ C) ⊆ univ.filter fun x => x ∈ D := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ x, hCD (mem_filter.mp hx).2⟩
    unfold f
    split
    next h => rw [ite_eq_left (lt_of_lt_of_le h (card_le_card hsub))]
    split <;> simp
  have hw : 0 ≤ ∑ A, w A := by
    apply sum_nonneg
    intro A _
    rw [← c.physical A]
    exact sum_nonneg fun X _ => c.nonneg A X
  refine le_trans (mul_le_mul_of_nonneg_left (hs.trans ?_) hw) ((c.compare f hf).trans_eq ?_)
  · rw [Weight.expect_prob]
    apply sum_le_sum
    intro X _
    change _ ≤ μ.prob X * (if n < G.clusterSize (G.siteEdges X) o then 1 else 0)
    by_cases hx : μ.prob X = 0
    · simp [hx]
    by_cases hpx : P X
    · simp [hpx, hP X hx hpx]
    simp only [ite_eq_right hpx]
    exact mul_nonneg (μ.prob_nonneg X) (by split <;> simp)
  · apply sum_congr rfl
    intro A _
    change w A * (if n < G.clusterSize A o then 1 else 0) = _
    split <;> simp

open Oriented PathMoment WalkCollision in
/-- With 16m active coordinate directions, a site parameter of at least 1/(4m)
gives probability at least one half of a cluster with more than n vertices.
The bound is uniform over all finite boxes embedded as above. -/
theorem oneAttempt_large_eighth (hc : Nonempty (G.OneAttemptCoupling p o w))
    (d n : ℕ) (π : (Fin d → ℤ) → T) (p₀ : ℝ)
    (hd : 16 ≤ d) (hp : 0 < p₀) (hp' : p₀ ≤ 1)
    (hbound : 2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ p₀)
    (ho : π 0 = o) (hinj : Set.InjOn π (orientedBox d n)) (hedge : G.HasBoxEdges n π)
    (hparam : ∀ x ∈ orientedBox d n, x ≠ 0 → (p (π x)).val = p₀) :
    (∑ A, w A) * (1/2) ≤ ∑ A, if n < G.clusterSize A o then w A else 0 := by
  let m := d / 16
  have hm : 0 < m := by unfold m; omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨emb⟩ := exists_embedding (d := d) (m := m) (by unfold m; omega)
  let s := WalkCollision.step emb
  have hmeet : (∑ k ∈ range n, PathMoment.meet s (k+1)) ≤ p₀ / 2 := by
    refine (sum_meet_le_eighth emb hm n).trans ?_
    change 2 / (8 * (m : ℝ)) ≤ p₀ at hbound
    rw [div_eq_mul_inv] at hbound
    rw [div_eq_mul_inv]
    linarith
  have hsite (u z : Fin n → Dir m) (i j : ℕ) (hi : i < n) (hj : j < n)
      (he : π (pos s u (i+1)) = π (pos s z (j+1))) :
      i = j ∧ pos s u (i+1) = pos s z (j+1) := by
    obtain ⟨h, h'⟩ := layers emb π hinj u z hi hj he
    exact ⟨Nat.succ.inj h, h'⟩
  let q (x : T) : Set.Icc (0 : ℝ) 1 := if x = o then ⟨1, zero_le_one, le_rfl⟩ else p x
  have hq (u : Fin n → Dir m) (i : ℕ) (hi : i < n) :
      (q (π (pos s u (i+1)))).val = p₀ := by
    have hx : π (pos s u (i+1)) ≠ o := by
      intro h
      have he : π (pos s u (i+1)) = π (pos s u 0) := by simp [ho, h]
      have h0 := (layers emb π hinj u u hi (Nat.zero_le n) he).1
      exact Nat.succ_ne_zero i h0
    unfold q
    rw [ite_eq_right hx]
    exact hparam _ (pos_mem emb u hi) (fun h => hx ((congrArg π h).trans ho))
  have hs := survival s n p₀ hp hp' hmeet π q hsite hq
  apply hc.some.large n _ hs
  rintro X hX ⟨u, hu⟩
  exact occupied_large G emb π hinj o ho hedge u X (rootedSites_support p o hX).1 hu

/-- Simpler sufficient threshold using only the coarse collision bound. -/
theorem oneAttempt_large (hc : Nonempty (G.OneAttemptCoupling p o w))
    (d n : ℕ) (π : (Fin d → ℤ) → T) (p₀ : ℝ)
    (hd : 16 ≤ d) (hp : 0 < p₀) (hp' : p₀ ≤ 1)
    (hbound : 2 / ((d / 16 : ℕ) : ℝ) ≤ p₀)
    (ho : π 0 = o) (hinj : Set.InjOn π (orientedBox d n)) (hedge : G.HasBoxEdges n π)
    (hparam : ∀ x ∈ orientedBox d n, x ≠ 0 → (p (π x)).val = p₀) :
    (∑ A, w A) * (1/2) ≤ ∑ A, if n < G.clusterSize A o then w A else 0 := by
  have hm : 0 < (d / 16 : ℕ) := by omega
  have hpos : 0 < ((d / 16 : ℕ) : ℝ) := by exact_mod_cast hm
  refine G.oneAttempt_large_eighth p o w hc d n π p₀ hd hp hp' ?_ ho hinj hedge hparam
  exact (div_le_div_of_nonneg_left (by positivity) hpos (by linarith)).trans hbound

end StatMech.Network
