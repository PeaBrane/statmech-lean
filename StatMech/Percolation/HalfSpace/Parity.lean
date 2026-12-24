module

public import StatMech.CMR.Coalescence.Label
public import StatMech.Percolation.HalfSpace.Uniqueness
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# A path in the half-plane separates its interior from infinity

In the half-plane `ℤ × ℕ`, let a path of colour `a` join two bottom sites, and let `v` be a bottom
site between them that has another colour. For a site `q` off the path count the steps of the path
that cross the vertical half-line from `q + (1/2, 1/2)` upwards. The parity of this number is the
same for any two neighbours off the path, it is odd at `v`, and it is even far away. So the cluster
of `v` is finite.
-/

@[expose] public section
noncomputable section
open SimpleGraph StatMech.CMR.BK

namespace StatMech.HalfSpace

/-- An edge of the half-plane in coordinates. -/
theorem adj_one {x y : Site 1} (h : (lattice 1).Adj x y) :
    (x.2 = y.2 ∧ (y.1 0 = x.1 0 + 1 ∨ x.1 0 = y.1 0 + 1)) ∨
      (x.1 0 = y.1 0 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) := by
  rcases h with ⟨h, hs⟩ | ⟨h, hs⟩
  · refine .inl ⟨h, ?_⟩
    rw [Fin.sum_univ_one] at hs
    rcases abs_eq (zero_le_one' ℤ) |>.mp hs with hs | hs <;> omega
  · exact .inr ⟨congrFun h 0, hs⟩

theorem ext_one {x y : Site 1} (h₁ : x.1 0 = y.1 0) (h₂ : x.2 = y.2) : x = y :=
  Prod.ext (funext fun i ↦ by rwa [Subsingleton.elim i 0]) h₂

/-- The sum of `g u + g v` over the steps `u, v` of a walk is the sum of `g` at its two ends,
modulo two. -/
theorem sum_darts {V : Type*} {G : SimpleGraph V} {f : V → V → ZMod 2} {g : V → ZMod 2}
    (h : ∀ u v, G.Adj u v → f u v = g u + g v) {s t : V} (p : G.Walk s t) :
    (p.darts.map fun d ↦ f d.fst d.snd).sum = g s + g t := by
  induction p with
  | nil => simp [CharTwo.add_self_eq_zero]
  | @cons u v w hadj p ih =>
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, ih, h _ _ hadj]
    linear_combination CharTwo.add_self_eq_zero (g v)

/-- The step from `u` to `v` crosses the half-line from `q + (1/2, 1/2)` upwards. -/
def Crosses (q u v : Site 1) : Prop :=
  q.2 < u.2 ∧ ((u.1 0 = q.1 0 ∧ v.1 0 = q.1 0 + 1) ∨ (v.1 0 = q.1 0 ∧ u.1 0 = q.1 0 + 1))

open scoped Classical in
/-- The parity of the number of steps of the walk `p` that cross the half-line at `q`. -/
def parity {G : SimpleGraph (Site 1)} {s t : Site 1} (p : G.Walk s t) (q : Site 1) : ZMod 2 :=
  (p.darts.map fun d ↦ if Crosses q d.fst d.snd then 1 else 0).sum

variable {G : SimpleGraph (Site 1)} {s t q q' : Site 1}

/-- The parity does not change along a vertical edge off the walk. -/
theorem parity_up (hG : G ≤ lattice 1) (hq : ∀ u v, G.Adj u v → u ≠ q')
    (h₁ : q'.1 0 = q.1 0) (h₂ : q'.2 = q.2 + 1) (p : G.Walk s t) : parity p q = parity p q' := by
  classical
  unfold parity
  congr 1
  refine List.map_congr_left fun d _ ↦ ?_
  have hu := hq _ _ d.adj
  have hv := hq _ _ d.adj.symm
  have hd := adj_one (hG d.adj)
  have hu' : ¬ (d.fst.1 0 = q'.1 0 ∧ d.fst.2 = q'.2) := fun h ↦ hu (ext_one h.1 h.2)
  have hv' : ¬ (d.snd.1 0 = q'.1 0 ∧ d.snd.2 = q'.2) := fun h ↦ hv (ext_one h.1 h.2)
  refine if_congr ?_ rfl rfl
  unfold Crosses
  omega

/-- The parity does not change along a horizontal edge off the walk, if the walk starts and ends in
the bottom row. -/
theorem parity_right (hG : G ≤ lattice 1) (hq : ∀ u v, G.Adj u v → u ≠ q')
    (h₁ : q'.1 0 = q.1 0 + 1) (h₂ : q'.2 = q.2) (hs : s.2 = 0) (ht : t.2 = 0) (p : G.Walk s t) :
    parity p q = parity p q' := by
  classical
  let g : Site 1 → ZMod 2 := fun x ↦ if x.1 0 = q'.1 0 ∧ q'.2 < x.2 then 1 else 0
  have hsum : parity p q + parity p q' = g s + g t := by
    unfold parity
    rw [← List.sum_map_add]
    refine sum_darts (f := fun u v ↦ (if Crosses q u v then 1 else 0) +
      if Crosses q' u v then 1 else 0) (fun u v huv ↦ ?_) p
    have hd := adj_one (hG huv)
    have hu : ¬ (u.1 0 = q'.1 0 ∧ u.2 = q'.2) := fun h ↦ hq _ _ huv (ext_one h.1 h.2)
    have hv : ¬ (v.1 0 = q'.1 0 ∧ v.2 = q'.2) := fun h ↦ hq _ _ huv.symm (ext_one h.1 h.2)
    simp only [g]
    split_ifs <;> first
      | (simp only [add_zero, zero_add, CharTwo.add_self_eq_zero]; done)
      | (exfalso; simp only [Crosses] at *; omega)
  have h₀ (x : Site 1) (hx : x.2 = 0) : g x = 0 := ite_eq_right (by omega)
  rw [h₀ s hs, h₀ t ht, add_zero] at hsum
  exact CharTwo.add_eq_zero.mp hsum

/-- The parity is odd at a bottom site between the two ends. -/
theorem parity_between (hG : G ≤ lattice 1) (hq : ∀ u v, G.Adj u v → u ≠ q) (h₀ : q.2 = 0)
    (hs : s.1 0 ≤ q.1 0) (ht : q.1 0 < t.1 0) (p : G.Walk s t) : parity p q = 1 := by
  classical
  let g : Site 1 → ZMod 2 := fun x ↦ if q.1 0 < x.1 0 then 1 else 0
  have hsum : parity p q = g s + g t := by
    refine sum_darts (f := fun u v ↦ if Crosses q u v then 1 else 0) (fun u v huv ↦ ?_) p
    have hd := adj_one (hG huv)
    have hu : ¬ (u.1 0 = q.1 0 ∧ u.2 = q.2) := fun h ↦ hq _ _ huv (ext_one h.1 h.2)
    have hv : ¬ (v.1 0 = q.1 0 ∧ v.2 = q.2) := fun h ↦ hq _ _ huv.symm (ext_one h.1 h.2)
    simp only [g]
    split_ifs <;> first
      | (simp only [add_zero, zero_add, CharTwo.add_self_eq_zero]; done)
      | (exfalso; simp only [Crosses] at *; omega)
  rw [hsum, show g s = 0 from ite_eq_right (by omega), show g t = 1 from ite_eq_left ht, zero_add]

/-- The parity is even outside a box that contains the walk. -/
theorem parity_far {M : ℕ} (p : G.Walk s t) (hM : ∀ x ∈ p.support, |x.1 0| ≤ M ∧ x.2 ≤ M)
    (hq : ¬ (|q.1 0| ≤ M ∧ q.2 ≤ M)) : parity p q = 0 := by
  classical
  refine List.sum_eq_zero fun z hz ↦ ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
  refine ite_eq_right fun hc ↦ ?_
  obtain ⟨h₁, h₂⟩ := hM _ (p.dart_fst_mem_support_of_mem_darts hd)
  obtain ⟨h₃, h₄⟩ := hM _ (p.dart_snd_mem_support_of_mem_darts hd)
  unfold Crosses at hc
  rw [abs_le] at h₁ h₃ hq
  omega

variable {K : Type*} {c : Site 1 → K} {a b : K}

/-- A site in an infinite cluster of the colour `a` has this colour. -/
theorem colour_eq {V : Type*} {H : SimpleGraph V} {c : V → K} {x : V}
    (h : InfiniteAt (colourGraph H c a) x) : c x = a := by
  obtain ⟨y, hy, hne⟩ := h.exists_notMem_finite (Set.finite_singleton x)
  obtain ⟨u, v, -, rfl, -, huv⟩ :=
    exists_exit (show (colourGraph H c a).Reachable x y from hy) (A := {x}) rfl hne
  exact huv.2.1

/-- **Separation.** Two bottom sites that are joined by the colour `a` enclose every bottom site
between them: its cluster of another colour is finite. -/
theorem not_infiniteAt_between (hab : a ≠ b) {v : Site 1} (hs : s.2 = 0) (ht : t.2 = 0)
    (hv : v.2 = 0) (hsv : s.1 0 ≤ v.1 0) (hvt : v.1 0 < t.1 0)
    (hst : (colourGraph (lattice 1) c a).Reachable s t) :
    ¬ InfiniteAt (colourGraph (lattice 1) c b) v := by
  classical
  intro hinf
  obtain ⟨p⟩ := hst
  have hG := colourGraph_le (lattice 1) c a
  have off {q : Site 1} (hq : c q = b) (u w) (h : (colourGraph (lattice 1) c a).Adj u w) :
      u ≠ q := by
    rintro rfl
    exact hab (h.2.1.symm.trans hq)
  -- the parity is constant on the cluster of `v`
  have hconst (q) (hq : (colourGraph (lattice 1) c b).Reachable v q) : parity p q = 1 := by
    rw [reachable_iff_reflTransGen] at hq
    induction hq with
    | refl => exact parity_between hG (off (colour_eq hinf)) hv hsv hvt p
    | @tail x y _ hxy ih =>
      rw [← ih]
      rcases adj_one hxy.1 with ⟨h₂, h₁ | h₁⟩ | ⟨h₁, h₂ | h₂⟩
      · exact (parity_right hG (off hxy.2.2) h₁ h₂.symm hs ht p).symm
      · exact parity_right hG (off hxy.2.1) h₁ h₂ hs ht p
      · exact parity_up hG (off hxy.2.1) h₁ h₂ p
      · exact (parity_up hG (off hxy.2.2) h₁.symm h₂ p).symm
  -- the cluster leaves every box
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ p.support, |x.1 0| ≤ M ∧ x.2 ≤ M := by
    refine ⟨p.support.toFinset.sup fun x ↦ max (x.1 0).natAbs x.2, fun x hx ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp (Finset.le_sup
      (f := fun x : Site 1 ↦ max (x.1 0).natAbs x.2) (List.mem_toFinset.mpr hx))
    refine ⟨?_, h₂⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h₁
  obtain ⟨q, hq, hqM⟩ := hinf.exists_notMem_finite
    (((box 1 (-M) (M + 1)).finite_toSet.prod (Set.finite_Iic M)))
  have hfar := parity_far p hM (q := q) fun h ↦ hqM ⟨Finset.mem_coe.mpr (mem_box.mpr fun i ↦ by
    rw [Subsingleton.elim i 0]
    have := abs_le.mp h.1
    omega), h.2⟩
  exact zero_ne_one (hfar.symm.trans (hconst q hq))

end StatMech.HalfSpace
