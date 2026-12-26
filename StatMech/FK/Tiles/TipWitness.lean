module

public import StatMech.FK.Tiles.MirrorCounts
public import StatMech.FK.Tiles.TagTransport
import Mathlib.Tactic.FinCases

/-!
# Tip and fragment costs under reflection

Index a cost by the last wall flag of a bank. Its site can be either flag of the next
edge, which lies in the gap. A reflection reverses the order on the bank, so the new
index is opposite the image of the old index. This works for an original fragment
cost even when the new index is no longer the end selected by `fragmentEnds`.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D E : Diagram M} {f : Flag M} {x : FeatureLog M}

/-- The cost at a tip, or the cost of the fragment ending there, on either bank of the
first gap edge. The cost belongs to the original feature and need not identify it. -/
structure TipWitness (D : Diagram M) (f : Flag M) (x : FeatureLog M) : Prop where
  tip : f ∈ D.tipEnds
  site : x.site = along f 1 ∨ x.site = opp (along f 1)

/-- A straight run of `n + 1` wall edges, bounded by gaps on both ends and shorter than
one period of the torus. The final flag on the chosen bank is `f`. -/
structure TipRun (D : Diagram M) (f : Flag M) (n : ℕ) : Prop where
  short : n + 1 < M
  front : D.wall (along f 1) = false
  solid : ∀ i : ℕ, i ≤ n → D.wall (along f (-i)) = true
  back : D.wall (along f (-(n : ℤ) - 1)) = false

namespace TipWitness

theorem wall (h : D.TipWitness f x) : D.wall f = true := (mem_filter.mp h.tip).2.1

theorem gap (h : D.TipWitness f x) : D.wall (along f 1) = false := (mem_filter.mp h.tip).2.2

theorem offWall (h : D.TipWitness f x) (ho : ∀ g, D.wall (opp g) = D.wall g) :
    D.wall x.site = false := by
  rcases h.site with e | e
  · rw [e, h.gap]
  · rw [e, ho, h.gap]

/-- The first gap edge reappears after moving backwards by `M - 1`. Hence every
witness has a finite, nonwinding fragment, without a hypothesis on other walls. -/
theorem nonwinding (h : D.TipWitness f x) : ∃ n, D.TipRun f n := by
  have hm := NeZero.pos M
  have period : along f (-((M - 1 : ℕ) : ℤ)) = along f 1 := by
    rw [Nat.cast_sub hm]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [along, move]
  have hex : ∃ i : ℕ, D.wall (along f (-i)) = false := ⟨M - 1, by rw [period, h.gap]⟩
  have bound := Nat.find_min' hex (show D.wall (along f (-((M - 1 : ℕ) : ℤ))) = false by
    rw [period, h.gap])
  have hg := Nat.find_spec hex
  have solid (j : ℕ) (hj : j < Nat.find hex) : D.wall (along f (-j)) = true := by
    simpa using Nat.find_min hex hj
  cases e : Nat.find hex with
  | zero => simp [e, along_zero, h.wall] at hg
  | succ n =>
    refine ⟨n, by omega, h.gap, fun i hi ↦ solid i (by omega), ?_⟩
    simpa [e, sub_eq_add_neg, add_comm] using hg

/-- Exactly one end of this run is used to assign the original fragment cost. -/
theorem otherEnd (h : D.TipWitness f x) (ho : ∀ g, D.wall (opp g) = D.wall g)
    {n : ℕ} (p : D.TipRun f n) :
    opp (along f (-n)) ∈ D.tipEnds ∧
    (f ∈ D.fragmentEnds ↔ opp (along f (-n)) ∉ D.fragmentEnds) := by
  have ht : opp (along f (-n)) ∈ D.tipEnds := by
    simp only [tipEnds, mem_filter, mem_univ, along_opp_along, ho, p.back,
      p.solid n le_rfl, and_self]
  refine ⟨ht, ?_⟩
  simp only [fragmentEnds, mem_filter, h.tip, ht, true_and]
  exact (by decide : ∀ d : Fin 4, d.val < 2 ↔ ¬(d + 2).val < 2) f.2

/-- Every tip tag and every original fragment tag occurs in the current root list. -/
theorem featureLogs (G : ℝ → ℝ) (T F : Flag M → ℝ) (hf : f ∈ D.tipEnds) :
    (⟨along f 1, T f⟩ ∈ D.featureLogs G T F ∧ D.TipWitness f ⟨along f 1, T f⟩) ∧
    (f ∈ D.fragmentEnds →
      ⟨along f 1, F f⟩ ∈ D.featureLogs G T F ∧ D.TipWitness f ⟨along f 1, F f⟩) := by
  refine ⟨⟨?_, hf, Or.inl rfl⟩, fun hg ↦ ⟨?_, hf, Or.inl rfl⟩⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨f, mem_toList.mpr hf, rfl⟩))))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨f, mem_toList.mpr hg, rfl⟩))

/-- Repeated changes of bank never move the site farther than one tile from its tip. -/
theorem near (h : D.TipWitness f x) {R : ℕ} (hR : 1 ≤ R) : Near R f.1 x.site.1 := by
  rcases h.site with e | e
  · rw [e]
    exact near_along f (by rw [abs_one]; omega)
  rw [e, opp_along_eq_lift]
  conv_lhs => rw [← lift_zero f]
  exact near_place (f := f) (A := (0, 0)) (A' := (1, -1)) (by simp; omega) (by simp; omega)

/-- A clear cut puts either allowed site in the same half as the end of the bank. -/
theorem half (h : D.TipWitness f x) {r : ℕ} {axis : Bool} {k : ZMod M}
    (hc : D.Clear r axis k) : Half axis k x.site.1 ↔ Half axis k f.1 := by
  refine half_iff_of_near (R := 4 * r + 1) (fun g hg hn ↦ ?_) (h.near (by omega))
  have hw := (hc.flag f g hg hn).1
  rw [h.wall] at hw
  contradiction

/-- The retained end needs only its last wall edge and its first gap edge. -/
theorem retained (h : D.TipWitness f x) (hw : E.wall f = D.wall f)
    (hg : E.wall (along f 1) = D.wall (along f 1)) : E.TipWitness f x :=
  ⟨mem_filter.mpr ⟨mem_univ _, hw.trans h.wall, hg.trans h.gap⟩, h.site⟩

end TipWitness

/-- Reflection commutes with swapping the banks and reverses longitudinal distance. -/
structure BankReflection (m : Flag M → Flag M) : Prop where
  swap : ∀ f, m (opp f) = opp (m f)
  reverse : ∀ f i, m (along f i) = along (m f) (-i)

variable {m : Flag M → Flag M} {k : ZMod M}

omit [NeZero M] in
theorem BankReflection.axis (axis : Bool) (k : ZMod M) : BankReflection (mirror axis k) :=
  ⟨mirror_opp axis k, mirror_along axis k⟩

omit [NeZero M] in
theorem BankReflection.diagonal (k : ZMod M) : BankReflection (diagFlag k) := by
  constructor
  · rintro ⟨⟨a, b⟩, d⟩
    fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [diagFlag, diagCorner, opp, move, dir] <;> ring
  · rintro ⟨⟨a, b⟩, d⟩ i
    fin_cases d <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [diagFlag, diagCorner, along, move, dir] <;> ring

omit [NeZero M] in
/-- Changing banks restores the orientation along the reflected fragment. -/
theorem BankReflection.along_opp (hm : BankReflection m) (f : Flag M) (i : ℤ) :
    along (opp (m f)) i = opp (m (along f i)) := by
  rw [hm.reverse]
  simpa [along_zero] using along_opp_along (m f) 0 i

omit [NeZero M] in
/-- Copying the whole run and its two gaps preserves its length in both copies. -/
theorem TipRun.copies {n : ℕ} (p : D.TipRun f n) (hm : BankReflection m)
    (ho : ∀ g, E.wall (opp g) = E.wall g)
    (hw : ∀ i : ℤ, -(n : ℤ) - 1 ≤ i → i ≤ 1 →
      E.wall (along f i) = D.wall (along f i) ∧ E.wall (m (along f i)) = D.wall (along f i)) :
    E.TipRun f n ∧ E.TipRun (opp (m f)) n := by
  have front := hw 1 (by omega) le_rfl
  have back := hw _ le_rfl (by omega)
  refine ⟨⟨p.short, front.1.trans p.front, ?_, back.1.trans p.back⟩,
    ⟨p.short, ?_, ?_, ?_⟩⟩
  · exact fun i hi ↦ (hw (-i) (by omega) (by omega)).1.trans (p.solid i hi)
  · rw [hm.along_opp, ho, front.2, p.front]
  · intro i hi
    rw [hm.along_opp, ho, (hw (-i) (by omega) (by omega)).2, p.solid i hi]
  · rw [hm.along_opp, ho, back.2, p.back]

omit [NeZero M] in
/-- The entire run, including the first vacant edge at each end, stays in one half. -/
theorem TipRun.half {n r : ℕ} {a : Bool} (p : D.TipRun f n) (hc : D.Clear r a k)
    (i : ℤ) (hi : -(n : ℤ) - 1 ≤ i) (hi' : i ≤ 1) :
    Half a k (along f i).1 ↔ Half a k f.1 := by
  have step (j : ℕ) (hj : j ≤ n) (d : ℤ) (hd : |d| ≤ 1) :
      Half a k (along f (-(j : ℤ) + d)).1 ↔ Half a k (along f (-j)).1 := by
    rw [← along_add]
    refine half_iff_of_near (R := 4 * r + 1) (fun g hg hn ↦ ?_) (near_along _ (by omega))
    have hw := (hc.flag _ g hg hn).1
    rw [p.solid j hj] at hw
    contradiction
  have back (j : ℕ) (hj : j ≤ n + 1) : Half a k (along f (-j)).1 ↔ Half a k f.1 := by
    induction j with
    | zero => simp [along_zero]
    | succ j ih =>
      rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) + -1 by omega]
      exact (step j (by omega) (-1) (by simp)).trans (ih (by omega))
  by_cases hi₀ : i ≤ 0
  · simpa only [show -((-i).toNat : ℤ) = i by omega] using back (-i).toNat (by omega)
  simpa [show i = 1 by omega, along_zero] using step 0 (by omega) 1 (by simp)

namespace TipWitness

/-- The reflected tag remains at the image tip, with the same original cost. -/
theorem reflected (h : D.TipWitness f x) (hm : BankReflection m)
    (ho : ∀ g, E.wall (opp g) = E.wall g) (hw : E.wall (m f) = D.wall f)
    (hg : E.wall (m (along f 1)) = D.wall (along f 1)) :
    E.TipWitness (opp (m f)) ⟨m x.site, x.cost⟩ := by
  refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
  · rw [ho, hw, h.wall]
  · rw [hm.along_opp, ho, hg, h.gap]
  · rw [hm.along_opp, opp_opp]
    rcases h.site with e | e
    · exact Or.inr (congrArg m e)
    · exact Or.inl ((congrArg m e).trans (hm.swap _))

/-- For a diagonal norm child it suffices to copy the wall indicator at the two
consecutive flags on one bank. The opposite bank follows from wall symmetry. -/
theorem diagonal (h : D.TipWitness f x) (ho : ∀ g, E.wall (opp g) = E.wall g)
    (hw : ∀ g ∈ [f, along f 1], E.wall g = D.wall g ∧ E.wall (diagFlag k g) = D.wall g) :
    E.TipWitness f x ∧ E.TipWitness (opp (diagFlag k f)) ⟨diagFlag k x.site, x.cost⟩ :=
  ⟨h.retained (hw f (by simp)).1 (hw _ (by simp)).1,
    h.reflected (.diagonal k) ho (hw f (by simp)).2 (hw _ (by simp)).2⟩

/-- In the child selected by the tag, both tips and the whole fragment survive.
The reflected half can come from a different term that agrees along the cut. -/
theorem axis {a : Bool} {r : ℕ} (h : D.TipWitness f x)
    (hd : D.Regular r) (he : E.Regular r) (hc : D.Clear r a k) (hc' : E.Clear r a k)
    (ha : D.Agree r a k E) :
    let C := if Half a k x.site.1 then join a k D (E.reflect a k) else join a k (E.reflect a k) D
    C.TipWitness f x ∧ C.TipWitness (opp (mirror a k f)) ⟨mirror a k x.site, x.cost⟩ ∧
      ∀ n, D.TipRun f n → C.TipRun f n ∧ C.TipRun (opp (mirror a k f)) n := by
  intro C
  obtain ⟨hl, hr⟩ := regular_join_reflect hd he hc hc' ha
  have hcC : C.Regular r := by unfold C; split <;> assumption
  have flip (u : Flag M) : Half a k (mirror a k u).1 ↔ ¬Half a k u.1 := by
    rw [mirror_eq, half_mirrorTile hd.even]
  have hw (g : Flag M) (hg : Half a k g.1 ↔ Half a k f.1) :
      C.wall g = D.wall g ∧ C.wall (mirror a k g) = D.wall g := by
    by_cases hx : Half a k f.1 <;>
      simp [C, join, reflect, flip, mirror_mirror, h.half hc, hg, hx, ha.1]
  obtain ⟨n, p⟩ := h.nonwinding
  have hf := hw f Iff.rfl
  have hg := hw _ (p.half hc 1 (by omega) le_rfl)
  refine ⟨h.retained hf.1 hg.1, h.reflected (.axis a k) hcC.wall_opp hf.2 hg.2, ?_⟩
  exact fun _ q ↦ q.copies (.axis a k) hcC.wall_opp fun i hi hi' ↦ hw _ (q.half hc i hi hi')

/-- Every occurrence in the doubled list is witnessed. The same sites may carry
several costs, and the reflected site may be on the other bank of the gap. -/
theorem copies {xs : List (FeatureLog M)} (hm : BankReflection m)
    (ho : ∀ g, E.wall (opp g) = E.wall g)
    (h : ∀ x ∈ xs, ∃ f, D.TipWitness f x ∧
      ∀ g ∈ [f, along f 1], E.wall g = D.wall g ∧ E.wall (m g) = D.wall g) :
    ∀ y ∈ FeatureLog.copies m xs, ∃ f, E.TipWitness f y := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨f, hf, hw⟩ := h y hy
    exact ⟨f, hf.retained (hw f (by simp)).1 (hw _ (by simp)).1⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨f, hf, hw⟩ := h x hx
  exact ⟨opp (m f), hf.reflected hm ho (hw f (by simp)).2 (hw _ (by simp)).2⟩

end TipWitness

end StatMech.Tiles.Diagram
