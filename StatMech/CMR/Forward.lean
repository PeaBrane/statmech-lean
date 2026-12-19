module

public import StatMech.CMR.BlueExploration
public import StatMech.CMR.Torus
public import StatMech.Percolation.Oriented
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-! A distant forward box can be explored even after observing an entire
finite window. The root is chosen once, independently of the desired size. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace StatMech.CMR
namespace LocalVolume

variable {V : Type*} (F : LocalVolume V) (H : SimpleGraph V)

def pull (P : (V → Bool) → SimpleGraph V → Prop) (r : F.T → Bool) (A : Finset F.E) : Prop :=
  P (r ∘ F.π) (F.graph H A)

theorem prob_eq (β : ℝ) (P : (V → Bool) → SimpleGraph V → Prop) :
    F.prob H β P =
      (∑ A, restrictedBlue F.G β (F.pull H P) A) / Fintype.card (F.E → Bool) := by
  rw [restrictedBlue_raw]
  rfl

theorem away_pull {S : Finset V} {P : (V → Bool) → SimpleGraph V → Prop}
    (hP : LocalOn S P) (v : F.T) (hv : ∀ x ∈ S, F.π x ≠ v) :
    Away F.G (F.pull H P) v := by
  intro q A q' B hq hAB
  refine hP _ _ _ _ (fun x hx => hq _ (hv x hx)) ?_
  intro x hx y hy
  apply and_congr_right
  intro _
  refine exists_congr fun e => ?_
  apply and_congr_left
  intro he
  rcases he with ⟨h, k⟩ | ⟨h, k⟩
  · exact hAB e (h.symm ▸ hv x hx) (k.symm ▸ hv y hy)
  · exact hAB e (k.symm ▸ hv y hy) (h.symm ▸ hv x hx)

end LocalVolume

namespace Forward
open Network
variable {d : ℕ}

/-- A half-space disjoint from an arbitrary fixed observation window. -/
theorem exists_origin (hd : 0 < d) (S : Finset (Fin d → ℤ)) :
    ∃ o : Fin d → ℤ, ∀ n, ∀ x ∈ orientedBox d n, o + x ∉ S := by
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨r, hr⟩ := (S.finite_toSet.image (fun x => x i)).bddAbove
  refine ⟨fun _ => r + 1, fun n x hx h => ?_⟩
  have ht : r + 1 + x i ≤ r := hr (Set.mem_image_of_mem (fun y => y i) h)
  have := (hx i).1
  omega

theorem finite_box (d n : ℕ) : (orientedBox d n).Finite := by
  let f : (Fin d → Set.Icc (0 : ℤ) n) → Fin d → ℤ := fun x i => x i
  exact (Set.finite_range f).subset fun x hx => ⟨fun i => ⟨x i, hx i⟩, rfl⟩

/-- The cluster-size lower bound with both an exterior event and a root label.
Only a single translated box must project faithfully into the finite graph. -/
theorem large (F : LocalVolume (Fin d → ℤ)) {β : ℝ} (hβ : 0 < β) (hd : 16 ≤ d)
    (hp : 2 / (8 * ((d / 16 : ℕ) : ℝ)) ≤ blueFloor β (2*d))
    {S : Finset (Fin d → ℤ)} {P : ((Fin d → ℤ) → Bool) → SimpleGraph (Fin d → ℤ) → Prop}
    (hP : LocalOn S P) (o : Fin d → ℤ) (s : Bool) (n : ℕ)
    (ho : ∀ x ∈ orientedBox d n, o + x ∉ S)
    (hD : F.Bounded (2*d)) {W : Finset (Fin d → ℤ)}
    (hW : F.Faithful (Torus.grid d) W) (hS : S ⊆ W)
    (hbox : ∀ x ∈ orientedBox d n, o + x ∈ W) :
    labelFloor β (2*d) / 2 * (∑ A, restrictedBlue F.G β (F.pull (Torus.grid d) P) A) ≤
      ∑ A, if n < F.G.clusterSize A (F.π o) then
        restrictedBlue F.G β (F.pull (Torus.grid d) (fun q b => P q b ∧ q o = s)) A else 0 := by
  let π := fun x => F.π (o + x)
  let R := F.pull (Torus.grid d) (fun q b => P q b ∧ q o = s)
  let p : F.T → Set.Icc (0 : ℝ) 1 := fun v =>
    if v ∈ π '' (orientedBox d n) then ⟨_, blueFloor_mem β hβ.le (2*d)⟩ else ⟨0, le_rfl, zero_le_one⟩
  have haway (x) (hx : x ∈ orientedBox d n) :
      Away F.G (F.pull (Torus.grid d) P) (π x) := by
    apply F.away_pull (Torus.grid d) hP
    intro y hy heq
    exact ho x hx ((hW.inj (hS hy) (hbox x hx) heq) ▸ hy)
  have hc : Nonempty (F.G.OneAttemptCoupling p (F.π o) (restrictedBlue F.G β R)) := by
    apply restrictedBlue_coupling F.G β R hβ.le
    intro v hv hpv
    by_cases hm : v ∈ π '' orientedBox d n
    · constructor
      · obtain ⟨x, hx, rfl⟩ := hm
        intro q A q' B hq hAB
        exact and_congr (haway x hx _ _ _ _ hq hAB) (by
          change (q (F.π o) = s ↔ q' (F.π o) = s)
          rw [hq _ (Ne.symm hv)])
      · simpa only [p, ite_eq_left hm] using blueFloor_antitone β hβ.le (hD v)
    · simp only [p, ite_eq_right hm, lt_self_iff_false] at hpv
  have hπ : Set.InjOn π (orientedBox d n) :=
    fun x hx y hy he => add_left_cancel (hW.inj (hbox x hx) (hbox y hy) he)
  have he : F.G.HasBoxEdges n π := by
    intro x hx i _
    exact hW.edge _ (hbox x hx) (o + (x + unitStep i))
      (by rw [← add_assoc]; exact Torus.adj_add _ i)
  have hroot : π 0 = F.π o := by simp [π]
  have hparam (x) (hx : x ∈ orientedBox d n) (_ : x ≠ 0) :
      (p (π x)).val = blueFloor β (2*d) := by simp only [p, ite_eq_left (Set.mem_image_of_mem π hx)]
  have hzero : (0 : Fin d → ℤ) ∈ orientedBox d n := by intro i; simp
  have hr := haway 0 hzero
  rw [hroot] at hr
  have hl := restrictedBlue_label F.G β _ hβ.le (F.π o) s hr (2*d) (hD _)
  refine le_trans ?_ (F.G.oneAttempt_large_eighth p _ _ hc d n π _ hd
    (blueFloor_pos β hβ _) (blueFloor_mem β hβ.le _).2 hp hroot hπ he hparam)
  change _ ≤ (∑ A, restrictedBlue F.G β (fun q A =>
    F.pull (Torus.grid d) P q A ∧ q (F.π o) = s) A) * (1 / 2)
  linarith

end Forward
end StatMech.CMR
