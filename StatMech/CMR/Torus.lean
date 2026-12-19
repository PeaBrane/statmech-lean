module

public import StatMech.CMR.LocalLimit
public import Mathlib.Data.ZMod.Basic

/-!
# Periodic CMR volumes on the integer lattice

Torus edges carry their positive coordinate direction. Traversal is undirected.
Counting indices gives the degree bound even for short periods with parallel
edges or loops. Every fixed finite set eventually projects injectively.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
namespace StatMech.CMR.Torus

variable {d : ℕ}

def unit (i j : Fin d) : ℤ := if i = j then 1 else 0

/-- The nearest-neighbor graph on the integer lattice. -/
def grid (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∃ i, y = x + unit i ∨ x = y + unit i
  symm := by
    constructor
    rintro x y ⟨i, h⟩
    exact ⟨i, h.symm⟩
  loopless := by
    constructor
    rintro x ⟨i, h⟩
    have e := congrFun (h.elim id id) i
    simp [unit] at e

instance : (grid d).LocallyFinite := by
  intro x
  have h := (Set.finite_range fun i ↦ x + unit i).union (Set.finite_range fun i ↦ x - unit i)
  refine (h.subset ?_).fintype
  rintro y ⟨i, h | h⟩
  · exact Or.inl ⟨i, h.symm⟩
  · exact Or.inr ⟨i, sub_eq_of_eq_add h⟩

theorem adj_bound {x y : Fin d → ℤ} (h : (grid d).Adj x y) (i : Fin d) :
    |x i - y i| ≤ 1 := by
  obtain ⟨j, rfl | rfl⟩ := h
  all_goals
    simp only [Pi.add_apply, unit, abs_le]
    split <;> omega

theorem adj_add (x : Fin d → ℤ) (i : Fin d) : (grid d).Adj x (x + unit i) :=
  ⟨i, Or.inl rfl⟩

theorem adj_sub (x : Fin d → ℤ) (i : Fin d) : (grid d).Adj x (x - unit i) :=
  ⟨i, Or.inr (sub_add_cancel x (unit i)).symm⟩

private theorem reach_axis (x : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    (grid d).Reachable x (x + a • unit i) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_smul, one_smul, ← add_assoc]
    exact ih.trans (adj_add _ i).reachable
  | pred k ih =>
    rw [sub_smul, one_smul, ← add_sub_assoc]
    exact ih.trans (adj_sub _ i).reachable

theorem preconnected (d : ℕ) : (grid d).Preconnected := by
  intro x y
  have hr (S : Finset (Fin d)) :
      (grid d).Reachable x (x + ∑ i ∈ S, (y i - x i) • unit i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi, add_comm (_ • _), ← add_assoc]
      exact ih.trans (reach_axis _ _ _)
  have he : (∑ i, (y i - x i) • unit i) = y - x := by
    funext j
    simp [Finset.sum_apply, unit]
  simpa only [he, add_sub_cancel] using hr univ

def proj (L : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod L) where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def volume (d L : ℕ) [NeZero L] : LocalVolume (Fin d → ℤ) where
  T := Fin d → ZMod L
  E := (Fin d → ZMod L) × Fin d
  G := ⟨Prod.fst, fun e ↦ e.1 + proj L (unit e.2)⟩
  π := proj L

theorem bounded (d L : ℕ) [NeZero L] : (volume d L).Bounded (2 * d) := by
  intro t
  let u : Fin d → ZMod L := t
  let f : Bool × Fin d → (volume d L).E :=
    fun a ↦ (if a.1 then u else u - proj L (unit a.2), a.2)
  refine le_trans (card_le_card (t := univ.image f) ?_) ?_
  · intro e he
    have h := (mem_filter.mp he).2
    obtain ⟨x, i⟩ := e
    obtain h | h := h
    · exact mem_image.mpr ⟨(true, i), mem_univ _, Prod.ext h.symm rfl⟩
    · exact mem_image.mpr ⟨(false, i), mem_univ _, Prod.ext (sub_eq_of_eq_add h.symm) rfl⟩
  · exact card_image_le.trans (by simp)

theorem edge (L : ℕ) [NeZero L] {x y : Fin d → ℤ} (h : (grid d).Adj x y) :
    ∃ e, (volume d L).Hits x y e := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact ⟨(proj L x, i), Or.inl ⟨rfl, (map_add (proj L) x (unit i)).symm⟩⟩
  · exact ⟨(proj L y, i), Or.inr ⟨(map_add (proj L) y (unit i)).symm, rfl⟩⟩

theorem lift (L : ℕ) [NeZero L] (x : Fin d → ℤ) (e : (volume d L).E)
    (h : (volume d L).G.src e = (volume d L).π x ∨
      (volume d L).G.dst e = (volume d L).π x) :
    ∃ y, (grid d).Adj x y ∧ (volume d L).Hits x y e := by
  obtain ⟨z, i⟩ := e
  change z = proj L x ∨ z + proj L (unit i) = proj L x at h
  rcases h with rfl | h
  · exact ⟨_, adj_add x i, Or.inl ⟨rfl, (map_add (proj L) x (unit i)).symm⟩⟩
  · refine ⟨_, adj_sub x i, Or.inr ⟨h, ?_⟩⟩
    change z = proj L (x - unit i)
    rw [map_sub, ← h, add_sub_cancel_right]

theorem eventually_injOn_proj (K : Finset (Fin d → ℤ)) :
    ∀ᶠ L in atTop, Set.InjOn (proj L) (K : Set (Fin d → ℤ)) := by
  have h : ∀ᶠ L in atTop, ∀ x ∈ K, ∀ y ∈ K, ∀ i, (y i - x i).natAbs < L := by
    simp only [eventually_all_finset, eventually_all]
    exact fun x _ y _ i ↦ eventually_gt_atTop _
  filter_upwards [h] with L hL x hx y hy he
  funext i
  have hd := ((ZMod.intCast_eq_intCast_iff (x i) (y i) L).mp (congrFun he i)).dvd
  have hd' : L ∣ (y i - x i).natAbs := Int.natAbs_dvd_natAbs.mpr hd
  by_contra hne
  exact (hL x hx y hy i).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hd')

theorem eventually_faithful_of_tendsto (K : Finset (Fin d → ℤ))
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, (volume d (L n)).Faithful (grid d) K := by
  filter_upwards [hL.eventually (eventually_injOn_proj K)] with n h
  exact ⟨h, fun _ _ _ ↦ edge _, fun x _ ↦ lift _ x⟩

theorem eventually_faithful (K : Finset (Fin d → ℤ)) :
    ∀ᶠ n in atTop, (volume d (n + 1)).Faithful (grid d) K :=
  eventually_faithful_of_tendsto K (fun n ↦ n + 1) (tendsto_add_atTop_nat 1)

/-- A subsequential local limit of periodic laws has the degree and lifting properties
required by the finite-to-infinite comparison. -/
def localLimit {Ω : Type*} [MeasurableSpace Ω] {β : ℝ} {μ : Measure Ω}
    {q : Ω → (Fin d → ℤ) → Bool} {b : Ω → SimpleGraph (Fin d → ℤ)}
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    (conv : ∀ (K : Finset (Fin d → ℤ)) (P : ((Fin d → ℤ) → Bool) →
        SimpleGraph (Fin d → ℤ) → Prop), LocalOn K P →
      Tendsto (fun n ↦ (volume d (L n)).prob (grid d) β P) atTop
        (nhds (μ.real {ω | P (q ω) (b ω)}))) : LocalLimit (grid d) β (2 * d) μ q b where
  vol n := volume d (L n)
  bounded := Eventually.of_forall fun n ↦ bounded d (L n)
  faithful K := eventually_faithful_of_tendsto K L hL
  conv := conv

end StatMech.CMR.Torus
