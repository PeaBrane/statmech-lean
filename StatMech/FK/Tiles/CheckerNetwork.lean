module

public import StatMech.FK.Tiles.Checker
public import StatMech.FK.Separation.Lump
import Mathlib.Tactic.FinCases

/-!
# The primal network of the empty checkerboard torus

Choose the even corners as primal sites. Each reference loop follows a single primal
corner, and each tile represents the edge between its two primal corners. This identifies
the reference FK law on switches with the FK law on these diagonals, retaining distinct
tile labels even when two diagonals have the same endpoints.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} (h : Even M)

/-- The corners whose coordinate sum is even, with both coordinates modulo the period. -/
abbrev CheckerVertex := {v : Tile M // colour h (v, 0) = 0}

private theorem checker_opp (f : Flag M) :
    checker h 0 (opp f).1 = !(checker h 0 f.1) := by
  have shift : ∀ i : Fin 4, ((i + 2).val : ZMod 2) = i.val := by decide
  have hc : colour h ((opp f).1, 0) = colour h (f.1, 0) + 1 := by
    have e := colour_opp h f
    simp only [colour, opp, shift] at e ⊢
    linear_combination e
  have flip : ∀ c : ZMod 2, decide (c + 1 ≠ 0) = !decide (c ≠ 0) := by decide
  rw [checker, checker, hc, flip]

/-- The primal corner beside the reference arc at a flag. -/
private def primalCorner (f : Flag M) : Tile M :=
  let (x, y) := f.1
  if checker h 0 f.1 then
    ![(x + 1, y), (x, y + 1), (x, y + 1), (x + 1, y)] f.2
  else
    ![(x + 1, y + 1), (x + 1, y + 1), (x, y), (x, y)] f.2

private theorem primalCorner_pass (f : Flag M) :
    primalCorner h (pass (checker h 0) f) = primalCorner h f := by
  obtain ⟨t, i⟩ := f
  simp only [primalCorner, pass]
  rcases Bool.eq_false_or_eq_true (checker h 0 t) with ht | ht <;>
    simp only [ht] <;> fin_cases i <;> rfl

private theorem primalCorner_opp (f : Flag M) :
    primalCorner h (opp f) = primalCorner h f := by
  simp only [primalCorner, checker_opp]
  obtain ⟨⟨x, y⟩, i⟩ := f
  cases checker h 0 (x, y) <;> fin_cases i <;> simp [opp, move, dir]

private theorem noCaps : (empty M).Caps id := by constructor <;> simp [empty]

private theorem primalCorner_west (v : CheckerVertex h) :
    primalCorner h (v.val, 2) = v.val := by
  simp [primalCorner, checker, v.property]

variable [NeZero M]

private theorem primalCorner_eq {f g : Flag M}
    (e : (empty M).port id (checker h 0) f = (empty M).port id (checker h 0) g) :
    primalCorner h f = primalCorner h g := by
  have hg := mem_loopOf.mp ((port_eq_iff (fun _ ↦ rfl) noCaps).mp e)
  clear e
  induction hg with
  | refl => rfl
  | tail _ link ih =>
    apply ih.trans
    rcases link with (rfl | ⟨-, rfl⟩) | ⟨hw, -⟩
    · exact (primalCorner_pass h _).symm
    · exact (primalCorner_opp h _).symm
    · contradiction

/-- Each loop has exactly one west port based at an even corner. -/
theorem checkerWest_bijective : Function.Bijective (fun v : CheckerVertex h ↦
    (empty M).port id (checker h 0) (v.val, 2)) := by
  constructor
  · intro v w e
    exact Subtype.ext (by simpa only [primalCorner_west] using primalCorner_eq h e)
  let p := (empty M).port id (checker h 0)
  have cross (f : Flag M) : p f = p (opp f) :=
    port_eq (fun _ ↦ rfl) noCaps (.inl (.inr ⟨rfl, rfl⟩))
  have turn (f : Flag M) : p f = p (pass (checker h 0) f) :=
    port_pass (fun _ ↦ rfl) noCaps _ _
  -- Every arc has an east or west port. Across an east port we see a west port.
  have west (t : Tile M) : ∃ v : CheckerVertex h, p (v.val, 2) = p (t, 2) := by
    by_cases ht : colour h (t, 0) = 0
    · exact ⟨⟨t, ht⟩, rfl⟩
    have hs : checker h 0 t = true := by simp [checker, ht]
    let u := (opp (t, 1)).1
    have hu : checker h 0 u = false := by simp [u, checker_opp, hs]
    refine ⟨⟨u, by simpa [checker] using hu⟩, ?_⟩
    have e := turn (t, 2)
    simp only [pass, hs] at e
    have e' := turn (u, 3)
    simp only [pass, hu] at e'
    exact (e.trans ((cross (t, 1)).trans e')).symm
  have east (t : Tile M) : ∃ v : CheckerVertex h, p (v.val, 2) = p (t, 0) := by
    obtain ⟨v, he⟩ := west (opp (t, 0)).1
    exact ⟨v, he.trans (cross (t, 0)).symm⟩
  intro L
  obtain ⟨⟨t, i⟩, rfl⟩ := (empty M).port_surjective id (checker h 0) L
  have sides : ∀ (s : Bool) (j : Fin 4), j = 0 ∨ j = 2 ∨ partner s j = 0 ∨ partner s j = 2 :=
    by decide
  rcases sides (checker h 0 t) i with rfl | rfl | hi | hi
  · exact east t
  · exact west t
  · obtain ⟨v, e⟩ := east t
    exact ⟨v, e.trans (by simpa only [pass, hi] using (turn (t, i)).symm)⟩
  · obtain ⟨v, e⟩ := west t
    exact ⟨v, e.trans (by simpa only [pass, hi] using (turn (t, i)).symm)⟩

/-- Each even corner labels exactly one reference loop, represented by its west port. -/
def checkerVertexEquiv : CheckerVertex h ≃ (empty M).Loop id (checker h 0) :=
  Equiv.ofBijective _ (checkerWest_bijective h)

private theorem checkerVertexEquiv_symm_port (f : Flag M) :
    ((checkerVertexEquiv h).symm ((empty M).port id (checker h 0) f)).val = primalCorner h f := by
  let v := (checkerVertexEquiv h).symm ((empty M).port id (checker h 0) f)
  exact (primalCorner_west h v).symm.trans
    (primalCorner_eq h ((checkerVertexEquiv h).apply_symm_apply
      ((empty M).port id (checker h 0) f)))

/-- The square lattice of primal diagonals on the tile torus, indexed by the tiles. -/
def checkerNetwork : Network (CheckerVertex h) (Tile M) where
  src t := (checkerVertexEquiv h).symm ((empty M).port id (checker h 0) (t, 0))
  dst t := (checkerVertexEquiv h).symm ((empty M).port id (checker h 0) (t, 2))

theorem checkerNetwork_src (t : Tile M) : ((checkerNetwork h).src t).val =
    if colour h (t, 0) = 0 then (t.1 + 1, t.2 + 1) else (t.1 + 1, t.2) := by
  simp only [checkerNetwork, checkerVertexEquiv_symm_port]
  by_cases ht : colour h (t, 0) = 0 <;> simp [primalCorner, checker, ht]

theorem checkerNetwork_dst (t : Tile M) : ((checkerNetwork h).dst t).val =
    if colour h (t, 0) = 0 then t else (t.1, t.2 + 1) := by
  simp only [checkerNetwork, checkerVertexEquiv_symm_port]
  by_cases ht : colour h (t, 0) = 0 <;> simp [primalCorner, checker, ht]

/-- The edges incident to a primal vertex are precisely the four tiles touching it. -/
theorem checkerNetwork_incident_iff (t : Tile M) (v : CheckerVertex h) :
    (checkerNetwork h).src t = v ∨ (checkerNetwork h).dst t = v ↔
      (t.1 = v.val.1 ∨ t.1 + 1 = v.val.1) ∧ (t.2 = v.val.2 ∨ t.2 + 1 = v.val.2) := by
  obtain ⟨⟨x, y⟩, hv⟩ := v
  simp only [Subtype.ext_iff, checkerNetwork_src, checkerNetwork_dst]
  constructor
  · split_ifs <;> rintro (e | e) <;> cases e <;> simp
  rintro ⟨hx | hx, hy | hy⟩ <;> subst x <;> subst y
  · exact .inr (ite_eq_left hv)
  · refine .inr (ite_eq_right ?_)
    intro ht
    apply colour_ne h (t, 0)
    simp only [colour, map_add, map_one] at hv ht ⊢
    linear_combination hv - ht
  · refine .inl (ite_eq_right ?_)
    intro ht
    apply colour_ne h (t, 0)
    simp only [colour, map_add, map_one] at hv ht ⊢
    linear_combination hv - ht
  · refine .inl (ite_eq_left ?_)
    have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [colour, map_add, map_one] at hv ⊢
    linear_combination hv - h₂

theorem checkerVertexEquiv_src (t : Tile M) : checkerVertexEquiv h ((checkerNetwork h).src t) =
    ((empty M).network id (checker h 0)).src t :=
  (checkerVertexEquiv h).apply_symm_apply _

theorem checkerVertexEquiv_dst (t : Tile M) : checkerVertexEquiv h ((checkerNetwork h).dst t) =
    ((empty M).network id (checker h 0)).dst t :=
  (checkerVertexEquiv h).apply_symm_apply _

/-- The map to the loop graph preserves each edge label and both endpoints. -/
theorem checkerNetwork_lumps : (checkerNetwork h).Lumps ((empty M).network id (checker h 0))
    (checkerVertexEquiv h) some := by
  refine ⟨(checkerVertexEquiv h).injective, by simp, fun t u e ↦ ?_⟩
  obtain rfl := Option.some.inj e
  exact .inl ⟨checkerVertexEquiv_src h t, checkerVertexEquiv_dst h t⟩

/-- Opening a set of tiles gives the same number of connected components on the primal
diagonals and on the graph obtained by contracting the reference loops. -/
theorem checkerNetwork_count (A : Finset (Tile M)) :
    ((empty M).network id (checker h 0)).count A = (checkerNetwork h).count A := by
  have he : IsEmpty {x // ∀ y, checkerVertexEquiv h y ≠ x} :=
    ⟨fun x ↦ x.property _ ((checkerVertexEquiv h).apply_symm_apply _)⟩
  have ha : Network.lump some A = A := by ext; simp [Network.mem_lump]
  simpa only [ha, Fintype.card_eq_zero, add_zero] using
    (checkerNetwork_lumps h).count_eq (A := A)

/-- The checker switch law is the pushforward of the FK law at self-dual odds on the
primal diagonals. A bond is open exactly when its switch differs from the reference. -/
theorem bondMean_empty_eq_checkerNetwork {lam : ℝ} (hd : 0 < 2 * cos lam)
    (X : (Tile M → Bool) → ℝ) :
    (empty M).bondMean lam id (checker h 0) X =
      ((checkerNetwork h).fk (fun _ ↦ 2 * cos lam) (fun _ ↦ hd.le)
        ((2 * cos lam) ^ 2) (pow_pos hd _)).expect (X ∘ switched (checker h 0)) := by
  rw [Weight.expect, smul_eq_mul, inv_mul_eq_div]
  simp only [bondMean, fkSum, Pi.one_apply, mul_one, Weight.total, Network.fk, Network.fkMass,
    checkerNetwork_count, smul_eq_mul, Function.comp_apply]

/-- In Bernoulli coordinates the parameter is `p = d / (1 + d)` for `d = 2 cos lam`.
The event is evaluated on the set of tiles opened relative to the checker smoothing. -/
theorem bondMean_empty_event_eq_rc {lam : ℝ} (hd : 0 < 2 * cos lam)
    (P : Finset (Tile M) → Prop) :
    let d := 2 * cos lam
    (empty M).bondMean lam id (checker h 0)
      (fun σ ↦ if P ((switchEquiv (checker h 0)).symm σ) then 1 else 0) =
    Network.chance ((checkerNetwork h).rc (fun _ ↦ d / (1 + d))
      (fun _ ↦ ⟨div_nonneg hd.le (by positivity),
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩)
      (d ^ 2) (pow_pos hd _)) P := by
  intro d
  rw [bondMean_empty_eq_checkerNetwork h hd,
    Network.rc_chance_eq_fk _ (v := fun _ ↦ d) (fun _ ↦ hd.le)]
  have e (A : Finset (Tile M)) :
      (switchEquiv (checker h 0)).symm (switched (checker h 0) A) = A :=
    (switchEquiv _).symm_apply_apply A
  simp only [Network.chance, Function.comp_def, e, d]

end StatMech.Tiles.Diagram
