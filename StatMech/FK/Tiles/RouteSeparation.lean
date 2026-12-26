module

public import StatMech.FK.Tiles.RootBoxes
public import StatMech.FK.Tiles.LiftSeams
import Mathlib.Tactic.FinCases

/-!
# Separating the marked steps of the two probe paths

The paths can start at the same vertex. Only the opposite prefix has to miss a small
neighbourhood of each probe. The signed bounds for both tiles of the last side work
for either marked step and every integer lift of either direction.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace StatMech.Tiles.PlaneTrace
open Diagram Diagram.Seam

variable {M N S r K : ℕ} {z u x y : ℤ × ℤ} {l m : List ℤ}

/-- A strict gap in at least one of the two integer coordinates. -/
def AxisGap (R : ℕ) (z u : ℤ × ℤ) : Prop :=
  ∃ a : Bool, (R : ℤ) < |normal a z - normal a u|

/-- Both coordinates may move by at most the rounding allowance. -/
def WithinOffset (K : ℕ) (z x : ℤ × ℤ) : Prop :=
  ∀ a : Bool, |normal a x - normal a z| ≤ K

theorem AxisGap.symm (h : AxisGap r z u) : AxisGap r u z := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rwa [abs_sub_comm]⟩

/-- The extra collar prevents an alias of a nearby tile across a period. -/
theorem AxisGap.not_near (h : AxisGap r z u) (hz : z ∈ box S) (hu : u ∈ box S)
    (hM : 2 * (S + r) < M) : ¬Near r (tile M z) (tile M u) := by
  rintro ⟨i, j, hi, hj, eq⟩
  have he : u = (z.1 + i, z.2 + j) := by
    apply tile_injOn hM
    · simp only [mem_coe, box, mem_product, mem_Icc] at hu ⊢
      omega
    · simp only [mem_coe, box, mem_product, mem_Icc] at hz ⊢
      rw [abs_le] at hi hj
      omega
    · simpa only [move, tile, Int.cast_add] using eq
  subst u
  obtain ⟨a, ha⟩ := h
  cases a <;> simp [normal] at ha <;> omega

/-- Both flags at a corner lie in the signed interval from minus one to zero. -/
private theorem corner_bounds (x : ℤ × ℤ) (d : Fin 4) (a : Bool) {p : Port}
    (hp : p = side x d ∨ p = across (side x d)) :
    -1 ≤ normal a p.1 - normal a x ∧ normal a p.1 - normal a x ≤ 0 := by
  rcases hp with rfl | rfl <;> cases a <;> fin_cases d <;>
    simp [normal, side, across, dir]

private theorem endpoint_append (x : ℤ × ℤ) (l m : List ℤ) :
    endpoint x (l ++ m) = endpoint (endpoint x l) m := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih => exact ih (x + dir (c : ZMod 4))

/-- Both orientations at either marked step, including negative axis directions.
The lower left tile convention accounts for the extra unit on the negative side. -/
theorem marked_bounds (x : ℤ × ℤ) (l : List ℤ) (c : ℤ) (i : Fin 2) (a : Bool)
    {p : Port} (hp : let t := side (endpoint x (l ++ List.replicate i c)) (c : ZMod 4)
      p = t ∨ p = across t) :
    -2 ≤ normal a p.1 - normal a (endpoint x l) ∧
      normal a p.1 - normal a (endpoint x l) ≤ 1 := by
  have hb := corner_bounds _ _ a hp
  have hs : |normal a (endpoint x (l ++ List.replicate i c)) -
      normal a (endpoint x l)| ≤ 1 := by
    rw [endpoint_append]
    fin_cases i
    · change |normal a (endpoint x l) - normal a (endpoint x l)| ≤ 1
      simp
    · change |normal a (endpoint x l + dir (c : ZMod 4)) - normal a (endpoint x l)| ≤ 1
      have hd : ∀ d : Fin 4, |normal a (dir d)| ≤ 1 := by cases a <;> decide
      cases a <;> simpa [normal] using hd (c : ZMod 4)
  rw [abs_le] at hs
  omega

private def Envelope (K : ℕ) (z x : ℤ × ℤ) : Prop :=
  ∀ a : Bool, -(K : ℤ) - 2 ≤ normal a x - normal a z ∧ normal a x - normal a z ≤ K + 1

private theorem in_envelope (h : WithinOffset K z (endpoint x l)) (c : ℤ) (i : Fin 2) :
    Envelope K z (side (endpoint x (l ++ List.replicate i c)) (c : ZMod 4)).1 := by
  intro a
  have := abs_le.mp (h a)
  have hb := marked_bounds x l c i a (.inl rfl)
  omega

private theorem envelope_gap (h : AxisGap (4 * r + 5 + 2 * K) z u)
    (hx : Envelope K z x) (hy : Envelope K u y) : AxisGap (4 * r + 2) x y := by
  obtain ⟨a, ha⟩ := h
  have := hx a
  have := hy a
  refine ⟨a, ?_⟩
  rw [lt_abs] at ha ⊢
  omega

private theorem miss_extended (h : AxisGap (4 * r + 5 + 2 * K) z u)
    {p : Port} (hp : Envelope K z p.1) (he : WithinOffset K u (endpoint x m))
    (hm : ∀ t ∈ pathPorts x m, AxisGap (K + 2) z t.1) (c : ℤ) (j : Fin 2) :
    p ∉ pathPorts x (m ++ List.replicate j c) := by
  have miss : p ∉ pathPorts x m := by
    intro hit
    obtain ⟨a, ha⟩ := hm p hit
    have := hp a
    rw [lt_abs] at ha
    omega
  fin_cases j
  · simpa using miss
  change p ∉ pathPorts x (m ++ [c])
  rw [← markPorts_eq_pathPorts, markPorts]
  intro hit
  have hc : p = side (endpoint x m) (c : ZMod 4) ∨
      p = across (side (endpoint x m) (c : ZMod 4)) := by
    simpa only [mem_insert, miss, or_false] using hit
  have hu : Envelope K u p.1 := by
    intro a
    have := abs_le.mp (he a)
    have hb := corner_bounds _ _ a hc
    omega
  obtain ⟨a, ha⟩ := envelope_gap h hp hu
  simp at ha
  omega

private theorem project_step (M : ℕ) (x : ℤ × ℤ) (c : ℤ) :
    proj M (side x (c : ZMod 4)) = sideAt (tile M x) (c : ZMod 4) := proj_side M x _

/-- Every visited side has both orientations in the projected prefix support. -/
theorem mem_flags_pathPorts {f : Flag M}
    (h : f ∈ sides (tile M x) l ∨ opp f ∈ sides (tile M x) l) :
    f ∈ flags M (pathPorts x l) := by
  induction l generalizing x with
  | nil => simp [sides] at h
  | cons c l ih =>
    simp only [sides, List.mem_cons, opp_eq_iff] at h
    rw [pathPorts]
    simp only [flags, image_insert, mem_insert, proj_across, project_step]
    have e : pathEnd (tile M x) [c] = tile M (x + dir (c : ZMod 4)) := by
      simp [pathEnd, tile, move]
    rw [e] at h
    rcases h with (h | h) | (h | h)
    · exact .inl h
    · exact .inr (.inr (ih (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (ih (.inr h)))

private theorem misses_projected {p : Port} {F : Finset Port} (hi : Set.InjOn (proj M) F)
    (hp : p ∈ F) (hm : pathPorts x m ⊆ F) (h : p ∉ pathPorts x m) :
    proj M p ∉ sides (tile M x) m ∧ opp (proj M p) ∉ sides (tile M x) m := by
  rw [← not_or]
  intro hit
  obtain ⟨q, hq, eq⟩ := mem_image.mp (mem_flags_pathPorts hit)
  exact h (hi (hm hq) hp eq ▸ hq)

/-! ### Testing a prefix at the ends of its straight runs -/

/-- Both ends of a run must be on the same side of the opposite probe in some
coordinate. A tile incident to a corner may be one unit lower, never higher. -/
def RunGap (K : ℕ) (z x y : ℤ × ℤ) : Prop :=
  ∃ a : Bool, (normal a x + K + 2 < normal a z ∧ normal a y + K + 2 < normal a z) ∨
    (normal a z + K + 3 < normal a x ∧ normal a z + K + 3 < normal a y)

/-- One endpoint test per block in the representation used by `Diagram.RunBound`. -/
def ClearRuns (K : ℕ) (z : ℤ × ℤ) : ℤ × ℤ → List (ℕ × ℤ) → Prop
  | _, [] => True
  | x, (n, c) :: rs =>
    let y := endpoint x (List.replicate n c)
    RunGap K z x y ∧ ClearRuns K z y rs

/-- Signed endpoint displacement for a straight run, in either coordinate. -/
theorem run_coordinate (a : Bool) (x : ℤ × ℤ) (n : ℕ) (c : ℤ) :
    normal a (endpoint x (List.replicate n c)) =
      normal a x + n * normal a (dir (c : ZMod 4)) := by
  induction n generalizing x with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [List.replicate_succ]
    change normal a (endpoint (x + dir (c : ZMod 4)) (List.replicate n c)) = _
    rw [ih, Nat.cast_succ, add_mul, one_mul]
    cases a <;> simp only [normal, Bool.false_eq_true, ite_true, ite_false,
      Prod.fst_add, Prod.snd_add] <;> omega

private theorem run_clear (n : ℕ) (c : ℤ)
    (h : RunGap K z x (endpoint x (List.replicate n c))) {p : Port}
    (hp : p ∈ pathPorts x (List.replicate n c)) : AxisGap (K + 2) z p.1 := by
  induction n generalizing x with
  | zero => simp [pathPorts] at hp
  | succ n ih =>
    rw [List.replicate_succ] at hp h
    obtain ⟨a, ha⟩ := h
    simp only [pathPorts, mem_insert] at hp
    rcases or_assoc.mpr hp with hp | hp
    · have := corner_bounds _ _ a hp
      refine ⟨a, ?_⟩
      rw [lt_abs]
      omega
    refine ih (x := x + dir (c : ZMod 4)) ⟨a, ?_⟩ hp
    have ee : endpoint x (c :: List.replicate n c) =
        endpoint (x + dir (c : ZMod 4)) (List.replicate n c) := rfl
    have step : normal a (x + dir (c : ZMod 4)) =
        normal a x + normal a (dir (c : ZMod 4)) := by cases a <;> rfl
    rw [ee, run_coordinate] at ha
    rw [run_coordinate]
    rcases le_total 0 (normal a (dir (c : ZMod 4))) with hv | hv
    · have := mul_nonneg (Int.natCast_nonneg n) hv
      omega
    · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hv
      omega

private theorem pathPorts_append (x : ℤ × ℤ) (l m : List ℤ) :
    pathPorts x (l ++ m) = pathPorts x l ∪ pathPorts (endpoint x l) m := by
  induction l generalizing x with
  | nil => simp [pathPorts, endpoint]
  | cons c l ih =>
    rw [List.cons_append, pathPorts, ih, pathPorts, insert_union, insert_union]
    rfl

/-- The number of tests is independent of the lengths of the straight runs. -/
theorem ClearRuns.clear {rs : List (ℕ × ℤ)} (h : ClearRuns K z x rs) :
    ∀ p ∈ pathPorts x (rs.flatMap fun t ↦ List.replicate t.1 t.2), AxisGap (K + 2) z p.1 := by
  induction rs generalizing x with
  | nil => simp [pathPorts]
  | cons t rs ih =>
    obtain ⟨n, c⟩ := t
    rw [ClearRuns] at h
    intro p hp
    rw [List.flatMap_cons, pathPorts_append] at hp
    exact (mem_union.mp hp).elim (run_clear n c h.1) (ih h.2 p)

namespace Routes

variable {q : Routes}

/-- Clearance tests on the original prefixes, before any choices of final steps.
The two prefixes may intersect. Their endpoints approximate the integer probes. -/
structure Separation (q : Routes) (r K : ℕ) (z u : ℤ × ℤ) : Prop where
  left : WithinOffset K z (endpoint q.x q.l)
  right : WithinOffset K u (endpoint q.x q.m)
  probes : AxisGap (4 * r + 5 + 2 * K) z u
  left_clear : ∀ p ∈ pathPorts q.x q.l, AxisGap (K + 2) u p.1
  right_clear : ∀ p ∈ pathPorts q.x q.m, AxisGap (K + 2) z p.1

/-- Straight prefixes require only endpoint tests, even when their lengths grow. -/
theorem Separation.of_runs {L R : List (ℕ × ℤ)}
    (hl : WithinOffset K z (endpoint q.x q.l)) (hm : WithinOffset K u (endpoint q.x q.m))
    (hs : AxisGap (4 * r + 5 + 2 * K) z u)
    (el : L.flatMap (fun t ↦ List.replicate t.1 t.2) = q.l)
    (er : R.flatMap (fun t ↦ List.replicate t.1 t.2) = q.m)
    (hL : ClearRuns K u q.x L) (hR : ClearRuns K z q.x R) : q.Separation r K z u := by
  exact ⟨hl, hm, hs, el ▸ hL.clear, er ▸ hR.clear⟩

/-- One chart and collar suffice for all eight tests of the two paths. -/
theorem Separation.apart (h : q.Separation r K z u) (hx : q.x ∈ box N)
    (hl : q.l.length ≤ N) (hm : q.m.length ≤ N) (hM : 2 * (2 * N + 2 + (4 * r + 2)) < M) :
    ∀ e i j : Fin 2, Apart r (tile M q.x) (q.l ++ List.replicate i (q.a e)) (q.a e)
      (q.m ++ List.replicate j q.b) q.b := by
  have hi : Set.InjOn (proj M) q.ports := by
    intro p hp t ht eq
    exact Prod.ext (tile_injOn (show 2 * (2 * N + 2) < M by omega)
      (ports_mem_box hx hl hm hp) (ports_mem_box hx hl hm ht) (congrArg Prod.fst eq))
      (congrArg (fun f : Flag M ↦ f.2) eq)
  intro e i j
  have h₁ : markPorts q.x (q.l ++ List.replicate i (q.a e)) (q.a e) ⊆ q.ports :=
    fun _ hp ↦ mem_union_left _ (mem_biUnion.mpr ⟨e, mem_univ _,
      mem_biUnion.mpr ⟨i, mem_univ _, hp⟩⟩)
  have h₂ : markPorts q.x (q.m ++ List.replicate j q.b) q.b ⊆ q.ports :=
    fun _ hp ↦ mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
  simp only [markPorts, insert_subset_iff] at h₁ h₂
  have hu := in_envelope h.left (q.a e) i
  have hv := in_envelope h.right q.b j
  simp only [Apart, lastSide, ← tile_endpoint, ← project_step]
  exact ⟨(envelope_gap h.probes hu hv).not_near
      (ports_mem_box hx hl hm h₁.1) (ports_mem_box hx hl hm h₂.1) hM,
    misses_projected hi h₁.1 h₂.2.2 (miss_extended h.probes hu h.right h.right_clear q.b j),
    misses_projected hi h₂.1 h₁.2.2 (miss_extended h.probes.symm hv h.left h.left_clear _ i)⟩

/-- A single clearance reserve tolerates independent offsets of the endpoints and
of every port of either fixed reference prefix. -/
theorem Separation.of_offsets {L R : Set (ℤ × ℤ)}
    (hl : WithinOffset K z (endpoint q.x q.l)) (hm : WithinOffset K u (endpoint q.x q.m))
    (hs : AxisGap (4 * r + 5 + 2 * K) z u)
    (hL : ∀ x ∈ L, AxisGap (2 * K + 2) u x) (hR : ∀ x ∈ R, AxisGap (2 * K + 2) z x)
    (left : ∀ p ∈ pathPorts q.x q.l, ∃ x ∈ L, WithinOffset K x p.1)
    (right : ∀ p ∈ pathPorts q.x q.m, ∃ x ∈ R, WithinOffset K x p.1) :
    q.Separation r K z u := by
  have clear {F : Set (ℤ × ℤ)} {t : ℤ × ℤ} (hF : ∀ x ∈ F, AxisGap (2 * K + 2) t x)
      {p : Port} (hp : ∃ x ∈ F, WithinOffset K x p.1) : AxisGap (K + 2) t p.1 := by
    obtain ⟨x, hx, h⟩ := hp
    obtain ⟨a, ha⟩ := hF x hx
    have := abs_le.mp (h a)
    refine ⟨a, ?_⟩
    rw [lt_abs] at ha ⊢
    omega
  exact ⟨hl, hm, hs, fun p hp ↦ clear hL (left p hp), fun p hp ↦ clear hR (right p hp)⟩

/-- A fixed pair of prefixes passes all eight separation tests on any growing sequence
of tori. This is independent of the background diagram and of parity. -/
theorem Projects.apart {seq : ℕ → TorusStencil} (h : q.Projects seq)
    (hM : Tendsto (fun k ↦ ((seq k).M : ℕ)) atTop atTop) (hs : q.Separation r K z u) :
    ∀ᶠ k in atTop, ∀ e i j : Fin 2, Apart r (seq k).v
      ((seq k).l ++ List.replicate i ((seq k).a e)) ((seq k).a e)
      ((seq k).m ++ List.replicate j (seq k).b) (seq k).b := by
  let N := q.x.1.natAbs + q.x.2.natAbs + q.l.length + q.m.length
  have hx : q.x ∈ box N := by
    simp only [box, mem_product, mem_Icc, N]
    omega
  filter_upwards [h, hM.eventually (eventually_gt_atTop (2 * (2 * N + 2 + (4 * r + 2))))]
    with k hk hkM
  obtain ⟨hv, hl, hm, ha, hb⟩ := hk
  simp only [hv, hl, hm, ha, hb]
  exact hs.apart hx (by unfold N; omega) (by unfold N; omega) hkM

/-- Apply the integer tests at the common vertex of the polygon. The assertions
about each path and its own bank are still needed separately. -/
theorem Separation.geometry [NeZero M] {ι : Type*} [Fintype ι] {lam : ℝ} {J : ℕ}
    {D : Diagram M} {P : PolygonRoutes M ι} {a : Fin 4 → Fin 4} {A B : ChargeList lam}
    (h : q.Separation r K z u) (hx : q.x ∈ box N) (hl : q.l.length ≤ N) (hm : q.m.length ≤ N)
    (hM : 2 * (2 * N + 2 + (4 * r + 2)) < M) (hp : D.Polygon lam r P a A B)
    (h₀ : 0 < lam) (h₁ : lam ≤ Real.pi / 3) (hv : tile M q.x = P.vertex 0)
    (left : ∀ e i : Fin 2, D.Leaves r (tile M q.x) (q.l ++ List.replicate i (q.a e)) (q.a e)
      (polygonBank P.vertex a 0 false))
    (right : ∀ j : Fin 2, D.Leaves r (tile M q.x) (q.m ++ List.replicate j q.b) q.b
      (polygonBank P.vertex a 0 true))
    (hJ : A.entries.card + B.entries.card ≤ J) :
    Geometry lam J r D (tile M q.x) q.l q.m q.a q.b (polygonBank P.vertex a 0 false)
      (polygonBank P.vertex a 0 true) := by
  have sep := h.apart hx hl hm hM
  rw [hv] at left right sep ⊢
  exact hp.geometry h₀ h₁ left right sep hJ

end Routes
end StatMech.Tiles.PlaneTrace
