module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Finite.Lattice

/-! Label-class Burton–Keane uniqueness. Work with one colour at a time,
leaving all vertices of the other colours isolated. All graph operations
keep the same vertex type, including when cutting out a box. -/
@[expose] public section
noncomputable section
open SimpleGraph
namespace StatMech.CMR.BK

variable {V : Type*} {H G : SimpleGraph V} {B : Finset V} {x y z : V}

def InfiniteAt (G : SimpleGraph V) (x : V) : Prop :=
  {y | G.Reachable x y}.Infinite

def AtMostOne (G : SimpleGraph V) : Prop :=
  ∀ x y, InfiniteAt G x → InfiniteAt G y → G.Reachable x y

def exterior (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ B ∧ y ∉ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Boundary (H : SimpleGraph V) (B : Finset V) (y : V) : Prop :=
  y ∉ B ∧ ∃ x ∈ B, H.Adj x y

/-- Representatives of infinite exterior components meeting the vertex boundary. -/
def Arm (H G : SimpleGraph V) (B : Finset V) (x : V) : Prop :=
  Boundary H B x ∧ InfiniteAt (exterior G B) x

def Coalesces (H G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ x y, Arm H G B x → Arm H G B y → G.Reachable x y

/-- Removing the box leaves at most two infinite pieces of each full component. -/
def TwoEnds (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ x y z, InfiniteAt (exterior G B) x → InfiniteAt (exterior G B) y →
    InfiniteAt (exterior G B) z → G.Reachable x y → G.Reachable y z →
    (exterior G B).Reachable x y ∨ (exterior G B).Reachable y z ∨
      (exterior G B).Reachable x z

def NoThree (H G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ x y z, Arm H G B x → Arm H G B y → Arm H G B z →
    (exterior G B).Reachable x y ∨ (exterior G B).Reachable y z ∨
      (exterior G B).Reachable x z

def AllTouch (H G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ x, InfiniteAt (exterior G B) x → ∃ y, Boundary H B y ∧ (exterior G B).Reachable x y

theorem exterior_le (G : SimpleGraph V) (B : Finset V) : exterior G B ≤ G :=
  fun _ _ h => h.1

theorem InfiniteAt.of_reachable (hx : InfiniteAt G x) (h : G.Reachable x y) :
    InfiniteAt G y :=
  Set.Infinite.mono (fun _ hr => h.symm.trans hr) hx

theorem InfiniteAt.notMem (hx : InfiniteAt (exterior G B) x) : x ∉ B := by
  intro hB
  apply hx
  refine (Set.finite_singleton x).subset fun y hy => ?_
  by_contra hne
  obtain ⟨z, h⟩ := SimpleGraph.Reachable.nonempty_neighborSet_left
    (Ne.symm (show y ≠ x from hne)) hy
  exact h.2.1 hB

theorem boundary_finite (H : SimpleGraph V) [H.LocallyFinite] (B : Finset V) :
    {y | Boundary H B y}.Finite := by
  refine (B.finite_toSet.biUnion (fun x _ => Set.toFinite (H.neighborSet x))).subset ?_
  rintro y ⟨_, x, hx, h⟩
  exact Set.mem_biUnion hx h

/-- The last exit from the box. If the walk never enters, it stays in one
exterior component. -/
theorem last_exit (hG : G ≤ H) (h : G.Reachable x y) (B : Finset V) :
    y ∈ B ∨ (x ∉ B ∧ (exterior G B).Reachable x y) ∨
    ∃ b, Boundary H B b ∧ (exterior G B).Reachable b y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    by_cases hx : x ∈ B
    · exact .inl hx
    · exact .inr (.inl ⟨hx, .rfl⟩)
  | @tail u v _ huv ih =>
    by_cases hv : v ∈ B
    · exact .inl hv
    right
    by_cases hu : u ∈ B
    · exact .inr ⟨v, ⟨hv, u, hu, hG huv⟩, .rfl⟩
    have hr : (exterior G B).Reachable u v := Adj.reachable ⟨huv, hu, hv⟩
    rcases ih with hu' | ⟨hx, hxu⟩ | ⟨b, hb, hbu⟩
    · exact False.elim (hu hu')
    · exact .inl ⟨hx, hxu.trans hr⟩
    · exact .inr ⟨b, hb, hbu.trans hr⟩

/-- A locally finite graph cannot lose an infinite component entirely on
deleting a finite box. Each piece is rooted either at x or on the boundary. -/
theorem InfiniteAt.exterior_piece [H.LocallyFinite] (hx : InfiniteAt G x)
    (hG : G ≤ H) (B : Finset V) :
    ∃ y, G.Reachable x y ∧ InfiniteAt (exterior G B) y := by
  by_contra! h
  let S := {b | G.Reachable x b ∧ (b = x ∨ Boundary H B b)}
  have hf : S.Finite := ((boundary_finite H B).insert x).subset fun _ hb => hb.2
  have ht := hf.biUnion (fun b hb => show {y | (exterior G B).Reachable b y}.Finite from
    Set.not_infinite.mp (h b hb.1))
  apply hx
  refine (B.finite_toSet.union ht).subset fun y hxy => ?_
  rcases last_exit hG hxy B with hy | ⟨_, hr⟩ | ⟨b, hb, hr⟩
  · exact .inl hy
  · exact .inr (Set.mem_biUnion (show x ∈ S from ⟨.rfl, .inl rfl⟩) hr)
  · have hxb := (show G.Reachable x y from hxy).trans (hr.mono (exterior_le G B)).symm
    exact .inr (Set.mem_biUnion (show b ∈ S from ⟨hxb, .inr hb⟩) hr)

theorem InfiniteAt.touches (hx : InfiniteAt (exterior G B) x) (hG : G ≤ H)
    (hy : y ∈ B) (hxy : G.Reachable x y) :
    ∃ b, Boundary H B b ∧ (exterior G B).Reachable x b := by
  rcases last_exit hG hxy.symm B with h | ⟨h, _⟩ | ⟨b, hb, hr⟩
  · exact False.elim (hx.notMem h)
  · exact False.elim (h hy)
  · exact ⟨b, hb, hr.symm⟩

theorem InfiniteAt.arm [H.LocallyFinite] (hx : InfiniteAt G x)
    (hG : G ≤ H) (hxB : x ∈ B) : ∃ b, Arm H G B b ∧ G.Reachable x b := by
  obtain ⟨y, hxy, hy⟩ := hx.exterior_piece hG B
  obtain ⟨b, hb, hr⟩ := hy.touches hG hxB hxy.symm
  exact ⟨b, ⟨hb, hy.of_reachable hr⟩, hxy.trans (hr.mono (exterior_le G B))⟩

theorem AllTouch.of_cover (hG : G ≤ H)
    (h : ∀ x, InfiniteAt G x → ∃ y ∈ B, G.Reachable x y) : AllTouch H G B := by
  intro x hx
  obtain ⟨y, hy, hr⟩ := h x (Set.Infinite.mono (fun _ => Reachable.mono (exterior_le G B)) hx)
  exact hx.touches hG hy hr

theorem Coalesces.noThree (hc : Coalesces H G B) (ht : TwoEnds G B) :
    NoThree H G B :=
  fun x y z hx hy hz => ht x y z hx.2 hy.2 hz.2 (hc x y hx hy) (hc y z hy hz)

theorem Coalesces.atMostOne [H.LocallyFinite] (hc : Coalesces H G B)
    (hG : G ≤ H) (ht : AllTouch H G B) : AtMostOne G := by
  have h (u : V) (hu : InfiniteAt G u) : ∃ b, Arm H G B b ∧ G.Reachable u b := by
    obtain ⟨v, huv, hv⟩ := hu.exterior_piece hG B
    obtain ⟨b, hb, hr⟩ := ht v hv
    exact ⟨b, ⟨hb, hv.of_reachable hr⟩, huv.trans (hr.mono (exterior_le G B))⟩
  intro x y hx hy
  obtain ⟨a, ha, hxa⟩ := h x hx
  obtain ⟨b, hb, hyb⟩ := h y hy
  exact hxa.trans ((hc a b ha hb).trans hyb.symm)

/-- Three distinct infinite components yield three exterior arms in some
box. Otherwise two distinct components already exhaust all infinite ones. -/
theorem atMostOne_of_boxes [H.LocallyFinite] (hG : G ≤ H) (boxes : ℕ → Finset V)
    (hbox : ∀ x y z, ∃ n, x ∈ boxes n ∧ y ∈ boxes n ∧ z ∈ boxes n)
    (hthree : ∀ n, NoThree H G (boxes n))
    (hall : ∀ n, AllTouch H G (boxes n) → AtMostOne G) :
    AtMostOne G := by
  intro x y hx hy
  by_contra hn
  obtain ⟨m, hxm, hym, _⟩ := hbox x y x
  suffices h : ∀ z, InfiniteAt G z → ∃ u ∈ boxes m, G.Reachable z u from
    hn (hall m (.of_cover hG h) x y hx hy)
  intro z hz
  obtain ⟨n, hxn, hyn, hzn⟩ := hbox x y z
  obtain ⟨a, ha, hxa⟩ := hx.arm hG hxn
  obtain ⟨b, hb, hyb⟩ := hy.arm hG hyn
  obtain ⟨c, hc, hzc⟩ := hz.arm hG hzn
  rcases hthree n a b c ha hb hc with hab | hbc | hac
  · exact False.elim (hn (hxa.trans ((hab.mono (exterior_le _ _)).trans hyb.symm)))
  · exact ⟨y, hym, hzc.trans ((hbc.mono (exterior_le _ _)).symm.trans hyb.symm)⟩
  · exact ⟨x, hxm, hzc.trans ((hac.mono (exterior_le _ _)).symm.trans hxa.symm)⟩

end StatMech.CMR.BK
