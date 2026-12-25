module

public import StatMech.FK.Separation.Lump
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Free and wired percolation on infinite graphs with cluster weight below two

For `1 ≤ q < 2` and summable couplings on any vertex set, percolation in the wired random-cluster
measure implies percolation in the free one, with a constant that depends only on `q`. The box
`Λ` is wired inside a larger free box, and the second form of Lemma 2.1 of Wu and Yang is used
there. The probabilities in both boundary conditions are monotone in the volume. For
nearest-neighbor couplings on `ℤ^d` the comparison is due to Wu and Yang.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.Network

/-! ## The laws on finite boxes

The vertex set is arbitrary, and `J` gives a coupling to every pair of vertices. The inverse
temperature is part of `J`. An edge with coupling `J` has the activity `exp J - 1`. -/

open scoped NNReal
variable {V : Type*}

/-- The complete graph on a finite set of vertices. Loops are allowed, and play no role. -/
def boxNet (Λ : Finset V) : Network Λ Λ.sym2 where
  src e := ⟨(Quot.out e.val).1, mem_sym2_iff.mp e.property _ (Sym2.out_fst_mem _)⟩
  dst e := ⟨(Quot.out e.val).2, mem_sym2_iff.mp e.property _ (Sym2.out_snd_mem _)⟩

/-- The same graph with one more vertex `none`, which is joined to every vertex. -/
def wiredBoxNet (Λ : Finset V) : Network (Option Λ) (Λ.sym2 ⊕ Λ) where
  src := Sum.elim (fun e ↦ some ((boxNet Λ).src e)) some
  dst := Sum.elim (fun e ↦ some ((boxNet Λ).dst e)) fun _ ↦ none

variable (J : Sym2 V → ℝ≥0) (q : ℝ) (hq : 0 < q)

/-- The free random-cluster law on a finite set of vertices. -/
def freeBox (Λ : Finset V) : Weight (Finset Λ.sym2) :=
  (boxNet Λ).fk (fun e ↦ Real.exp (J e) - 1)
    (fun e ↦ sub_nonneg.mpr (Real.one_le_exp (J e).coe_nonneg)) q hq

/-- The wired law. The coupling of `y` and `none` is the sum of all couplings of `y` with
vertices outside `Λ`. -/
def wiredBox (Λ : Finset V) : Weight (Finset (Λ.sym2 ⊕ Λ)) :=
  (wiredBoxNet Λ).fk
    (Sum.elim (fun e ↦ Real.exp (J e) - 1)
      fun y ↦ Real.exp (∑' z : {z // z ∉ Λ}, (J s(y.val, z.val) : ℝ)) - 1)
    (by
      rintro (e | y)
      · exact sub_nonneg.mpr (Real.one_le_exp (J e).coe_nonneg)
      · exact sub_nonneg.mpr (Real.one_le_exp (tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)))
    q hq

/-- The probability that `x` is joined to a vertex outside `Λ`, in the free law on `Δ`. -/
def freeArm (x : V) (Λ Δ : Finset V) : ℝ :=
  chance (freeBox J q hq Δ) fun A ↦ ∃ y z : Δ, y.val = x ∧ z.val ∉ Λ ∧ (boxNet Δ).Linked A y z

/-- The probability that `x` is joined to the outside, in the wired law on `Λ`. -/
def wiredArm (x : V) (Λ : Finset V) : ℝ :=
  chance (wiredBox J q hq Λ) fun A ↦ ∃ y : Λ, y.val = x ∧ (wiredBoxNet Λ).Linked A (some y) none

/-- The probability of an infinite cluster at `x` in the free measure: first the finite volume
increases to the whole graph, then the set `Λ` that the cluster has to leave. This is a definition
through finite volumes. That it equals the probability in the infinite-volume measure is standard,
but it is not proved here. -/
def freeTheta (x : V) : ℝ :=
  ⨅ Λ : {Λ : Finset V // x ∈ Λ}, ⨆ Δ : {Δ : Finset V // Λ.val ⊆ Δ}, freeArm J q hq x Λ Δ

/-- The probability of an infinite cluster at `x` in the wired measure, also defined through finite
volumes. That it equals the probability in the infinite-volume measure is standard, but it is not
proved here. -/
def wiredTheta (x : V) : ℝ := ⨅ Λ : {Λ : Finset V // x ∈ Λ}, wiredArm J q hq x Λ

variable {J q}

/-! ## Boxes inside boxes -/

section Boxes
variable {Λ Δ : Finset V}

/-- The activities of the wired graph for the couplings `w` to the outside. -/
def boxAct (J : Sym2 V → ℝ≥0) (w : V → ℝ) (Λ : Finset V) : Λ.sym2 ⊕ Λ → ℝ :=
  Sum.elim (fun e ↦ Real.exp (J e) - 1) fun y ↦ Real.exp (w y) - 1

theorem boxAct_nonneg {w : V → ℝ} (hw : ∀ y, 0 ≤ w y) (e : Λ.sym2 ⊕ Λ) : 0 ≤ boxAct J w Λ e := by
  rcases e with e | y
  · exact sub_nonneg.mpr (Real.one_le_exp (J e).coe_nonneg)
  · exact sub_nonneg.mpr (Real.one_le_exp (hw y))

/-- The connection from `x` to the outside. -/
def ToOutside (x : V) (Λ : Finset V) (A : Finset (Λ.sym2 ⊕ Λ)) : Prop :=
  ∃ y : Λ, y.val = x ∧ (wiredBoxNet Λ).Linked A (some y) none

theorem ends_eq (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

/-- The inclusion of the edges of a smaller box. -/
def boxIncl (h : Λ ⊆ Δ) (e : Λ.sym2) : Δ.sym2 := ⟨e.val, sym2_mono h e.property⟩

theorem lumps_box (h : Λ ⊆ Δ) : Lumps (boxNet Λ) (boxNet Δ) (fun x ↦ ⟨x.val, h x.property⟩)
    fun e ↦ some (boxIncl h e) where
  inj x y hxy := Subtype.ext (congrArg (fun x : Δ ↦ x.val) hxy)
  loop e he := absurd he (by simp)
  ends e e' he := by
    obtain rfl := Option.some.inj he
    exact .inl ⟨rfl, rfl⟩

/-- The probability in the free law increases with the volume, so the supremum in `freeTheta` is
a limit. -/
theorem freeArm_mono (hq : 1 ≤ q) (x : V) (Λ : Finset V) :
    Monotone (freeArm J q (zero_lt_one.trans_le hq) x Λ) := by
  intro Δ Δ' hΔ
  have hq₀ := zero_lt_one.trans_le hq
  have hv : ∀ (Δ : Finset V) (e : Δ.sym2), 0 ≤ Real.exp (J e) - 1 := fun Δ e ↦
    sub_nonneg.mpr (Real.one_le_exp (J e).coe_nonneg)
  let P : ∀ Δ : Finset V, Finset Δ.sym2 → Prop := fun Δ A ↦
    ∃ y z : Δ, y.val = x ∧ z.val ∉ Λ ∧ (boxNet Δ).Linked A y z
  have hP : Monotone (P Δ') := fun A B hAB ⟨y, z, hy, hz, hl⟩ ↦
    ⟨y, z, hy, hz, linked_mono _ _ hAB hl⟩
  have hL := lumps_box hΔ
  have hle : lumpAct (fun e ↦ some (boxIncl hΔ e)) (fun e : Δ.sym2 ↦ Real.exp (J e) - 1) univ ≤
      fun e : Δ'.sym2 ↦ Real.exp (J e) - 1 := by
    intro e'
    by_cases he : ∃ e, boxIncl hΔ e = e'
    · obtain ⟨e, rfl⟩ := he
      rw [lumpAct_exp {e} fun f ↦ ?_, sum_singleton]
      · exact le_rfl
      · rw [mem_singleton, Option.some.injEq]
        exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (congrArg (fun x : Δ'.sym2 ↦ x.val) h)⟩
    · rw [lumpAct_exp ∅ fun f ↦ ?_, sum_empty, Real.exp_zero, sub_self]
      · exact hv Δ' e'
      · exact ⟨fun h ↦ absurd h (notMem_empty f), fun h ↦ absurd ⟨f, Option.some.inj h⟩ he⟩
  calc chance (freeBox J q hq₀ Δ) (P Δ) ≤
        chance (freeBox J q hq₀ Δ) fun A ↦ P Δ' (lump (fun e ↦ some (boxIncl hΔ e)) A) :=
        chance_mono _ fun A ⟨y, z, hy, hz, hl⟩ ↦ ⟨⟨y, hΔ y.property⟩, ⟨z, hΔ z.property⟩, hy, hz,
          hL.linked_of hl⟩
    _ = _ := hL.chance_eq (hv Δ) hq₀ (P Δ')
    _ ≤ _ := chance_fk_mono _ (hv Δ') hle hq hP

/-- The vertex of the smaller wired box. Outside `Λ` it is `none`. -/
def inBox (Λ : Finset V) {Δ : Finset V} (o : Option Δ) : Option Λ :=
  o.bind fun z ↦ if h : z.val ∈ Λ then some ⟨z.val, h⟩ else none

theorem inBox_some {z : Δ} (h : z.val ∈ Λ) : inBox Λ (some z) = some ⟨z.val, h⟩ :=
  dite_eq_left h

theorem inBox_some_of_not {z : Δ} (h : z.val ∉ Λ) : inBox Λ (some z) = none := dite_eq_right h

theorem inBox_eq_some {o : Option Δ} {a : Λ} :
    inBox Λ o = some a ↔ ∃ z : Δ, o = some z ∧ z.val = a.val := by
  constructor
  · intro h
    rcases o with _ | z
    · exact absurd h (by simp [inBox])
    · by_cases hz : z.val ∈ Λ
      · rw [inBox_some hz] at h
        exact ⟨z, rfl, congrArg Subtype.val (Option.some.inj h)⟩
      · rw [inBox_some_of_not hz] at h
        exact absurd h (by simp)
  · rintro ⟨z, rfl, hz⟩
    rw [inBox_some (hz ▸ a.property)]
    exact congrArg some (Subtype.ext hz)

/-- The vertices outside `Λ`, together with `none`. -/
def outBox (Λ Δ : Finset V) : Set (Option Δ) := {o | inBox Λ o = none}

/-- The edge of the smaller wired box that replaces an edge of the larger one. -/
def boxEdge (Λ : Finset V) {Δ : Finset V} : Δ.sym2 ⊕ Δ → Option (Λ.sym2 ⊕ Λ)
  | .inl e => if h : e.val ∈ Λ.sym2 then some (.inl ⟨e.val, h⟩) else
      ((inBox Λ (some ((boxNet Δ).src e))).or (inBox Λ (some ((boxNet Δ).dst e)))).map .inr
  | .inr y => (inBox Λ (some y)).map .inr

theorem lumps_wired (Λ Δ : Finset V) : Lumps ((wiredBoxNet Δ).wireSet (outBox Λ Δ)) (wiredBoxNet Λ)
    (fun o ↦ o.bind fun o ↦ inBox Λ o.val) (boxEdge Λ) := by
  have hψ : ∀ o : Option Δ, (if h : o ∈ outBox Λ Δ then none else
      some (⟨o, h⟩ : {o // o ∉ outBox Λ Δ})).bind (fun o ↦ inBox Λ o.val) = inBox Λ o := by
    intro o
    split_ifs with h
    · exact h.symm
    · rfl
  have hmem : ∀ e : Δ.sym2, e.val ∈ Λ.sym2 ↔
      ((boxNet Δ).src e).val ∈ Λ ∧ ((boxNet Δ).dst e).val ∈ Λ := by
    intro e
    conv_lhs => rw [← ends_eq e.val]
    exact mk_mem_sym2_iff
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact absurd h.symm hb
    · exact absurd h ha
    · change inBox Λ a = inBox Λ b at h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
      obtain ⟨z, rfl, hz⟩ := inBox_eq_some.mp hc
      obtain ⟨z', rfl, hz'⟩ := inBox_eq_some.mp (h ▸ hc)
      have : z = z' := Subtype.ext (hz.trans hz'.symm)
      subst this
      rfl
  · -- Both ends of an edge that is dropped are outside.
    have hloop : ∀ a b : Option Δ, inBox Λ a = none → inBox Λ b = none →
        (if h : a ∈ outBox Λ Δ then none else some (⟨a, h⟩ : {o // o ∉ outBox Λ Δ})) =
          if h : b ∈ outBox Λ Δ then none else some ⟨b, h⟩ := fun a b ha hb ↦ by
      rw [dite_eq_left (show a ∈ outBox Λ Δ from ha), dite_eq_left (show b ∈ outBox Λ Δ from hb)]
    rintro (e | y) he
    · rw [boxEdge] at he
      split_ifs at he
      rw [Option.map_eq_none_iff, Option.or_eq_none_iff] at he
      exact hloop _ _ he.1 he.2
    · exact hloop _ _ (Option.map_eq_none_iff.mp he) rfl
  · intro e e' he
    change ((if h : (wiredBoxNet Δ).src e ∈ outBox Λ Δ then none else
        some (⟨(wiredBoxNet Δ).src e, h⟩ : {o // o ∉ outBox Λ Δ})).bind (fun o ↦ inBox Λ o.val) =
          _ ∧ (if h : (wiredBoxNet Δ).dst e ∈ outBox Λ Δ then none else
        some (⟨(wiredBoxNet Δ).dst e, h⟩ : {o // o ∉ outBox Λ Δ})).bind (fun o ↦ inBox Λ o.val) =
          _) ∨ ((if h : (wiredBoxNet Δ).src e ∈ outBox Λ Δ then none else
        some (⟨(wiredBoxNet Δ).src e, h⟩ : {o // o ∉ outBox Λ Δ})).bind (fun o ↦ inBox Λ o.val) =
          _ ∧ (if h : (wiredBoxNet Δ).dst e ∈ outBox Λ Δ then none else
        some (⟨(wiredBoxNet Δ).dst e, h⟩ : {o // o ∉ outBox Λ Δ})).bind (fun o ↦ inBox Λ o.val) =
          _)
    rw [hψ, hψ]
    rcases e with e | y
    · rw [boxEdge] at he
      split_ifs at he with h
      · obtain rfl := Option.some.inj he
        obtain ⟨hs, hd⟩ := (hmem e).mp h
        exact .inl ⟨inBox_some hs, inBox_some hd⟩
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
        by_cases hs : ((boxNet Δ).src e).val ∈ Λ
        · have hd : ((boxNet Δ).dst e).val ∉ Λ := fun hd ↦ h ((hmem e).mpr ⟨hs, hd⟩)
          rw [inBox_some hs, Option.some_or] at ha
          exact .inl ⟨(inBox_some hs).trans ha, inBox_some_of_not hd⟩
        · rw [inBox_some_of_not hs, Option.none_or] at ha
          exact .inr ⟨inBox_some_of_not hs, ha⟩
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
      exact .inl ⟨ha, rfl⟩

/-- The activities after the edges to the outside are combined. -/
theorem lumpAct_wired (hΛ : Λ ⊆ Δ) (w : V → ℝ) :
    lumpAct (boxEdge Λ) (boxAct J w Δ) univ =
      boxAct J (fun y ↦ w y + ∑ z ∈ Δ \ Λ, (J s(y, z) : ℝ)) Λ := by
  have hedge : ∀ e : Δ.sym2, e.val = s(((boxNet Δ).src e).val, ((boxNet Δ).dst e).val) :=
    fun e ↦ (ends_eq e.val).symm
  have hact : boxAct J w Δ = fun e ↦ Real.exp (Sum.elim (fun e : Δ.sym2 ↦ (J e.val : ℝ))
      (fun y : Δ ↦ w y.val) e) - 1 := by
    funext e
    rcases e with e | y <;> rfl
  rw [hact]
  funext e'
  rcases e' with e' | a
  · rw [lumpAct_exp {.inl (boxIncl hΛ e')} fun e ↦ ?_, sum_singleton]
    · rfl
    · rw [mem_singleton]
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · rw [he, boxEdge]
        exact dite_eq_left e'.property
      · rcases e with e | y
        · rw [boxEdge] at he
          split_ifs at he with h
          · obtain rfl := Sum.inl.inj (Option.some.inj he)
            rfl
          · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp he
            exact absurd h (by simp)
        · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp he
          exact absurd h (by simp)
  · have hy : ∀ y : Δ, y ∈ ({⟨a.val, hΛ a.property⟩} : Finset Δ) ↔
        boxEdge Λ (.inr y) = some (.inr a) := by
      intro y
      rw [mem_singleton]
      constructor
      · rintro rfl
        rw [boxEdge, inBox_some (z := ⟨a.val, hΛ a.property⟩) a.property]
        rfl
      · intro he
        obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp he
        obtain ⟨z, hz, hzb⟩ := inBox_eq_some.mp hb
        obtain rfl := Option.some.inj hz
        exact Subtype.ext (hzb.trans (congrArg Subtype.val (Sum.inr.inj h)))
    rw [lumpAct_exp ((univ.filter fun e : Δ.sym2 ↦ boxEdge Λ (.inl e) = some (.inr a)).disjSum
      {⟨a.val, hΛ a.property⟩}) fun e ↦ ?_, sum_disjSum, sum_singleton, add_comm]
    swap
    · rcases e with e | y
      · rw [inl_mem_disjSum, mem_filter]
        exact ⟨And.right, fun h ↦ ⟨mem_univ e, h⟩⟩
      · rw [inr_mem_disjSum]
        exact hy y
    refine congrArg (fun r ↦ Real.exp (w a.val + r) - 1) ?_
    symm
    refine sum_bij (fun z hz ↦ ⟨s(a.val, z), mk_mem_sym2_iff.mpr ⟨hΛ a.property,
      (mem_sdiff.mp hz).1⟩⟩) (fun z hz ↦ ?_) (fun z _ z' _ h ↦ ?_) (fun e he ↦ ?_)
      fun z _ ↦ rfl
    · obtain ⟨hzΔ, hzΛ⟩ := mem_sdiff.mp hz
      set e : Δ.sym2 := ⟨s(a.val, z), _⟩
      have hne : e.val ∉ Λ.sym2 := fun h ↦ hzΛ (mk_mem_sym2_iff.mp h).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [boxEdge, dite_eq_right hne]
      have he : s(a.val, z) = s(((boxNet Δ).src e).val, ((boxNet Δ).dst e).val) := hedge e
      rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [inBox_some (h₁ ▸ a.property), Option.some_or]
        exact congrArg (fun b : Λ ↦ some (Sum.inr b : Λ.sym2 ⊕ Λ)) (Subtype.ext h₁.symm)
      · rw [inBox_some_of_not (h₂ ▸ hzΛ), Option.none_or, inBox_some (h₁ ▸ a.property)]
        exact congrArg (fun b : Λ ↦ some (Sum.inr b : Λ.sym2 ⊕ Λ)) (Subtype.ext h₁.symm)
    · have h' : s(a.val, z) = s(a.val, z') := congrArg (fun e : Δ.sym2 ↦ e.val) h
      exact Sym2.congr_right.mp h'
    · have he := (mem_filter.mp he).2
      rw [boxEdge] at he
      split_ifs at he with h
      · exact absurd (Option.some.inj he) (by simp)
      obtain ⟨b, hb, hba⟩ := Option.map_eq_some_iff.mp he
      obtain rfl := Sum.inr.inj hba
      have hnot : ¬ (((boxNet Δ).src e).val ∈ Λ ∧ ((boxNet Δ).dst e).val ∈ Λ) := fun h' ↦
        h (by rw [hedge e]; exact mk_mem_sym2_iff.mpr h')
      by_cases hs : ((boxNet Δ).src e).val ∈ Λ
      · rw [inBox_some hs, Option.some_or] at hb
        have hbs : ((boxNet Δ).src e).val = b.val := congrArg Subtype.val (Option.some.inj hb)
        refine ⟨((boxNet Δ).dst e).val, mem_sdiff.mpr ⟨((boxNet Δ).dst e).property,
          fun hd ↦ hnot ⟨hs, hd⟩⟩, Subtype.ext ?_⟩
        change s(b.val, _) = e.val
        rw [← hbs]
        exact (hedge e).symm
      · rw [inBox_some_of_not hs, Option.none_or] at hb
        obtain ⟨z, hz, hzb⟩ := inBox_eq_some.mp hb
        obtain rfl := Option.some.inj hz
        refine ⟨((boxNet Δ).src e).val, mem_sdiff.mpr ⟨((boxNet Δ).src e).property, hs⟩,
          Subtype.ext ?_⟩
        change s(b.val, _) = e.val
        rw [← hzb, Sym2.eq_swap]
        exact (hedge e).symm

/-- In the graph with the outside of `Λ` wired, the vertex `x` is joined to the outside if and
only if it is so in the wired box. -/
theorem toOutside_lump {x : V} (hx : x ∈ Λ) (hΛ : Λ ⊆ Δ) (A : Finset (Δ.sym2 ⊕ Δ)) :
    ToOutside x Λ (lump (boxEdge Λ) A) ↔
      (wiredBoxNet Δ).Joined {some ⟨x, hΛ hx⟩} (outBox Λ Δ) A := by
  have hL := lumps_wired Λ Δ
  have hxo : (some ⟨x, hΛ hx⟩ : Option Δ) ∉ outBox Λ Δ := fun h ↦ by
    have h : inBox Λ (some (⟨x, hΛ hx⟩ : Δ)) = none := h
    rw [inBox_some hx] at h
    exact absurd h (by simp)
  have h₁ : ToOutside x Λ (lump (boxEdge Λ) A) ↔
      ((wiredBoxNet Δ).wireSet (outBox Λ Δ)).Linked A (some ⟨_, hxo⟩) none := by
    rw [← hL.linked_iff]
    change _ ↔ (wiredBoxNet Λ).Linked _ (inBox Λ (some ⟨x, hΛ hx⟩)) none
    rw [inBox_some hx]
    exact ⟨fun ⟨y, hy, h⟩ ↦ (Subtype.ext hy : y = ⟨x, hx⟩) ▸ h, fun h ↦ ⟨_, rfl, h⟩⟩
  rw [h₁, linked_wireSet_none hxo]
  exact ⟨fun ⟨z, hz, hzT⟩ ↦ ⟨_, rfl, z, hzT, mem_cluster.mp hz⟩,
    fun ⟨y, hy, z, hzT, h⟩ ↦ ⟨z, mem_cluster.mpr ((show y = _ from hy) ▸ h), hzT⟩⟩

/-- The law with the outside of `Λ` wired is the law on the wired box, with new couplings to the
outside. -/
theorem chance_wire_box {x : V} (hx : x ∈ Λ) (hΛ : Λ ⊆ Δ) {w : V → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hq : 0 < q) : chance (((wiredBoxNet Δ).wireSet (outBox Λ Δ)).fk (boxAct J w Δ)
        (boxAct_nonneg hw) q hq) ((wiredBoxNet Δ).Joined {some ⟨x, hΛ hx⟩} (outBox Λ Δ)) =
      chance ((wiredBoxNet Λ).fk (boxAct J (fun y ↦ w y + ∑ z ∈ Δ \ Λ, (J s(y, z) : ℝ)) Λ)
        (boxAct_nonneg fun y ↦ add_nonneg (hw y) (sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _))
          q hq) (ToOutside x Λ) := by
  have h := (lumps_wired Λ Δ).chance_eq (boxAct_nonneg (J := J) hw) hq (ToOutside x Λ)
  simp only [lumpAct_wired hΛ] at h
  rw [← h]
  exact congrArg _ (funext fun A ↦ propext (toOutside_lump hx hΛ A).symm)

end Boxes

/-- The couplings to the outside, split at a larger box. -/
theorem tsum_split (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) {Λ Δ : Finset V} (h : Λ ⊆ Δ)
    (y : V) : ∑' z : {z // z ∉ Δ}, (J s(y, z.val) : ℝ) + ∑ z ∈ Δ \ Λ, (J s(y, z) : ℝ) =
      ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ) := by
  have h₁ := (hJ y).sum_add_tsum_subtype_compl Δ
  have h₂ := (hJ y).sum_add_tsum_subtype_compl Λ
  have h₃ := sum_sdiff (f := fun z ↦ (J s(y, z) : ℝ)) h
  linarith

/-- The probability in the wired law decreases, so `wiredTheta` is a limit. -/
theorem wiredArm_anti (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 1 ≤ q) {x : V}
    {Λ Δ : Finset V} (hx : x ∈ Λ) (h : Λ ⊆ Δ) :
    wiredArm J q (zero_lt_one.trans_le hq) x Δ ≤
      wiredArm J q (zero_lt_one.trans_le hq) x Λ := by
  have hq₀ := zero_lt_one.trans_le hq
  have hw : ∀ (Λ : Finset V) (y : V), 0 ≤ ∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ) :=
    fun Λ y ↦ tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  have hP : Monotone ((wiredBoxNet Δ).Joined {some ⟨x, h hx⟩} (outBox Λ Δ)) :=
    fun A B hAB ⟨y, hy, z, hz, hl⟩ ↦ ⟨y, hy, z, hz, linked_mono _ _ hAB hl⟩
  have h₁ := chance_wire_box (J := J) hx h (hw Δ) hq₀
  simp only [tsum_split hJ h] at h₁
  calc wiredArm J q hq₀ x Δ ≤ chance ((wiredBoxNet Δ).fk (boxAct J _ Δ)
        (boxAct_nonneg (hw Δ)) q hq₀) ((wiredBoxNet Δ).Joined {some ⟨x, h hx⟩} (outBox Λ Δ)) :=
        chance_mono _ fun A ⟨y, hy, hl⟩ ↦
          ⟨some y, congrArg some (Subtype.ext hy), none, rfl, hl⟩
    _ ≤ _ := chance_le_wire (boxAct_nonneg (hw Δ)) hq (outBox Λ Δ) hP
    _ = _ := h₁

/-! ## The limit -/

/-- The probability in the wired box is continuous in the couplings to the outside. -/
theorem tendsto_chance_box {ι : Type*} {l : Filter ι} {Λ : Finset V} {w : ι → V → ℝ} {w' : V → ℝ}
    (hw : ∀ i y, 0 ≤ w i y) (hw' : ∀ y, 0 ≤ w' y) (h : ∀ y, Tendsto (w · y) l (𝓝 (w' y)))
    (hq : 0 < q) (P : Finset (Λ.sym2 ⊕ Λ) → Prop) :
    Tendsto (fun i ↦ chance ((wiredBoxNet Λ).fk (boxAct J (w i) Λ) (boxAct_nonneg (hw i)) q hq) P)
      l (𝓝 (chance ((wiredBoxNet Λ).fk (boxAct J w' Λ) (boxAct_nonneg hw') q hq) P)) := by
  have hact : ∀ e, Tendsto (fun i ↦ boxAct J (w i) Λ e) l (𝓝 (boxAct J w' Λ e)) := by
    rintro (e | y)
    · exact tendsto_const_nhds
    · exact ((Real.continuous_exp.tendsto _).comp (h y)).sub_const 1
  have hmass : ∀ A, Tendsto (fun i ↦ (wiredBoxNet Λ).fkMass (boxAct J (w i) Λ) q A) l
      (𝓝 ((wiredBoxNet Λ).fkMass (boxAct J w' Λ) q A)) := fun A ↦
    (tendsto_finsetProd _ fun e _ ↦ hact e).mul_const _
  simp only [chance_eq]
  exact (tendsto_finsetSum _ fun A _ ↦ (hmass A).mul_const _).div
    (tendsto_finsetSum _ fun A _ ↦ hmass A)
    ((wiredBoxNet Λ).fk (boxAct J w' Λ) (boxAct_nonneg hw') q hq).pos.ne'

/-- The free box inside the graph with one more vertex. -/
theorem lumps_free (Δ : Finset V) : Lumps (boxNet Δ) (wiredBoxNet Δ) some fun e ↦ some (.inl e) where
  inj := Option.some_injective _
  loop e he := absurd he (by simp)
  ends e e' he := by
    obtain rfl := Option.some.inj he
    exact .inl ⟨rfl, rfl⟩

theorem lumpAct_free (Δ : Finset V) : lumpAct (fun e : Δ.sym2 ↦ some (.inl e : Δ.sym2 ⊕ Δ))
    (fun e ↦ Real.exp (J e) - 1) univ = boxAct J (fun _ ↦ 0) Δ := by
  funext e'
  rcases e' with e | y
  · rw [lumpAct_exp {e} fun f ↦ ?_, sum_singleton]
    · rfl
    · rw [mem_singleton, Option.some.injEq, Sum.inl.injEq]
  · rw [lumpAct_exp ∅ fun f ↦ ?_, sum_empty]
    · rfl
    · exact ⟨fun h ↦ absurd h (notMem_empty f), fun h ↦ absurd (Option.some.inj h) (by simp)⟩

/-- The free box is the wired box without couplings to the outside. -/
theorem chance_le_freeArm {x : V} {Λ Δ : Finset V} (hx : x ∈ Λ) (hΛ : Λ ⊆ Δ) (hq : 0 < q) :
    chance ((wiredBoxNet Δ).fk (boxAct J (fun _ ↦ 0) Δ) (boxAct_nonneg fun _ ↦ le_rfl) q hq)
        ((wiredBoxNet Δ).Joined {some ⟨x, hΛ hx⟩} (outBox Λ Δ)) ≤ freeArm J q hq x Λ Δ := by
  have hL := lumps_free Δ
  have h := hL.chance_eq (fun e ↦ sub_nonneg.mpr (Real.one_le_exp (J e.val).coe_nonneg)) hq
    ((wiredBoxNet Δ).Joined {some ⟨x, hΛ hx⟩} (outBox Λ Δ))
  simp only [lumpAct_free] at h
  rw [← h]
  refine chance_mono _ fun A ⟨y, hy, z, hz, hl⟩ ↦ ?_
  obtain rfl : y = some ⟨x, hΛ hx⟩ := hy
  rcases z with _ | z
  · -- The vertex `none` is isolated.
    have := (wiredBoxNet Δ).eq_of_compatible _ (σ := Option.isSome) (fun e he ↦ ?_) hl
    · exact absurd this (by simp)
    · obtain ⟨f, -, hf⟩ := mem_lump.mp he
      obtain rfl := Option.some.inj hf
      rfl
  · refine ⟨_, z, rfl, fun hzΛ ↦ ?_, hL.linked_iff.mp hl⟩
    have hz : inBox Λ (some z) = none := hz
    rw [inBox_some hzΛ] at hz
    exact absurd hz (by simp)

/-- An arm in the wired box `Λ` is a limit of arms in large free boxes with the outside of `Λ`
wired. So a comparison of free and wired boundary conditions passes to the limit. -/
theorem mul_wiredArm_le (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 0 < q) {x : V}
    {Λ : Finset V} (hx : x ∈ Λ) {c : ℝ} (h : ∀ Δ (hΛ : Λ ⊆ Δ),
      c * chance (((wiredBoxNet Δ).wireSet (outBox Λ Δ)).fk (boxAct J (fun _ ↦ 0) Δ)
          (boxAct_nonneg fun _ ↦ le_rfl) q hq)
            ((wiredBoxNet Δ).Joined {some ⟨x, hΛ hx⟩} (outBox Λ Δ)) ≤
        chance ((wiredBoxNet Δ).fk (boxAct J (fun _ ↦ 0) Δ) (boxAct_nonneg fun _ ↦ le_rfl) q hq)
          ((wiredBoxNet Δ).Joined {some ⟨x, hΛ hx⟩} (outBox Λ Δ))) :
    c * wiredArm J q hq x Λ ≤ ⨆ Δ : {Δ : Finset V // Λ ⊆ Δ}, freeArm J q hq x Λ Δ.val := by
  have hbdd : BddAbove (Set.range fun Δ : {Δ : Finset V // Λ ⊆ Δ} ↦ freeArm J q hq x Λ Δ.val) :=
    ⟨1, Set.forall_mem_range.mpr fun Δ ↦ chance_le_one _ _⟩
  -- The couplings to the outside inside a large box.
  let w : Finset V → V → ℝ := fun Δ y ↦ 0 + ∑ z ∈ Δ \ Λ, (J s(y, z) : ℝ)
  have hw : ∀ Δ y, 0 ≤ w Δ y := fun Δ y ↦
    add_nonneg le_rfl (sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
  have hlim : ∀ y, Tendsto (w · y) atTop (𝓝 (∑' z : {z // z ∉ Λ}, (J s(y, z.val) : ℝ))) := by
    intro y
    have h₁ : Tendsto (fun Δ : Finset V ↦ ∑ z ∈ Δ, (J s(y, z) : ℝ) - ∑ z ∈ Λ, (J s(y, z) : ℝ))
        atTop (𝓝 (∑' z, (J s(y, z) : ℝ) - ∑ z ∈ Λ, (J s(y, z) : ℝ))) :=
      (hJ y).hasSum.sub_const _
    have h₂ := (hJ y).sum_add_tsum_subtype_compl Λ
    rw [← h₂, add_sub_cancel_left] at h₁
    refine h₁.congr' (eventually_atTop.mpr ⟨Λ, fun Δ hΔ ↦ ?_⟩)
    have h₃ := sum_sdiff (f := fun z ↦ (J s(y, z) : ℝ)) hΔ
    change _ = 0 + _
    linarith
  have hT := (tendsto_chance_box (J := J) hw (fun y ↦ tsum_nonneg fun _ ↦ NNReal.coe_nonneg _)
    hlim hq (ToOutside x Λ)).const_mul c
  refine le_of_tendsto hT (eventually_atTop.mpr ⟨Λ, fun Δ hΔ ↦ ?_⟩)
  refine le_trans ?_ (le_ciSup hbdd ⟨Δ, hΔ⟩)
  refine le_trans ?_ (chance_le_freeArm hx hΔ hq)
  rw [← chance_wire_box hx hΔ (fun _ ↦ le_rfl) hq]
  exact h Δ hΔ

/-- On every graph with summable couplings, percolation in the wired measure implies percolation
in the free measure, with a constant that depends only on `q < 2`. -/
theorem wiredTheta_le (hJ : ∀ x, Summable fun y ↦ (J s(x, y) : ℝ)) (hq : 1 ≤ q) (hq₂ : q < 2)
    (x : V) :
    ((2 - q) / 500) ^ 2 * wiredTheta J q (zero_lt_one.trans_le hq) x ≤
      freeTheta J q (zero_lt_one.trans_le hq) x := by
  have hq₀ := zero_lt_one.trans_le hq
  set t := (2 - q) / 500
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  have hbelow : BddBelow (Set.range fun Λ : {Λ : Finset V // x ∈ Λ} ↦ wiredArm J q hq₀ x Λ.val) :=
    ⟨0, Set.forall_mem_range.mpr fun Λ ↦ chance_nonneg _ _⟩
  have : Nonempty {Λ : Finset V // x ∈ Λ} := ⟨⟨{x}, mem_singleton_self x⟩⟩
  refine le_ciInf fun ⟨Λ, hx⟩ ↦ ?_
  refine (mul_le_mul_of_nonneg_left (ciInf_le hbelow ⟨Λ, hx⟩) ht).trans ?_
  exact mul_wiredArm_le hJ hq₀ hx fun Δ _ ↦
    fk_joined_ge (boxAct_nonneg fun _ ↦ le_rfl) hq hq₂ _ _

end StatMech.Network
