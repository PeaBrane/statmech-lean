module

public import StatMech.FK.Tiles.Joint
public import StatMech.FK.Tiles.TipWitness

/-!
# Copying complete walls in a diagonal extraction

The two banks and the first vacant edge beyond each end stay on the retained side.
Reflecting the wall reverses the order on a bank, so the corresponding tip is on the
opposite bank. The resulting placement accounts for unmarked slits as well as marks.
The choices of strings and marked steps in the two children are separate.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} {D E A B : Diagram M} {k l : ZMod M} {p q : Flag M → Prop} {f : Flag M}

/-- Retained flags miss their images, and the unit neighborhood of each retained wall
flag is retained too. This includes the opposite bank and the two longitudinal neighbors. -/
structure WallRegion (k : ZMod M) (D : Diagram M) (p : Flag M → Prop) : Prop where
  apart : ∀ f, p f → ¬p (diagFlag k f)
  collar : ∀ f, D.wall f → p f → ∀ g, Near 1 f.1 g.1 → p g

/-- On the retained side, both copies agree with the parent wall, including gaps.
All child wall flags are accounted for and the bases and polarities are copied. -/
structure WallSide (k : ZMod M) (D E : Diagram M) (p : Flag M → Prop) : Prop
    extends WallRegion k D p where
  patch : ∀ f, p f → E.wall f = D.wall f ∧ E.wall (diagFlag k f) = D.wall f
  cover : ∀ f, E.wall f → p f ∨ p (diagFlag k f)
  paint : ∀ f, D.wall f → p f →
    E.base f = D.base f ∧ E.high f = D.high f ∧
    E.base (diagFlag k f) = D.base f ∧ E.high (diagFlag k f) = D.high f

/-- Put a retained wall and its reflection on a child with the specified strings and
marked steps. Free flags outside both regions remain free. -/
def copyWalls (D : Diagram M) (k : ZMod M) (p : Flag M → Prop) (seed : Diagram M) : Diagram M where
  wall f := if p f then D.wall f else if p (diagFlag k f) then D.wall (diagFlag k f) else false
  base f := if p f then D.base f else D.base (diagFlag k f)
  high f := if p f then D.high f else D.high (diagFlag k f)
  string := seed.string
  source := seed.source

theorem WallRegion.copies (h : WallRegion k D p) (seed : Diagram M) :
    WallSide k D (D.copyWalls k p seed) p := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro f hf
    simp [copyWalls, hf, h.apart f hf, diagFlag_involutive k f]
  · intro f hf
    by_cases hp : p f
    · exact Or.inl hp
    right
    by_contra hg
    simp [copyWalls, hp, hg] at hf
  · intro f _ hf
    simp [copyWalls, hf, h.apart f hf, diagFlag_involutive k f]

private theorem opp_near (f : Flag M) : Near 1 f.1 (opp f).1 := by
  refine ⟨_, _, ?_, ?_, rfl⟩ <;> rcases dir_cases f.2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
    rw [e] <;> simp

/-- A reflected last flag lies on the other bank. -/
def diagTip (k : ZMod M) (f : Flag M) : Flag M := opp (diagFlag k f)

theorem diagTip_involutive (k : ZMod M) : Function.Involutive (diagTip k) := by
  intro f
  rw [diagTip, diagTip, (BankReflection.diagonal k).swap, diagFlag_involutive k f, opp_opp]

namespace WallSide

theorem wall_iff (h : WallSide k D E p) (f : Flag M) :
    E.wall f ↔ (D.wall f ∧ p f) ∨ (D.wall (diagFlag k f) ∧ p (diagFlag k f)) := by
  constructor
  · intro hw
    rcases h.cover f hw with hp | hp
    · exact Or.inl ⟨(h.patch f hp).1.symm.trans hw, hp⟩
    · have he := (h.patch _ hp).2
      rw [diagFlag_involutive k f] at he
      exact Or.inr ⟨he.symm.trans hw, hp⟩
  · rintro (⟨hw, hp⟩ | ⟨hw, hp⟩)
    · exact (h.patch _ hp).1.trans hw
    · simpa only [diagFlag_involutive k f] using (h.patch _ hp).2.trans hw

theorem wall_opp (h : WallSide k D E p) (ho : ∀ g, D.wall (opp g) = D.wall g) (f : Flag M) :
    E.wall (opp f) = E.wall f := by
  have step (g) (hg : E.wall g) : E.wall (opp g) := by
    rw [h.wall_iff, (BankReflection.diagonal k).swap, ho, ho]
    exact ((h.wall_iff g).mp hg).imp
      (fun a ↦ ⟨a.1, h.collar _ a.1 a.2 _ (opp_near _)⟩)
      (fun a ↦ ⟨a.1, h.collar _ a.1 a.2 _ (opp_near _)⟩)
  exact Bool.eq_iff_iff.mpr ⟨fun hf ↦ by simpa only [opp_opp] using step _ hf, step f⟩

/-- Preservation on the whole tip neighborhood required by the cost witnesses. -/
theorem end_patch (h : WallSide k D E p) (hw : D.wall f) (hp : p f) :
    ∀ g ∈ [f, along f 1], E.wall g = D.wall g ∧ E.wall (diagFlag k g) = D.wall g := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact h.patch _ hp
  · exact h.patch _ (h.collar _ hw hp _ (near_along _ (by simp)))

/-- Follow a straight slit back from its last flag, including both vacant end edges. -/
theorem run_region (h : WallSide k D E p) {n : ℕ} (u : D.TipRun f n) (hp : p f)
    (i : ℤ) (hi : -(n : ℤ) - 1 ≤ i) (hi' : i ≤ 1) : p (along f i) := by
  have back (j : ℕ) (hj : j ≤ n + 1) : p (along f (-j)) := by
    induction j with
    | zero => simpa only [Nat.cast_zero, neg_zero, along_zero] using hp
    | succ j ih =>
      rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) + -1 by omega, ← along_add]
      exact h.collar _ (u.solid j (by omega)) (ih (by omega)) _ (near_along _ (by simp))
  by_cases hi₀ : i ≤ 0
  · simpa only [show -((-i).toNat : ℤ) = i by omega] using back (-i).toNat (by omega)
  simpa [show i = 1 by omega, along_zero] using
    h.collar _ (u.solid 0 (by omega)) (back 0 (by omega)) _ (near_along _ (x := 1) (by simp))

/-- Both copies have exactly the parent's length, including for an unmarked slit. -/
theorem runs (h : WallSide k D E p) (ho : ∀ g, D.wall (opp g) = D.wall g)
    {n : ℕ} (u : D.TipRun f n) (hp : p f) : E.TipRun f n ∧ E.TipRun (diagTip k f) n :=
  u.copies (.diagonal k) (h.wall_opp ho) fun i hi hi' ↦ h.patch _ (h.run_region u hp i hi hi')

variable [NeZero M]

/-- No tip is created at a join. Each tip in the child has exactly the indicated origin. -/
theorem tip_iff (h : WallSide k D E p) (ho : ∀ g, D.wall (opp g) = D.wall g) (f : Flag M) :
    f ∈ E.tipEnds ↔ (f ∈ D.tipEnds ∧ p f) ∨ (diagTip k f ∈ D.tipEnds ∧ p (diagTip k f)) := by
  have direct (g) (hw : D.wall g) (hp : p g) :
      (g ∈ E.tipEnds ↔ g ∈ D.tipEnds) ∧ (diagTip k g ∈ E.tipEnds ↔ g ∈ D.tipEnds) := by
    have h₁ := h.patch g hp
    have h₂ := h.patch _ (h.collar g hw hp _ (near_along g (x := 1) (by simp)))
    simp only [tipEnds, mem_filter, diagTip, (BankReflection.diagonal k).along_opp,
      h.wall_opp ho, h₁.1, h₁.2, h₂.1, h₂.2, mem_univ]
    simp
  constructor
  · intro ht
    rcases (h.wall_iff f).mp (mem_filter.mp ht).2.1 with ⟨hw, hp⟩ | ⟨hw, hp⟩
    · exact Or.inl ⟨(direct _ hw hp).1.mp ht, hp⟩
    · have hp' : p (diagTip k f) := h.collar _ hw hp _ (opp_near _)
      have hw' : D.wall (diagTip k f) := (ho _).trans hw
      exact Or.inr ⟨(direct _ hw' hp').2.mp (by rw [diagTip_involutive k f]; exact ht), hp'⟩
  · rintro (⟨ht, hp⟩ | ⟨ht, hp⟩)
    · exact (direct _ (mem_filter.mp ht).2.1 hp).1.mpr ht
    · simpa only [diagTip_involutive k f] using (direct _ (mem_filter.mp ht).2.1 hp).2.mpr ht

end WallSide

variable [NeZero M]

/-- All wall flags on both banks, including fragments with no mark. -/
def wallFlags (D : Diagram M) : Finset (Flag M) := univ.filter fun f ↦ D.wall f

/-- An exact, disjoint copy of a finite set of flags together with its image. -/
structure PairedFlags (m : Flag M → Flag M) (S T : Finset (Flag M)) : Prop where
  apart : Disjoint S (S.image m)
  exact_set : T = S ∪ S.image m

variable {m : Flag M → Flag M} {S T : Finset (Flag M)}

omit [NeZero M] in
private theorem PairedFlags.of_iff (hm : Function.Involutive m) (ha : ∀ f ∈ S, m f ∉ S)
    (he : ∀ f, f ∈ T ↔ f ∈ S ∨ m f ∈ S) : PairedFlags m S T := by
  constructor
  · refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨y, hys, rfl⟩ := mem_image.mp hy
    exact ha y hys hx
  · ext x
    rw [he, mem_union, mem_image]
    refine or_congr Iff.rfl ⟨fun h ↦ ⟨_, h, hm _⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [hm y]

omit [NeZero M] in
theorem PairedFlags.card (h : PairedFlags m S T) (hm : Function.Injective m) :
    T.card = 2 * S.card := by
  rw [h.exact_set, card_union_of_disjoint h.apart, card_image_of_injective _ hm, two_mul]

theorem WallSide.walls (h : WallSide k D E p) :
    PairedFlags (diagFlag k) (D.wallFlags.filter p) E.wallFlags := by
  refine .of_iff (diagFlag_involutive k) (fun f hf hg ↦ ?_) ?_
  · exact h.apart _ (mem_filter.mp hf).2 (mem_filter.mp hg).2
  · intro f
    simpa only [wallFlags, mem_filter, mem_univ, true_and] using h.wall_iff f

theorem WallSide.tips (h : WallSide k D E p) (ho : ∀ g, D.wall (opp g) = D.wall g) :
    PairedFlags (diagTip k) (D.tipEnds.filter p) E.tipEnds := by
  refine .of_iff (diagTip_involutive k) (fun f hf hg ↦ ?_) ?_
  · obtain ⟨ht, hp⟩ := mem_filter.mp hf
    have hpo := h.collar _ (mem_filter.mp ht).2.1 hp _ (opp_near f)
    have hno := h.apart _ hpo
    rw [(BankReflection.diagonal k).swap] at hno
    exact hno (mem_filter.mp hg).2
  · intro f
    simpa only [mem_filter] using h.tip_iff ho f

/-- Both regions use the same parent and complementary subsets of its wall. The
regions need not be complementary in the vacant band or at the far seams. -/
structure WallPair (k l : ZMod M) (D A B : Diagram M) (p q : Flag M → Prop) : Prop where
  left : WallSide k D A p
  right : WallSide l D B q
  partition : ∀ f, D.wall f → (q f ↔ ¬p f)

namespace WallPair

omit [NeZero M] in
private theorem count (h : WallPair k l D A B p q) {U V : Finset (Flag M)}
    {u v : Flag M → Flag M} (hs : ∀ f ∈ S, D.wall f) (hu : Function.Injective u)
    (hv : Function.Injective v) (ha : PairedFlags u (S.filter p) U)
    (hb : PairedFlags v (S.filter q) V) : U.card + V.card = 2 * S.card := by
  have he : S.filter q = S.filter (fun f ↦ ¬p f) := filter_congr fun f hf ↦ h.partition f (hs f hf)
  rw [ha.card hu, hb.card hv, ← mul_add, he, card_filter_add_card_filter_not]

/-- The weighted mean counts of all wall flags and all tips are preserved exactly. -/
theorem counts (h : WallPair k l D A B p q) (ho : ∀ g, D.wall (opp g) = D.wall g) :
    A.wallFlags.card + B.wallFlags.card = 2 * D.wallFlags.card ∧
      A.tipEnds.card + B.tipEnds.card = 2 * D.tipEnds.card :=
  ⟨h.count (fun _ hf ↦ (mem_filter.mp hf).2) (diagFlag_involutive k).injective
    (diagFlag_involutive l).injective h.left.walls h.right.walls,
    h.count (fun _ hf ↦ (mem_filter.mp hf).2.1) (diagTip_involutive k).injective
      (diagTip_involutive l).injective (h.left.tips ho) (h.right.tips ho)⟩

omit [NeZero M] in
/-- Each parent slit with free ends is retained by exactly one of the two regions
and has two copies of the same length there. -/
theorem runs (h : WallPair k l D A B p q) (ho : ∀ g, D.wall (opp g) = D.wall g)
    {n : ℕ} (u : D.TipRun f n) :
    (p f ∧ ¬q f ∧ A.TipRun f n ∧ A.TipRun (diagTip k f) n) ∨
    (q f ∧ ¬p f ∧ B.TipRun f n ∧ B.TipRun (diagTip l f) n) := by
  have hw : D.wall f := by simpa [along_zero] using u.solid 0 (by omega)
  have e := h.partition f hw
  by_cases hp : p f
  · exact Or.inl ⟨hp, fun hq ↦ e.mp hq hp, h.left.runs ho u hp⟩
  · exact Or.inr ⟨e.mpr hp, hp, h.right.runs ho u (e.mpr hp)⟩

end WallPair

/-- The two orientations supply equal numbers of terminal flags. The involution
across an occupied corner cancels contributions from the interior of a run. -/
theorem tipEnds_card (ho : ∀ g, D.wall (opp g) = D.wall g) :
    D.tipEnds.card = 2 * D.fragmentEnds.card := by
  let swapBank (f : Flag M) := if D.wall f ∧ D.wall (along f 1) then opp (along f 1) else f
  have inv : Function.Involutive swapBank := by
    intro f
    by_cases h : D.wall f ∧ D.wall (along f 1)
    · have rev : along (opp (along f 1)) 1 = opp f := by
        rw [along_opp_along, sub_self, along_zero]
      simp [swapBank, h.1, h.2, rev, ho, opp_opp]
    · simp [swapBank, h]
  let advance := (inv.toPerm swapBank).trans (Function.Involutive.toPerm opp opp_opp)
  let bank (f : Flag M) : ℕ := if D.wall f ∧ f.2.val < 2 then 1 else 0
  have step (f : Flag M) :
      (if f ∈ D.tipEnds then 1 else 0) + bank f =
        2 * (if f ∈ D.fragmentEnds then 1 else 0) + bank (advance f) := by
    change _ = _ + bank (opp (swapBank f))
    have e : (opp f).2.val < 2 ↔ ¬f.2.val < 2 :=
      (by decide : ∀ d : Fin 4, (d + 2).val < 2 ↔ ¬d.val < 2) f.2
    have eq : (along f 1).2 = f.2 := rfl
    cases hw : D.wall f
    · simp [bank, swapBank, fragmentEnds, tipEnds, hw, ho]
    cases hn : D.wall (along f 1)
    · simp [bank, swapBank, fragmentEnds, tipEnds, hw, hn, ho]
      split_ifs <;> omega
    · simp [bank, swapBank, fragmentEnds, tipEnds, hw, hn, opp_opp, eq]
  have total := sum_congr (s₁ := univ) rfl (fun f _ ↦ step f)
  simp only [sum_add_distrib, ← mul_sum, advance.sum_comp bank] at total
  simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using
    Nat.add_right_cancel total

/-- Counts of original straight fragments, using one bank per run with free ends. -/
theorem WallPair.fragment_count (h : WallPair k l D A B p q)
    (ho : ∀ g, D.wall (opp g) = D.wall g) :
    A.fragmentEnds.card + B.fragmentEnds.card = 2 * D.fragmentEnds.card := by
  have he := (h.counts ho).2
  rw [tipEnds_card (h.left.wall_opp ho), tipEnds_card (h.right.wall_opp ho), tipEnds_card ho] at he
  omega


/-- Signed height above the diagonal, with the sign reversed on the lower side. -/
def bandHeight (k : ZMod M) (lower : Bool) (t : Tile M) : ZMod M :=
  if lower then k - (t.2 - t.1) else t.2 - t.1 - k

/-- The open half, omitting both seams of the periodic square. -/
def bandHalf (k : ZMod M) (lower : Bool) (f : Flag M) : Prop :=
  0 < (bandHeight k lower f.1).val ∧ 2 * (bandHeight k lower f.1).val < M

/-- A sufficient margin for a full neighboring tile in either coordinate. -/
def bandInterior (k : ZMod M) (lower : Bool) (f : Flag M) : Prop :=
  2 < (bandHeight k lower f.1).val ∧ 2 * ((bandHeight k lower f.1).val + 2) < M

theorem bandHalf_apart (k : ZMod M) (lower : Bool) (f : Flag M) (hf : bandHalf k lower f) :
    ¬bandHalf k lower (diagFlag k f) := by
  have e : bandHeight k lower (diagFlag k f).1 = -bandHeight k lower f.1 := by
    cases lower <;> simp [bandHeight, diagFlag, diagCorner] <;> ring
  unfold bandHalf at *
  rw [e, ZMod.neg_val, ite_eq_right (ZMod.val_pos.mp hf.1)]
  omega

theorem bandInterior.near {lower : Bool} (h : bandInterior k lower f) {g : Flag M}
    (hn : Near 1 f.1 g.1) : bandHalf k lower g := by
  obtain ⟨a, b, ha, hb, hab⟩ := hn
  let d := if lower then a - b else b - a
  rw [abs_le] at ha hb
  have hd : -2 ≤ d ∧ d ≤ 2 := by unfold d; split <;> omega
  let x := bandHeight k lower f.1
  have he : bandHeight k lower g.1 = ((x.val : ℤ) + d : ℤ) := by
    rw [hab, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    cases lower <;> simp [x, bandHeight, move, d] <;> ring
  change 2 < x.val ∧ 2 * (x.val + 2) < M at h
  have hv : ((bandHeight k lower g.1).val : ℤ) = x.val + d := by
    rw [he, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold bandHalf
  omega

/-- A wall fits on one side with margin, outside the other side. The exclusion matters
on a torus where the two far seams can differ when the band has positive width. -/
def WallGap (D : Diagram M) (k l : ZMod M) : Prop :=
  ∀ f, D.wall f →
    (bandInterior k true f ∧ ¬bandHalf l false f) ∨ (bandInterior l false f ∧ ¬bandHalf k true f)

private theorem band_margin {z : ℤ} (hz : 2 < z) (hm : 2 * (z + 2) < (M : ℤ)) :
    (2 < (z : ZMod M).val ∧ 2 * ((z : ZMod M).val + 2) < M) ∧
      ¬(0 < (-(z : ZMod M)).val ∧ 2 * (-(z : ZMod M)).val < M) := by
  have he : ((z : ZMod M).val : ℤ) = z := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [ZMod.neg_val, ite_eq_right (ZMod.val_pos.mp (by omega))]
  omega

/-- Verify the periodic clearance from integer lifts of the wall heights. Each height
must miss the closed band by more than two and fit inside the opposite seam. -/
theorem WallGap.of_lifts {lo hi : ℤ} (hl : lo ≤ hi)
    (h : ∀ f, D.wall f → ∃ z : ℤ, (z : ZMod M) = f.1.2 - f.1.1 ∧
      (2 < lo - z ∨ 2 < z - hi) ∧ 2 * (hi - z + 2) < (M : ℤ) ∧ 2 * (z - lo + 2) < (M : ℤ)) :
    D.WallGap lo hi := by
  intro f hw
  obtain ⟨z, hz, hs, h₁, h₂⟩ := h f hw
  simp only [bandInterior, bandHalf, bandHeight, Bool.false_eq_true, ↓reduceIte, ← hz]
  rcases hs with hs | hs
  · left
    rw [show (z : ZMod M) - hi = -((hi - z : ℤ) : ZMod M) by push_cast; ring,
      ← Int.cast_sub]
    exact ⟨(band_margin (M := M) hs (by omega)).1, (band_margin (by omega) h₁).2⟩
  · right
    rw [show (lo : ZMod M) - z = -((z - lo : ℤ) : ZMod M) by push_cast; ring,
      ← Int.cast_sub]
    exact ⟨(band_margin (M := M) hs (by omega)).1, (band_margin (by omega) h₂).2⟩


/-- Build both physical wall arrays directly from the two diagonal levels. No
regularity or charge assumption on the remaining fields of the children is used. -/
theorem WallGap.copies (h : WallGap D k l) (a b : Diagram M) :
    WallPair k l D (D.copyWalls k (bandHalf k true) a) (D.copyWalls l (bandHalf l false) b)
      (bandHalf k true) (bandHalf l false) := by
  have hp : WallRegion k D (bandHalf k true) := by
    refine ⟨bandHalf_apart k true, ?_⟩
    intro f hw hf g hn
    rcases h f hw with h₁ | h₂
    · exact h₁.1.near hn
    · exact (h₂.2 hf).elim
  have hq : WallRegion l D (bandHalf l false) := by
    refine ⟨bandHalf_apart l false, ?_⟩
    intro f hw hf g hn
    rcases h f hw with h₁ | h₂
    · exact (h₁.2 hf).elim
    · exact h₂.1.near hn
  refine ⟨hp.copies a, hq.copies b, ?_⟩
  intro f hw
  rcases h f hw with ⟨hi, hn⟩ | ⟨hi, hn⟩
  · have ht : bandHalf k true f := by unfold bandInterior at hi; unfold bandHalf; omega
    simp [ht, hn]
  · have ht : bandHalf l false f := by unfold bandInterior at hi; unfold bandHalf; omega
    simp [ht, hn]

/-- A band step with a common geometric partition of the walls for all summands.
This augments the accounting of charges, marks and costs in `Band`. -/
structure WallBand (lam : ℝ) (r : ℕ) (N L R : Comb M) : Prop extends Band lam r N L R where
  walls : ∃ k l p q, ∀ d ∈ N, ∀ a ∈ L, ∀ b ∈ R, WallPair k l d.2 a.2 b.2 p q

variable {lam : ℝ} {r : ℕ} {N L R : Comb M}

/-- Supply the wall part of a band from geometric clearance and the canonical wall
arrays. The two seeds can have different strings and marked steps in each summand. -/
theorem Band.withWalls (h : Band lam r N L R) (k l : ZMod M)
    (gap : ∀ d ∈ N, d.2.WallGap k l)
    (left : ∀ d ∈ N, ∀ a ∈ L, a.2 = d.2.copyWalls k (bandHalf k true) a.2)
    (right : ∀ d ∈ N, ∀ b ∈ R, b.2 = d.2.copyWalls l (bandHalf l false) b.2) :
    WallBand lam r N L R := by
  refine ⟨h, k, l, bandHalf k true, bandHalf l false, ?_⟩
  intro d hd a ha b hb
  rw [left d hd a ha, right d hd b hb]
  exact (gap d hd).copies _ _

/-- The mean tip and wall counts hold simultaneously for every triple of summands. -/
theorem WallBand.counts (h : WallBand lam r N L R) (d) (hd : d ∈ N) (hr : d.2.Regular r)
    (a) (ha : a ∈ L) (b) (hb : b ∈ R) :
    a.2.wallFlags.card + b.2.wallFlags.card = 2 * d.2.wallFlags.card ∧
      a.2.tipEnds.card + b.2.tipEnds.card = 2 * d.2.tipEnds.card := by
  obtain ⟨_, _, _, _, hp⟩ := h.walls
  exact (hp d hd a ha b hb).counts hr.wall_opp

/-! ### The mark patches used by the charge and bank counts -/

omit [NeZero M] in
private theorem WallSide.mark_cover (h : WallSide k D E p) (hm : E.Mark f) :
    (D.Mark f ∧ p f) ∨ (D.Mark (diagMark k f) ∧ p (diagMark k f)) := by
  rcases (h.wall_iff _).mp hm.1 with ⟨hw, hp⟩ | ⟨hw, hp⟩
  · have hp' := h.collar _ hw hp _ (near_along _ (x := 1) (by simp))
    have hw' := (h.patch _ hp').1.symm.trans hm.2.1
    exact Or.inl ⟨⟨hw, hw', (h.paint _ hw' hp').2.1.symm.trans
      (hm.2.2.trans (h.paint _ hw hp).2.1)⟩, hp⟩
  · have hp' : p (diagMark k f) := by
      rw [diagMark, (BankReflection.diagonal k).reverse]
      exact h.collar _ hw hp _ (near_along _ (by simp))
    have hw' : D.wall (diagMark k f) := by
      have e := (h.patch _ hp').2
      rw [diagMark, diagFlag_involutive k (along f 1)] at e
      exact e.symm.trans hm.2.1
    have e := (h.paint _ hw hp).2.2.2
    have e' := (h.paint _ hw' hp').2.2.2
    rw [diagFlag_involutive k f] at e
    rw [diagMark, diagFlag_involutive k (along f 1)] at e'
    right
    rw [Mark, along_diagMark]
    exact ⟨⟨hw', hw, e.symm.trans (hm.2.2.symm.trans e')⟩, hp'⟩

/-- The remaining data for a diagonal side once its wall is in place. This concerns
point neighborhoods and strings only. -/
structure BandStrings (k : ZMod M) (D E : Diagram M) (p : Flag M → Prop)
    (V : Finset (Tile M)) : Prop where
  points_apart : ∀ v ∈ V, diagCorner k v ∉ V
  points_cover : ∀ v, E.Point v → v ∈ V ∨ diagCorner k v ∈ V
  free : ∀ v ∈ V, ∀ u ∈ [v, diagCorner k v], ∀ a,
    E.wall (sideAt u a) = false ∧ E.source (sideAt u a) = none
  strings : ∀ v ∈ V, ∀ a, E.string (sideAt v a) = D.string (sideAt v a) ∧
    E.string (diagFlag k (opp (sideAt v a))) = D.string (opp (sideAt v a))
  stems : ∀ f, D.Mark f → p f → E.string (stem f) = D.string (stem f) ∧
    E.string (diagFlag k (opp (stem f))) = D.string (opp (stem f))

omit [NeZero M] in
/-- The mark sets are exhaustive and disjoint by wall geometry alone. -/
theorem WallSide.diagonal {V : Finset (Tile M)} {F : Finset (Flag M)} (h : WallSide k D E p)
    (s : BandStrings k D E p V) (hf : ∀ f, f ∈ F ↔ D.Mark f ∧ p f) : DiagonalSide k D E V F := by
  refine ⟨s.points_apart, s.points_cover, s.free, s.strings, ?_, ?_, ?_, ?_⟩
  · intro f h₁ h₂
    obtain ⟨hm, hp⟩ := (hf _).mp h₁
    exact h.apart _ (h.collar _ hm.1 hp _ (near_along _ (x := 1) (by simp))) ((hf _).mp h₂).2
  · intro f hm
    rw [hf, hf]
    exact h.mark_cover hm
  · intro f h₁ g hg u hu
    obtain ⟨hm, hp⟩ := (hf _).mp h₁
    obtain ⟨hw, hpg⟩ : D.wall g ∧ p g := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨hm.1, hp⟩
      · exact ⟨hm.2.1, h.collar _ hm.1 hp _ (near_along _ (by simp))⟩
    obtain ⟨b, t, b', t'⟩ := h.paint g hw hpg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨(h.patch _ hpg).1.trans hw, b, t⟩
    · exact ⟨(h.patch _ hpg).2.trans hw, b', t'⟩
  · intro f h₁
    exact s.stems _ ((hf _).mp h₁).1 ((hf _).mp h₁).2

/-- The same partition which counts every tip also accounts for every marked bank. -/
theorem WallPair.mirrored (h : WallPair k l D A B p q) (ho : ∀ g, D.string (opp g) = -D.string g)
    (u : Tile M → Prop) (s : BandStrings k D A p ((univ.filter D.Point).filter u))
    (t : BandStrings l D B q ((univ.filter D.Point).filter fun v ↦ ¬u v)) : Mirrored lam D A B := by
  refine Mirrored.of_diagonal ho u p (h.left.diagonal s ?_) (h.right.diagonal t ?_)
  · simp
  · intro f
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hm ↦ (h.partition _ hm.1).symm

end StatMech.Tiles.Diagram
