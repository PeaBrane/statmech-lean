module

public import StatMech.FK.Tiles.SurfaceBudget
public import StatMech.FK.Tiles.WallIntervals
public import StatMech.FK.Tiles.TipLocalization
public import StatMech.FK.Tiles.WindingDensity

/-!
# The endpoints and prices of separated slit copies

A physical interval carries two tip prices and one fragment price. The fragment tag can
be at either endpoint. Reflection reverses the bank of the gap carrying each tag, but
preserves its original price. We factor the tip insertion over disjoint collars, keeping
the comparison of the unweighted FK surface and the single-slit estimates separate.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M r : ℕ} {S : Finset (WallInterval M)} {s : WallInterval M} {E D : Diagram M}
  {T F : Flag M → ℝ} {G : ℝ → ℝ} {xs : List (FeatureLog M)}

namespace WallInterval

/-- The two terminals, indexed by the direction of traversal of the banks. -/
def tip (s : WallInterval M) (b : Bool) := s.edge b s.span

theorem other_tip (s : WallInterval M) (b : Bool) :
    opp (along (s.tip b) (-s.span)) = s.tip (!b) := by
  rw [tip, along_edge, add_neg_cancel, opp_edge, sub_zero, tip]

/-- A reflected interval with the traversal direction restored by a bank interchange. -/
def reflected (s : WallInterval M) (m : Flag M → Flag M) : WallInterval M :=
  ⟨opp (m s.origin), s.span⟩

theorem reflected_tip {m : Flag M → Flag M} (hm : BankReflection m) (s : WallInterval M)
    (b : Bool) : (s.reflected m).tip b = opp (m (s.tip b)) := by
  cases b <;> simp [tip, edge, reflected, hm.along_opp, hm.swap, opp_opp, along_zero]

variable [NeZero M] (hs : Separated r S) (hw : D.wall = wall S)

include hs hw in
theorem tip_inj : Set.InjOn (fun p : WallInterval M × Bool ↦ p.1.tip p.2)
    (S ×ˢ (univ : Finset Bool) : Finset _) := by
  apply card_image_iff.mp
  unfold tip
  rw [← hs.tipEnds_eq hw, (hs.counts hw).1, card_product, card_univ, Fintype.card_bool,
    mul_comm]

/-- The bank carrying the fragment price before any reflections. -/
def initialBank (D : Diagram M) (s : WallInterval M) : Bool :=
  decide (s.tip false ∉ D.fragmentEnds)

include hs hw in
theorem fragment_iff (h : s ∈ S) (b : Bool) :
    s.tip b ∈ D.fragmentEnds ↔ b = s.initialBank D := by
  have ht : D.TipWitness (s.tip false) ⟨along (s.tip false) 1, 0⟩ :=
    ⟨(hs.edge_mem_tipEnds_iff hw h false (by omega) le_rfl).mpr rfl, .inl rfl⟩
  have e := (ht.otherEnd (wall_opp hw) (hs.tipRun hw h false)).2
  rw [s.other_tip] at e
  cases b <;> simp [initialBank, e]

include hs hw in
theorem fragmentEnds_eq :
    D.fragmentEnds = S.image fun t ↦ t.tip (t.initialBank D) := by
  ext f
  constructor
  · intro hf
    have h := (mem_filter.mp hf).1
    rw [hs.tipEnds_eq hw] at h
    obtain ⟨⟨t, b⟩, ht, rfl⟩ := mem_image.mp h
    have ht' := (mem_product.mp ht).1
    have e := (fragment_iff hs hw ht' b).mp hf
    exact mem_image.mpr ⟨t, ht', congrArg t.tip e.symm⟩
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact (fragment_iff hs hw ht _).mpr rfl

end WallInterval

/-- A single slit copy. The original fragment is indexed by its canonical flag, and
`bank` records which current terminal corresponds to that flag. -/
@[ext] structure SlitCopy (M : ℕ) where
  origin : Flag M
  bank : Bool
  odd : Bool

namespace SlitCopy

/-- Follow the original fragment to its other terminal for the second tip price. -/
def tipOrigin (a : SlitCopy M) (s : WallInterval M) (b : Bool) : Flag M :=
  if b = a.bank then a.origin else opp (along a.origin (-s.span))

/-- A reflected copy carries the tag on the opposite bank of the first free edge. -/
def gapSite (a : SlitCopy M) (f : Flag M) : Flag M :=
  if a.odd then opp (along f 1) else along f 1

/-- One priced occurrence, including the original flag and the present terminal. -/
def tipCopy (a : SlitCopy M) (s : WallInterval M) (T : Flag M → ℝ) (b : Bool) :
    FeatureCopy M (Flag M) :=
  ⟨a.tipOrigin s b, s.tip b, a.gapSite (s.tip b), T (a.tipOrigin s b)⟩

/-- The single fragment occurrence, marked at the image of the original price flag. -/
def fragmentCopy (a : SlitCopy M) (s : WallInterval M) (F : Flag M → ℝ) :
    FeatureCopy M (Flag M) :=
  ⟨a.origin, s.tip a.bank, a.gapSite (s.tip a.bank), F a.origin⟩

/-- Keep the original labels and toggle the reflection parity. -/
def flip (a : SlitCopy M) : SlitCopy M := { a with odd := !a.odd }

private theorem gapSite_flip {m : Flag M → Flag M} (hm : BankReflection m) (a : SlitCopy M)
    (f : Flag M) : a.flip.gapSite (opp (m f)) = m (a.gapSite f) := by
  cases h : a.odd <;> simp [flip, gapSite, h, hm.along_opp, hm.swap, opp_opp]

/-- Reflection of a priced wall occurrence swaps the tip bank and moves the gap tag. -/
def mirrorCopy (m : Flag M → Flag M) (x : FeatureCopy M (Flag M)) : FeatureCopy M (Flag M) :=
  ⟨x.origin, opp (m x.here), m x.tag.site, x.tag.cost⟩

theorem tipCopy_flip {m : Flag M → Flag M} (hm : BankReflection m) (a : SlitCopy M)
    (s : WallInterval M) (b : Bool) :
    a.flip.tipCopy (s.reflected m) T b = mirrorCopy m (a.tipCopy s T b) := by
  unfold tipCopy mirrorCopy
  rw [WallInterval.reflected_tip hm, gapSite_flip hm]
  rfl

theorem fragmentCopy_flip {m : Flag M → Flag M} (hm : BankReflection m) (a : SlitCopy M)
    (s : WallInterval M) :
    a.flip.fragmentCopy (s.reflected m) F = mirrorCopy m (a.fragmentCopy s F) := by
  unfold fragmentCopy mirrorCopy
  rw [WallInterval.reflected_tip hm, gapSite_flip hm]
  rfl

variable [NeZero M]

/-- The unreflected label on an original interval. -/
def initial (E : Diagram M) (s : WallInterval M) : SlitCopy M :=
  ⟨s.tip (s.initialBank E), s.initialBank E, false⟩

theorem initial_origin (E : Diagram M) (s : WallInterval M) (b : Bool) :
    (initial E s).tipOrigin s b = s.tip b := by
  simp only [initial, tipOrigin, WallInterval.other_tip]
  cases s.initialBank E <;> cases b <;> simp

end SlitCopy

variable [NeZero M] {L L' : WallInterval M → SlitCopy M}
  {z : CopyRecord E D G T F xs}

namespace CopyRecord

/-- A full census matches occurrences with multiplicity, including the origin flags.
The original fragment has the same length and supplies both tip labels. -/
structure Census (z : CopyRecord E D G T F xs) (r : ℕ) (S : Finset (WallInterval M))
    (L : WallInterval M → SlitCopy M) : Prop where
  separated : WallInterval.Separated r S
  wall : D.wall = WallInterval.wall S
  runs : ∀ s ∈ S, E.TipRun (L s).origin s.span
  tips : z.tips.Perm ((S ×ˢ (univ : Finset Bool)).toList.map fun p ↦
    (L p.1).tipCopy p.1 T p.2)
  fragments : z.fragments.Perm (S.toList.map fun s ↦ (L s).fragmentCopy s F)

namespace Census

open WallInterval

omit [NeZero M] in
private theorem image_perm {α β : Type} [DecidableEq β] {s : Finset α} {f : α → β}
    (h : Set.InjOn f s) : (s.image f).toList.Perm (s.toList.map f) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.Nodup.map_on
    (fun _ hx _ hy he ↦ h (mem_toList.mp hx) (mem_toList.mp hy) he) (nodup_toList _))).mpr
  simp

/-- The root record is a full census, including for any marking preserving the walls
and charges in the definition of `CopyRecord.initial`. -/
theorem root (hs : Separated r S) (hw : E.wall = WallInterval.wall S)
    (hc : D.Carries (E.featureLogs G T F)) (hd : D.wall = E.wall)
    (hp : ∀ v, (D.Point v ↔ E.Point v) ∧ (E.Point v → D.charge v = E.charge v)) :
    (initial hc hd hp).Census r S (SlitCopy.initial E) := by
  refine ⟨hs, hd.trans hw, fun s h ↦ hs.tipRun hw h _, ?_, ?_⟩
  · have h : E.tipEnds.toList.Perm
        ((S ×ˢ (univ : Finset Bool)).toList.map fun p ↦ p.1.tip p.2) := by
      rw [hs.tipEnds_eq hw]
      exact image_perm (tip_inj hs hw)
    have hh := h.map (fun f ↦ FeatureCopy.mk f f (⟨along f 1, T f⟩ : FeatureLog M))
    simpa only [initial, List.map_map, Function.comp_def, SlitCopy.tipCopy,
      SlitCopy.initial_origin] using! hh
  · have hinj : Set.InjOn (fun s ↦ s.tip (s.initialBank E)) (S : Set (WallInterval M)) := by
      apply card_image_iff.mp
      rw [← fragmentEnds_eq hs hw, (hs.counts hw).2]
    have h := image_perm hinj
    rw [← fragmentEnds_eq hs hw] at h
    exact (h.map (fun f ↦ FeatureCopy.mk f f (⟨along f 1, F f⟩ : FeatureLog M))).trans
      (by rw [List.map_map]; exact List.Perm.refl _)

variable (h : z.Census r S L)
include h

/-- Every physical terminal occurs exactly once, regardless of the original prices. -/
theorem physical_tips : (z.tips.map FeatureCopy.here).Perm D.tipEnds.toList := by
  have e := h.tips.map FeatureCopy.here
  rw [List.map_map] at e
  rw [h.separated.tipEnds_eq h.wall]
  exact e.trans (image_perm (tip_inj h.separated h.wall)).symm

/-- The sizes of the inherited lists agree with the physical counts. -/
theorem counts :
    z.tips.length = D.tipEnds.card ∧ z.fragments.length = D.fragmentEnds.card := by
  have ht := h.physical_tips.length_eq
  have hf := h.fragments.length_eq
  simpa [List.length_map, (h.separated.counts h.wall).2] using And.intro ht hf

/-- A fragment and both of its distinct tips come from one run in the original diagram. -/
theorem origins (hs : s ∈ S) :
    (L s).origin ∈ E.fragmentEnds ∧ E.TipRun (L s).origin s.span ∧
      ∀ b, (L s).tipOrigin s b ∈ E.tipEnds := by
  have hf := h.fragments.mem_iff.mpr (List.mem_map.mpr ⟨s, mem_toList.mpr hs, rfl⟩)
  refine ⟨(z.fragment _ hf).1, h.runs s hs, fun b ↦ ?_⟩
  have ht := h.tips.mem_iff.mpr (List.mem_map.mpr
    ⟨(s, b), mem_toList.mpr (mem_product.mpr ⟨hs, mem_univ _⟩), rfl⟩)
  exact (z.tip _ ht).1

/-- For fixed physical intervals the full fragment labels already determine the
original run, its marked endpoint and the parity. Costs alone need not do so. -/
theorem unique (h' : z.Census r S L') (hs : s ∈ S) : L s = L' s := by
  have ha := h.fragments.mem_iff.mpr (List.mem_map.mpr ⟨s, mem_toList.mpr hs, rfl⟩)
  obtain ⟨t, ht, he⟩ := List.mem_map.mp (h'.fragments.mem_iff.mp ha)
  have eq : (t, (L' t).bank) = (s, (L s).bank) :=
    tip_inj h.separated h.wall
      (mem_product.mpr ⟨mem_toList.mp ht, mem_univ _⟩) (mem_product.mpr ⟨hs, mem_univ _⟩)
      (congrArg FeatureCopy.here he)
  have ets : t = s := congrArg Prod.fst eq
  subst s
  have eb : (L' t).bank = (L t).bank := congrArg Prod.snd eq
  have eo : (L' t).origin = (L t).origin := congrArg FeatureCopy.origin he
  have eg : (L' t).gapSite (t.tip (L' t).bank) = (L t).gapSite (t.tip (L t).bank) :=
    congrArg (fun x ↦ x.tag.site) he
  rw [eb] at eg
  have ep : (L' t).odd = (L t).odd := by
    let f := along (t.tip (L t).bank) 1
    have hn : f ≠ opp f := fun e ↦ (by decide : ∀ d : Fin 4, d ≠ d + 2) f.2
      (congrArg Prod.snd e)
    cases e₁ : (L' t).odd <;> cases e₂ : (L t).odd <;>
      simp [SlitCopy.gapSite, e₁, e₂] at eg ⊢
    · exact (hn eg).elim
    · exact (hn eg.symm).elim
  exact SlitCopy.ext eo.symm eb.symm ep.symm

/-- Tip prices grouped by interval with both original endpoints represented. -/
theorem tip_prices :
    prices z.tips T = ∏ s ∈ S, ∏ b, exp (T ((L s).tipOrigin s b)) := by
  rw [prices, (h.tips.map (fun x ↦ exp (T x.origin))).prod_eq, List.map_map, prod_map_toList,
    prod_product]
  rfl

/-- Fragment prices grouped by interval even when the image flag is noncanonical. -/
theorem fragment_prices :
    prices z.fragments F = ∏ s ∈ S, exp (F (L s).origin) := by
  rw [prices, (h.fragments.map (fun x ↦ exp (F x.origin))).prod_eq, List.map_map,
    prod_map_toList]
  rfl

end Census
end CopyRecord

variable {lam c K : ℝ} {cap : Flag M → Flag M} {σ : Tile M → Bool} {n : ℕ}

/-- The local factor at a single physical terminal. -/
def tipFactor (D : Diagram M) (lam : ℝ) (r : ℕ) (t : Flag M) (τ : Tile M → Bool) : ℝ :=
  (cos lam / sin lam) ^ #(D.tipStrands r τ t)

theorem tipFactor_nonneg (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (t : Flag M) (τ : Tile M → Bool) :
    0 ≤ D.tipFactor lam r t τ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  exact pow_nonneg (div_pos hc hs).le _

/-- The other small tip factors are exterior to the doubled box about a given tip. -/
theorem WallInterval.Separated.tip_exterior (hs : WallInterval.Separated r S)
    (hw : D.wall = WallInterval.wall S) (hD : D.Regular r) {t u : Flag M}
    (ht : t ∈ D.tipEnds) (hu : u ∈ D.tipEnds) (hne : t ≠ u) :
    SwitchLocal (pointBox r t.1)ᶜ (D.tipFactor lam r u) := by
  intro σ τ e
  let P := fun U ↦ Small r U ∧ ∃ a b c, D.TipCrossing r U u a b c
  have he (ξ) : #(D.tipStrands r ξ u) =
      (@Finset.filter _ P (fun _ ↦ Classical.propDecidable _) (D.strands ξ)).card :=
    congrArg card (filter_congr_decidable _ P (fun _ ↦ Classical.propDecidable _)).symm
  simp only [tipFactor, he]
  apply D.strandPower_local P (cos lam / sin lam) σ τ
  intro v hv
  unfold strandSupport at hv
  simp only [mem_filter] at hv
  obtain ⟨_, U, hU, ⟨hsmall, _, _, _, h⟩, f, hf, rfl⟩ := hv.2
  obtain ⟨x, y, hx, hy, he⟩ := h.window hD hU hsmall hf
  have hn : Near r u.1 f.1 := by
    rw [he, ← show place u (0, 0) = u.1 from congrArg Prod.fst (lift_zero u)]
    exact near_place (by simpa using hx.le) (by simpa using hy.le)
  refine e _ (mem_compl.mpr fun ha ↦ hne (hs.tips_apart hw ht hu ?_))
  obtain ⟨i, j, hi, hj, hi'⟩ := near_add (near_of_pointBox ha) (near_symm hn)
  exact ⟨i, j, by omega, by omega, hi'⟩

/-- The FK comparison needed for one tip, with only that tip's collar exposed. -/
def TipCollars (D : Diagram M) (lam c : ℝ) (r n : ℕ) (cap : Flag M → Flag M)
    (σ : Tile M → Bool) : Prop :=
  ∀ t ∈ D.tipEnds, ∀ η,
    let U := univ.filter fun A ↦ switchTrace (pointBox r t.1)ᶜ (switched σ A) = η
    let X := D.tipFactor lam r t
    U.Nonempty → (2 * cos lam) ^ n * ((2 * cos lam) ^ n *
      (D.fkSum lam cap σ U X / D.fkSum lam cap σ U 1)) ≤ exp c * D.bondMean lam cap σ X

/-- Each collar costs `c` in the logarithm. No independence of the switches is assumed. -/
theorem TipCollars.product (hc : D.TipCollars lam c r n cap σ)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hD : D.Regular r)
    (hs : WallInterval.Separated r S) (hw : D.wall = WallInterval.wall S)
    (href : D.Reference cap σ n) :
    D.capMean lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
      exp (D.tipEnds.card * c) * ∏ s ∈ S, ∏ b, D.capMean lam cap (D.tipFactor lam r (s.tip b)) := by
  have hn : ∀ t τ, 0 ≤ D.tipFactor lam r t τ := tipFactor_nonneg h₀ h₁
  have hp := capMean_prod_mul_le (Y := 1) h₀ h₁ D.tipEnds (D.tipFactor lam r)
    (fun t ↦ pointBox r t.1) (fun t _ ↦ hn t) (fun _ ↦ zero_le_one)
    (fun _ _ _ _ _ ↦ rfl) (fun _ ht _ hu he ↦ hs.tip_exterior hw hD ht hu he)
    (fun t ht ↦ href.collar h₀ h₁ (hn t) (hc t ht))
  have hone : D.capMean lam cap 1 = 1 := by
    rw [capMean_eq_loopMass_div _ _ h₀ h₁, div_self (D.loopMass_one_pos cap h₀ h₁).ne']
  have e (τ) : (∏ t ∈ D.tipEnds, D.tipFactor lam r t τ) =
      (cos lam / sin lam) ^ D.arcsAtTips r τ := by
    simp only [tipFactor, arcsAtTips_eq_sum hD, prod_pow_eq_pow_sum]
  simp only [Pi.one_apply, e, hone, mul_one] at hp
  refine hp.trans_eq (congrArg (exp (D.tipEnds.card * c) * ·) ?_)
  have hi := WallInterval.tip_inj hs hw
  unfold WallInterval.tip at hi ⊢
  rw [hs.tipEnds_eq hw, prod_image hi, prod_product]

/-- Unweighted FK mass in loop units, removing the reference smoothing's fugacity. -/
def fkLoopMass (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool) : ℝ :=
  D.fkSum lam cap σ univ 1 / (2 * cos lam) ^ D.loops cap σ

/-- Compare unnormalised partitions, so that no volume-dependent reference factor remains. -/
theorem Reference.fkLoopMass_bounds (href : D.Reference cap σ n)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    D.loopMass lam cap 1 ≤ D.fkLoopMass lam cap σ ∧
      D.fkLoopMass lam cap σ ≤ (2 * cos lam) ^ n * D.loopMass lam cap 1 := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hp : 0 < (2 * cos lam) ^ D.loops cap σ := by positivity
  have counts := loop_count_bounds href.wall href.caps href.bound
  have e := D.loopMass_fkSum_bounds cap σ h₀ h₁ (fun A ↦ (counts A).1)
    (fun A ↦ (counts A).2) 1 (fun _ ↦ zero_le_one)
  rw [fkLoopMass, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨(mul_comm ..).trans_le e.1, e.2.trans_eq (by ac_rfl)⟩

/-- Surface partition relative to the empty FK model in the same smoothing. -/
def fkSurface (D : Diagram M) (lam : ℝ) (cap : Flag M → Flag M) (σ : Tile M → Bool) : ℝ :=
  D.fkLoopMass lam cap σ / (empty M).fkLoopMass lam id σ

/-- The empty reference alone contributes a defect to the upper surface comparison. -/
theorem Reference.surface_le (href : D.Reference cap σ n) {m : ℕ}
    (hv : (empty M).Reference id σ m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    D.loopRatio lam cap 1 ≤ (2 * cos lam) ^ m * D.fkSurface lam cap σ := by
  have a := (href.fkLoopMass_bounds h₀ h₁).1
  have b := hv.fkLoopMass_bounds h₀ h₁
  have h := (empty M).loopMass_one_pos id h₀ h₁
  have hp := D.loopMass_one_pos cap h₀ h₁
  rw [loopRatio, fkSurface, ← mul_div_assoc, div_le_div_iff₀ h (h.trans_le b.1)]
  exact (mul_le_mul a b.2 (h.trans_le b.1).le (hp.le.trans a)).trans_eq (by ac_rfl)

/-- In the other direction only the defect of the diagram with walls enters. -/
theorem Reference.fkSurface_le (href : D.Reference cap σ n) {m : ℕ}
    (hv : (empty M).Reference id σ m) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    D.fkSurface lam cap σ ≤ (2 * cos lam) ^ n * D.loopRatio lam cap 1 := by
  have a := (href.fkLoopMass_bounds h₀ h₁).2
  have b := (hv.fkLoopMass_bounds h₀ h₁).1
  have h := (empty M).loopMass_one_pos id h₀ h₁
  have hp := D.loopMass_one_pos cap h₀ h₁
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [fkSurface, loopRatio, ← mul_div_assoc, div_le_div_iff₀ (h.trans_le b) h]
  exact mul_le_mul a b h.le (by positivity)

/-- Keep just one wall with its current polarity data and no other insertions. -/
def WallInterval.isolate (s : WallInterval M) (D : Diagram M) : Diagram M :=
  { empty M with wall := WallInterval.wall {s}, high := D.high }

namespace WallInterval.Separated

variable (hs : Separated r S) (hw : D.wall = WallInterval.wall S) (hi : s ∈ S)

include hs hi in
omit [NeZero M] in
theorem single : Separated r {s} := by
  refine ⟨hs.pos, ?_, ?_, ?_⟩
  · simpa using hs.long s hi
  · simpa using hs.short s hi
  · intro u hu v hv
    exact fun _ _ _ _ _ _ _ _ _ ↦ (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm

include hw hi in
omit [NeZero M] in
private theorem wall_of_isolate {g : Flag M} (hg : (s.isolate D).wall g) : D.wall g := by
  obtain ⟨u, hu, rest⟩ := (wall_iff (S := {s}) (D := s.isolate D) rfl).mp hg
  exact (wall_iff hw).mpr ⟨u, (mem_singleton.mp hu).symm ▸ hi, rest⟩

include hw hi in
omit [NeZero M] in
private theorem mark_of_isolate {g : Flag M} (hg : (s.isolate D).Mark g) : D.Mark g :=
  ⟨wall_of_isolate hw hi hg.1, wall_of_isolate hw hi hg.2.1, hg.2.2⟩

include hs hw hi

omit [NeZero M] in
private theorem wall_near {g u : Flag M} (hg : (s.isolate D).wall g)
    (hn : Near (4 * r) g.1 u.1) (hu : D.wall u) : (s.isolate D).wall u := by
  have he : (s.isolate D).wall = WallInterval.wall {s} := rfl
  obtain ⟨a, ha, b, x, hx, hx', rfl⟩ := (wall_iff he).mp hg
  obtain ⟨v, hv, c, y, hy, hy', rfl⟩ := (wall_iff hw).mp hu
  obtain rfl := mem_singleton.mp ha
  obtain rfl := hs.apart a hi v hv b c x y hx hx' hy hy' hn
  exact (wall_iff he).mpr ⟨a, mem_singleton_self _, c, y, hy, hy', rfl⟩

omit [NeZero M] in
/-- Isolating one interval preserves regularity. Its two endpoints and every mark
still see the full original wall in their respective neighborhoods. -/
theorem regular_isolate (hD : D.Regular r) : (s.isolate D).Regular r := by
  have he : (s.isolate D).wall = WallInterval.wall {s} := rfl
  have hit (g : Flag M) (hg : (s.isolate D).wall g) (k : ℤ) (hk : |k| ≤ 4 * r)
      (hg' : (s.isolate D).wall (along g k) = false) : D.wall (along g k) = false := by
    exact Bool.eq_false_iff.mpr fun hz ↦ Bool.false_ne_true
      (hg'.symm.trans (hs.wall_near hw hi hg (near_along _ (by simpa using hk)) hz))
  have hh := hs.single hi
  have hr := hs.pos
  refine {
    even := hD.even, size := hD.size, pos := hr, wall_opp := wall_opp he,
    source_opp := fun _ ↦ rfl, string_opp := ?_, string_wall := fun _ _ ↦ rfl,
    string_source := fun _ hf ↦ (hf rfl).elim, straight := ?_, long := ?_,
    gap := hh.gap he, flat := fun _ _ _ _ ↦ ⟨rfl, rfl⟩, tip := ?_, mark_tip := ?_,
    mark_mark := ?_, ends := ?_, source_far := fun _ _ hf ↦ (hf rfl).elim,
    point_wall := ?_, point_point := ?_ }
  · simp [isolate, empty]
  · exact fun _ _ hf hg ↦ hD.straight _ _ (wall_of_isolate hw hi hf) (wall_of_isolate hw hi hg)
  · intro g hg
    obtain ⟨a, b, len, solid, -⟩ := hh.fragment he g hg
    by_cases h : 4 * r ≤ b
    · exact .inl fun i hb ↦ solid i (by omega) (by omega)
    · exact .inr fun i ha ↦ solid (-i) (by omega) (by omega)
  · intro g hg ends
    exact ⟨rfl, (hD.tip g (wall_of_isolate hw hi hg)
      (ends.imp (hit g hg _ (by simp; omega)) (hit g hg _ (by simp; omega)))).2⟩
  · intro g hg k hk hk'
    exact hs.wall_near hw hi hg.1 (near_along _ (by rw [abs_le]; omega))
      (hD.mark_tip _ (mark_of_isolate hw hi hg) k hk hk')
  · intro g hg k hk hk' hmark
    exact hD.mark_mark _ (mark_of_isolate hw hi hg) k hk hk' (mark_of_isolate hw hi hmark)
  all_goals simp [isolate, empty, Point, charge]

/-- The same exponent as for all slits suffices on each isolated interval, for
any completion of the prescribed cap pairs. -/
theorem isolated_reference (hD : D.Regular r) (hc : (s.isolate D).Caps cap)
    (hn : 2 + 2 * S.card + #{g | D.Mark g} / 2 ≤ n) :
    (s.isolate D).Reference cap (checker hD.even 0) n := by
  have he : (s.isolate D).wall = WallInterval.wall {s} := rfl
  have hh := hs.single hi
  have ha := card_le_card (show univ.filter (s.isolate D).Mark ⊆ univ.filter D.Mark from
    fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, mark_of_isolate hw hi (mem_filter.mp hx).2⟩)
  have hb := Finset.card_pos.mpr (show S.Nonempty from ⟨s, hi⟩)
  apply slit_reference (hs.regular_isolate hw hi hD) hc (hh.finiteSlits he)
  rw [(hh.counts he).1, card_singleton]
  exact le_trans (Nat.add_le_add (by omega) (Nat.div_le_div_right ha)) hn

end WallInterval.Separated

/-- One comparison per occurrence. The total FK comparison involves no original prices.
The two local losses may depend on parity, including the cost of complementary wires. -/
structure SlitEstimates (D : Diagram M) (lam c k : ℝ) (r n : ℕ) (cap : Flag M → Flag M)
    (σ : Tile M → Bool) (S : Finset (WallInterval M)) (L : WallInterval M → SlitCopy M)
    (T F : Flag M → ℝ) (t f : Bool → ℝ) where
  isolated : WallInterval M → Flag M → Flag M
  caps : ∀ s ∈ S, (s.isolate D).Caps (isolated s)
  total : D.fkSurface lam cap σ ≤ exp k * ∏ s ∈ S, (s.isolate D).fkSurface lam (isolated s) σ
  single : ∀ s ∈ S, (s.isolate D).loopRatio lam (isolated s) 1 ≤
    exp (F (L s).origin + f (L s).odd)
  collars : D.TipCollars lam c r n cap σ
  tip : ∀ s ∈ S, ∀ b, D.bondMean lam cap σ (D.tipFactor lam r (s.tip b)) ≤
    exp (T ((L s).tipOrigin s b) + t (L s).odd)

namespace CopyRecord.Census

variable {k : ℝ} {t f : Bool → ℝ}

/-- Cost for two tips per slit, with one change of law per single-tip estimate. -/
def tipLoss (lam c : ℝ) (n : ℕ) (S : Finset (WallInterval M))
    (L : WallInterval M → SlitCopy M) (t : Bool → ℝ) : ℝ :=
  (2 * S.card : ℝ) * c + ∑ s ∈ S, 2 * (n * log (2 * cos lam) + t (L s).odd)

/-- Cost of the total comparison, the empty reference and one isolated slit per copy. -/
def fragmentLoss (lam k : ℝ) (n : ℕ) (S : Finset (WallInterval M))
    (L : WallInterval M → SlitCopy M) (f : Bool → ℝ) : ℝ :=
  2 * log (2 * cos lam) + k + ∑ s ∈ S, (n * log (2 * cos lam) + f (L s).odd)

/-- An allowance for at most `J` intervals with either parity. It is independent of
the period, the length of each wall and the absolute sizes of the original prices. -/
def allowance (lam c k : ℝ) (n J : ℕ) (t f : Bool → ℝ) : ℝ :=
  let W := n * log (2 * cos lam)
  let loss := fun b ↦ 2 * c + 2 * (W + t b) + (W + f b)
  2 * log (2 * cos lam) + k + J * max 0 (max (loss false) (loss true))

omit [NeZero M] in
theorem loss_le {J : ℕ} (hj : S.card ≤ J) :
    tipLoss lam c n S L t + fragmentLoss lam k n S L f ≤ allowance lam c k n J t f := by
  let W := n * log (2 * cos lam)
  let loss := fun b ↦ 2 * c + 2 * (W + t b) + (W + f b)
  let B := max 0 (max (loss false) (loss true))
  have hb : ∀ b, loss b ≤ B := by
    intro b
    cases b
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have e : tipLoss lam c n S L t + fragmentLoss lam k n S L f =
      2 * log (2 * cos lam) + k + ∑ s ∈ S, loss (L s).odd := by
    simp only [tipLoss, fragmentLoss, loss, W, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [e]
  apply add_le_add le_rfl
  have h := sum_le_sum (s := S) fun s _ ↦ hb (L s).odd
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (le_max_left _ _))

variable (h : z.Census r S L) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hD : D.Regular r)
  (hc : D.Caps cap) (hn : 2 + 2 * S.card + #{g | D.Mark g} / 2 ≤ n)
  (d : SlitEstimates D lam c k r n cap (checker hD.even 0) S L T F t f)

include h hD hc hn in
theorem reference : D.Reference cap (checker hD.even 0) n := by
  apply slit_reference hD hc (h.separated.finiteSlits h.wall)
  rwa [(h.separated.counts h.wall).1]

omit [NeZero M] in
private theorem cost_mul {x y u v : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (h : x ≤ (2 * cos lam) ^ n * y) (hy : y ≤ exp (u + v)) :
    x ≤ exp u * exp (n * log (2 * cos lam) + v) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine h.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
  rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity)]
  ac_rfl

include h h₀ h₁ hD d

include hc hn in
/-- Combine individual tip estimates, without an estimate on their joint mean. -/
theorem tips_le :
    D.capMean lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
      prices z.tips T * exp (tipLoss lam c n S L t) := by
  have href := h.reference hD hc hn
  have bound (s) (hs : s ∈ S) :
      (∏ b, D.capMean lam cap (D.tipFactor lam r (s.tip b))) ≤
        (∏ b, exp (T ((L s).tipOrigin s b))) *
          exp (2 * (n * log (2 * cos lam) + t (L s).odd)) := by
    have hp (b) := cost_mul h₀ h₁
      (href.comparison h₀ h₁ _ (tipFactor_nonneg (r := r) h₀ h₁ (s.tip b))).1 (d.tip s hs b)
    refine (prod_le_prod₀ (s := (univ : Finset Bool))
      (fun b _ ↦ capMean_nonneg h₀ h₁ cap (tipFactor_nonneg h₀ h₁ (s.tip b)))
      (fun b _ ↦ hp b)).trans_eq ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_bool, ← exp_nat_mul, Nat.cast_ofNat]
  have full := prod_le_prod₀ (fun s (_ : s ∈ S) ↦ prod_nonneg fun b _ ↦
    capMean_nonneg h₀ h₁ cap (tipFactor_nonneg h₀ h₁ (s.tip b))) bound
  refine (d.collars.product h₀ h₁ hD h.separated h.wall href).trans
    ((mul_le_mul_of_nonneg_left full (exp_pos _).le).trans_eq ?_)
  rw [h.tip_prices, tipLoss, exp_add, exp_sum, prod_mul_distrib, (h.separated.counts h.wall).1,
    Nat.cast_mul, Nat.cast_ofNat]
  ac_rfl

include hn in
/-- The unweighted FK comparison in loop units, with every factor indexed by a
physical interval. The total surface estimate is independent of the label assignment. -/
theorem fk_fragments_le :
    D.fkLoopMass lam cap (checker hD.even 0) ≤
      prices z.fragments F * exp (fragmentLoss lam k n S L f) * (empty M).loopMass lam id 1 := by
  have hr := hD.pos
  have hm := hD.size
  have hv := empty_checker_reference hD.even (by omega)
  have hb := hv.fkLoopMass_bounds h₀ h₁
  have hp := (empty M).loopMass_one_pos id h₀ h₁
  have ref (s) (hs : s ∈ S) := h.separated.isolated_reference h.wall hs hD (d.caps s hs) hn
  have bound (s) (hs : s ∈ S) := cost_mul h₀ h₁
    ((ref s hs).fkSurface_le hv h₀ h₁) (d.single s hs)
  have nonneg (s) (hs : s ∈ S) : 0 ≤ (s.isolate D).fkSurface lam (d.isolated s)
      (checker hD.even 0) := div_nonneg
    (((s.isolate D).loopMass_one_pos (d.isolated s) h₀ h₁).le.trans
      ((ref s hs).fkLoopMass_bounds h₀ h₁).1) (hp.le.trans hb.1)
  have p := d.total.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ nonneg bound) (exp_pos _).le)
  rw [fkSurface, div_le_iff₀ (hp.trans_le hb.1), prod_mul_distrib] at p
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine p.trans ((mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_eq ?_)
  rw [h.fragment_prices, fragmentLoss, exp_add, exp_add, exp_sum,
    two_mul (log (2 * cos lam)), exp_add,
    exp_log (by positivity), sq]
  ac_rfl

include hc hn

/-- Tests in the FK normalization before the final transfer to the capped law. -/
theorem tests :
    D.bondMean lam cap (checker hD.even 0)
        (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤
      prices z.tips T * exp (n * log (2 * cos lam) + tipLoss lam c n S L t) ∧
    D.fkSum lam cap (checker hD.even 0) univ 1 ≤
      (2 * cos lam) ^ D.loops cap (checker hD.even 0) *
        (prices z.fragments F * exp (fragmentLoss lam k n S L f) *
          (empty M).loopMass lam id 1) := by
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsin := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  constructor
  · refine ((h.reference hD hc hn).comparison h₀ h₁ _ (fun τ ↦ ?_)).2.trans ?_
    · positivity
    refine (mul_le_mul_of_nonneg_left (h.tips_le h₀ h₁ hD hc hn d) (by positivity)).trans_eq ?_
    rw [exp_add, exp_nat_mul, exp_log (by positivity)]
    ac_rfl
  · rw [mul_comm ((2 * cos lam) ^ _), ← div_le_iff₀ (by positivity)]
    exact h.fk_fragments_le h₀ h₁ hD hn d

/-- The ratio required at a leaf follows from single-slit and single-tip bounds,
a total FK surface comparison and one collar test per physical tip. -/
theorem ratio (hk : tipLoss lam c n S L t + fragmentLoss lam k n S L f ≤ K) :
    D.loopRatio lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) ≤ exp (z.surface + K) := by
  refine z.ratio_of_comparisons h₀ h₁ (h.tips_le h₀ h₁ hD hc hn d) ?_ hk
  rw [loopRatio, div_le_iff₀ ((empty M).loopMass_one_pos id h₀ h₁)]
  exact ((h.reference hD hc hn).fkLoopMass_bounds h₀ h₁).1.trans (h.fk_fragments_le h₀ h₁ hD hn d)

/-- The upper leaf baseline with the same tagged costs for all separated leaves
of bounded size. No estimate on the original fragment prices themselves is needed. -/
theorem baseline {J : ℕ} (hj : S.card ≤ J) (hk : allowance lam c k n J t f ≤ K) :
    (∑ τ, D.capWeight lam cap τ) *
        D.capMean lam cap (fun τ ↦ (cos lam / sin lam) ^ D.arcsAtTips r τ) *
        exp (∑ v with D.Point v, G |D.charge v|) ≤ exp (budget lam D + K) := by
  rw [z.baseline_iff h₀ h₁, ← z.ratio_iff]
  exact h.ratio h₀ h₁ hD hc hn d ((loss_le hj).trans hk)

end CopyRecord.Census
end StatMech.Tiles.Diagram
