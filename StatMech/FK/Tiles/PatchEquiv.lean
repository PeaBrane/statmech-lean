module

public import StatMech.FK.Tiles.PatchSum

/-!
# Transport of local arrow sums

A bijection preserving both neighbours identifies the colourings of a closed patch
with those of its image, even on a torus of a different size. Directions and switches
determine the turn at each flag. Only wall flags need matching bases and heights.
-/

@[expose] public section
noncomputable section
open Finset Classical
namespace StatMech.Tiles.Diagram

variable {M N : ℕ} {D : Diagram M} {E : Diagram N} {σ : Tile M → Bool} {τ : Tile N → Bool}
  {A : Finset (Flag M)} {B : Finset (Flag N)}

private theorem patch_forall (e : ↥A ≃ ↥B) {p : Flag M → Prop} {q : Flag N → Prop}
    (h : ∀ f : ↥A, p f.val ↔ q (e f).val) : (∀ f ∈ A, p f) ↔ ∀ g ∈ B, q g :=
  (A.forall_coe fun f ↦ p f.val).symm.trans <| (forall_congr' h).trans <|
    (e.surjective.forall (p := fun g ↦ q g.val)).symm.trans (B.forall_coe fun g ↦ q g.val)

/-- A local match of switches, sides and diagram data preserves both arrow weights.
Base and height data on non-wall flags do not affect the weight. -/
theorem flagWeight_eq_of_directed (lam : ℝ) {f : Flag M} {g : Flag N}
    (hd : f.2 = g.2) (hs : σ f.1 = τ g.1) (hw : D.wall f = E.wall g)
    (hb : D.wall f = true → D.base f = E.base g) (hh : D.wall f = true → D.high f = E.high g)
    (ht : D.string f = E.string g) (hm : D.source f = E.source g) (b : Bool) :
    D.flagWeight lam σ f b = E.flagWeight lam τ g b := by
  unfold flagWeight sideWeight
  rw [hs, hd, ← hw]
  by_cases h : D.wall f = true
  · rw [ite_eq_left h, ite_eq_left h, phase, phase, hb h, hh h]
  · rw [ite_eq_right h, ite_eq_right h, ht, hm]

variable (lam : ℝ) (hA : LoopClosed σ A) (e : ↥A ≃ ↥B)
  (hp : ∀ (f : ↥A) (hf : pass σ f.val ∈ A), (e ⟨pass σ f.val, hf⟩).val = pass τ (e f).val)
  (ho : ∀ (f : ↥A) (hf : opp f.val ∈ A), (e ⟨opp f.val, hf⟩).val = opp (e f).val)

include hA hp ho

/-- The neighbours of an image flag are themselves images, so the second patch is closed. -/
theorem LoopClosed.of_equiv : LoopClosed τ B := by
  intro g hg
  obtain ⟨f, hfg⟩ := e.surjective ⟨g, hg⟩
  obtain ⟨hpf, hof⟩ := hA _ f.property
  change pass τ (⟨g, hg⟩ : ↥B).val ∈ B ∧ opp (⟨g, hg⟩ : ↥B).val ∈ B
  rw [← hfg, ← hp f hpf, ← ho f hof]
  exact ⟨(e _).property, (e _).property⟩

/-- Reindex the local arrow sum on a closed patch using its two neighbour maps.
Only wall and source data enter the constraints beyond those maps. -/
theorem arrowPatch_eq_of_equiv (hw : ∀ f : ↥A, D.wall f.val = E.wall (e f).val)
    (hm : ∀ f : ↥A, D.source f.val = E.source (e f).val)
    (hweight : ∀ (f : ↥A) (b : Bool), D.flagWeight lam σ f.val b = E.flagWeight lam τ (e f).val b) :
    D.arrowPatch lam σ A = E.arrowPatch lam τ B := by
  let k := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold arrowPatch
  refine Fintype.sum_equiv k _ _ fun c ↦ ?_
  have hc (f : ↥A) : padded A c f.val = padded B (k c) (e f).val := by
    rw [padded_mem f.property, padded_mem (e f).property]
    change c f = c (e.symm (e f))
    rw [e.symm_apply_apply]
  refine ite_congr (propext ?_) (fun _ ↦ ?_) (fun _ ↦ rfl)
  · unfold ValidOn
    refine patch_forall e fun f ↦ ?_
    obtain ⟨hpf, hof⟩ := hA _ f.property
    have hpass : padded A c (pass σ f.val) = padded B (k c) (pass τ (e f).val) := by
      rw [← hp f hpf]
      exact hc ⟨_, hpf⟩
    have hopp : padded A c (opp f.val) = padded B (k c) (opp (e f).val) := by
      rw [← ho f hof]
      exact hc ⟨_, hof⟩
    rw [hc f, hpass, hopp, hw f, hm f]
  · rw [← prod_coe_sort A, ← prod_coe_sort B]
    refine Fintype.prod_equiv e _ _ fun f ↦ ?_
    rw [hc f, hweight f]

variable (hd : ∀ f : ↥A, f.val.2 = (e f).val.2) (hs : ∀ f : ↥A, σ f.val.1 = τ (e f).val.1)

include hd hs

/-- The empty patch weight is unchanged under a directed match of the switches. -/
theorem arrowPatch_empty_eq_of_directed :
    (empty M).arrowPatch lam σ A = (empty N).arrowPatch lam τ B := by
  refine arrowPatch_eq_of_equiv lam hA e hp ho (fun _ ↦ rfl) (fun _ ↦ rfl) fun f b ↦ ?_
  exact flagWeight_eq_of_directed lam (hd f) (hs f) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl b

variable (hw : ∀ f : ↥A, D.wall f.val = E.wall (e f).val)
  (hb : ∀ f : ↥A, D.wall f.val = true → D.base f.val = E.base (e f).val)
  (hh : ∀ f : ↥A, D.wall f.val = true → D.high f.val = E.high (e f).val)
  (ht : ∀ f : ↥A, D.string f.val = E.string (e f).val)
  (hm : ∀ f : ↥A, D.source f.val = E.source (e f).val)

include hw hb hh ht hm

/-- A directed match transports the diagram sum without any data from the complement. -/
theorem arrowPatch_eq_of_directed : D.arrowPatch lam σ A = E.arrowPatch lam τ B := by
  refine arrowPatch_eq_of_equiv lam hA e hp ho hw hm fun f b ↦ ?_
  exact flagWeight_eq_of_directed lam (hd f) (hs f) (hw f) (hb f) (hh f) (ht f) (hm f) b

/-- The local ratio agrees on both tori. Positivity of its denominator is separate. -/
theorem arrowPatch_div_eq_of_directed :
    D.arrowPatch lam σ A / (empty M).arrowPatch lam σ A =
      E.arrowPatch lam τ B / (empty N).arrowPatch lam τ B := by
  rw [arrowPatch_eq_of_directed lam hA e hp ho hd hs hw hb hh ht hm,
    arrowPatch_empty_eq_of_directed lam hA e hp ho hd hs]

end StatMech.Tiles.Diagram
