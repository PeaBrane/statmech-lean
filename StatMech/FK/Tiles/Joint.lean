module

public import StatMech.FK.Tiles.CountExtraction
public import StatMech.FK.Tiles.LeafData
public import StatMech.FK.Tiles.BoxSupport
public import StatMech.FK.Tiles.MirrorCounts
public import StatMech.FK.Tiles.SignedCopies
public import StatMech.FK.Tiles.PlaneLimit

/-!
# Joint finite-volume hypotheses for a mixed difference

The same diagram, cuts, marked copies, caps, feature labels and FK costs have to be used
throughout. The assembly below asks for local realizations and numerical estimates. It
constructs the scheme, derives the common baseline and supplies the fields of
`Diagram.Inputs` together. It does not construct a lattice embedding or prove the FK and
angular estimates.
-/

@[expose] public section
noncomputable section
open Real Finset Classical
namespace StatMech.Tiles

namespace Diagram

open FeatureLog
variable {M : ℕ} [NeZero M]

/-- Geometric conditions on one pair of norm children. `Mirrored.of_diagonal` supplies the
copy condition from a partition of the point and bank patches. -/
structure Band (lam : ℝ) (r : ℕ) (N L R : Comb M) : Prop where
  left : L ≠ []
  right : R ≠ []
  regular : ∀ p ∈ L ++ R, p.2.Regular r ∧ ‖p.1‖ ≤ 1
  size : L.length ≤ N.length ^ 2 ∧ R.length ≤ N.length ^ 2
  mirror : ∀ p ∈ N, ∀ a ∈ L, ∀ b ∈ R, Mirrored lam p.2 a.2 b.2
  labels : ∃ xs ys zs m₁ m₂, xs.Perm (ys ++ zs) ∧ (∀ p ∈ N, p.2.Carries xs) ∧
    (∀ a ∈ L, a.2.Carries (copies m₁ ys)) ∧ ∀ b ∈ R, b.2.Carries (copies m₂ zs)

theorem Band.baseline {lam : ℝ} {r : ℕ} {N L R : Comb M} (h : Band lam r N L R) :
    ∀ p ∈ N, ∀ a ∈ L, ∀ b ∈ R,
      budget lam a.2 + budget lam b.2 = 2 * budget lam p.2 := by
  obtain ⟨_, _, _, _, _, hx, hn, hl, hr⟩ := h.labels
  exact tagCost_extract_copies _ hx hn hl hr

/-- Terminal estimates before we have propagated the signed charges from the root. -/
def AtLeaf (lam A δ K : ℝ) (n r : ℕ) (P Q : ℝ) (G : ℝ → ℝ) (B J : ℕ) (N : Comb M) : Prop :=
  ∀ p ∈ N, ∀ centers : Fin J → Tile M,
    (∀ f, p.2.wall f ∨ p.2.string f ≠ 0 → ∃ j, Near (B * r) (centers j) f.1) →
    ∃ cap h, Nonempty (LeafData lam A δ K n r P Q G p.2 cap h B centers)

end Diagram

open Diagram

variable {M : ℕ} [NeZero M] {α : Type*} {f g : α → Bool} {w : List α}
  {lam ρ κ c₀ A δ K P Q : ℝ} {J H b n r : ℕ} {G : ℝ → ℝ}
  {a : Design f g w ρ κ c₀ H b} {N : Comb M}
  {Ext : Comb M → ℝ → Comb M → Comb M → Prop}

namespace Design

/-- A local realization at one mesh. There is no bound on a completed scheme among these
hypotheses. `Ext` may consist of just the active labels of a finite plane argument. -/
structure Local (a : Design f g w ρ κ c₀ H b) (lam A δ K : ℝ) (n r : ℕ)
    (P Q : ℝ) (G : ℝ → ℝ) (N : Comb M) (Ext : Comb M → ℝ → Comb M → Comb M → Prop) where
  live : ℕ → Comb M → List Bool → Prop
  cuts : a.Labeled r N live
  C : ℝ
  nonneg : 0 ≤ C
  cost : b * C ≤ K
  B : ℕ
  T : ℕ
  radius : 8 ≤ r
  room : T * 2 ^ (a.size - 1) * (2 * (B * r) + 1) < M
  support : BoxSupported (B * r) T N
  growth : BoxGrowth (B * r) Ext
  stop : ∀ {d N s}, live d N s → d = 0 ∨ s = [] →
    AtLeaf lam A δ K n r P Q G B (T * 2 ^ (a.size - 1)) N
  step : ∀ {d N xs c ys}, live (d + 1) N (xs ++ c :: ys) →
    xs.length = (xs ++ c :: ys).length / 2 →
    ∃ e L R, Ext N e L R ∧ live d L (xs ++ xs.reverse) ∧ live d R (ys.reverse ++ ys) ∧
      e ≤ C - insertion ρ c * log n
  band : ∀ N e L R, Ext N e L R → Band lam r N L R

/-- The one-step angular norm inequality is separated from the construction so that it
can be supplied by `eventually_extract_of_reachable` on large tori. -/
def Angular (lam : ℝ) (Ext : Comb M → ℝ → Comb M → Comb M → Prop) : Prop :=
  ∀ N e L R, Ext N e L R →
    ‖Comb.value lam N‖ ^ 2 ≤ exp (2 * e) * (‖Comb.value lam L‖ * ‖Comb.value lam R‖)

/-- The step records a median of the live, ordered inventory as well as its charge. -/
def Local.pivot (z : a.Local lam A δ K n r P Q G N Ext)
    (c : Bool) (S : Comb M) (e : ℝ) (L R : Comb M) : Prop :=
  Ext S e L R ∧ e ≤ z.C - insertion ρ c * log n ∧
    ∃ d xs ys, z.live (d + 1) S (xs ++ c :: ys) ∧
      xs.length = (xs ++ c :: ys).length / 2 ∧
      z.live d L (xs ++ xs.reverse) ∧ z.live d R (ys.reverse ++ ys)

/-- The count conclusion of the finite template lemma for the scheme used below. -/
theorem Local.counted (z : a.Local lam A δ K n r P Q G N Ext) (hρ : |ρ| ≤ 1) :
    ∃ e L u, Tally r z.pivot N e L u ∧ Scheme r Ext N e L ∧
      1 - c₀ / 4 ≤ u 1 / 2 ∧ 1 - c₀ / 4 ≤ u (-1) / 2 ∧
      1 < L.length ∧ L.length ≤ a.size ∧ e ≤ -(2 - c₀ / 2) * log n + K ∧
      ∀ q ∈ L, AtLeaf lam A δ K n r P Q G z.B (z.T * 2 ^ (a.size - 1)) q.2 := by
  refine counted_extraction z.cuts hρ le_rfl z.nonneg z.cost z.stop ?_ (fun h ↦ ⟨h.1, h.2.1⟩)
  intro d S xs c ys hs hx
  obtain ⟨e, L, R, he, hl, hr, hc⟩ := z.step hs hx
  exact ⟨e, L, R, ⟨he, hc, d, xs, ys, hs, hx, hl, hr⟩, hl, hr⟩

/-- **Simultaneous (I1)–(I7).** In particular, the signed point costs are required only
at the points on the original diagram and their negatives. -/
theorem Local.inputs {D : Diagram M} {B : ℝ} (z : a.Local lam A δ K n r P Q G N Ext)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ) (hρ : |ρ| ≤ 1)
    (hJ : a.size ≤ J) (he : Even M) (hn : N ≠ []) (hb : ∀ p ∈ N, ‖p.1‖ ≤ 1)
    (hr : Ready lam J r D N (budget lam)) (ha : Angular lam Ext)
    (hf : D.FeatureBounds lam c₀ A δ K n P Q G)
    (hnorm : exp (budget lam D) ≤ B * exp K) :
    Inputs lam c₀ A δ K J n r D N Ext P Q G (budget lam) B := by
  have hK : 0 ≤ K := (mul_nonneg (Nat.cast_nonneg _) z.nonneg).trans z.cost
  refine ⟨ha, fun N e L R h _ ↦ ⟨(z.band N e L R h).regular, (z.band N e L R h).size⟩,
    ?_, ?_, ?_, hnorm, hf.arm, hf.marks, hf.points⟩
  · intro N e L R h p hp x hx y hy
    have hB := z.band N e L R h
    exact ⟨(hB.baseline p hp x hx y hy).trans_le (le_add_of_nonneg_right hK),
      (hB.mirror p hp x hx y hy).counts⟩
  · obtain ⟨e, L, _, _, hs, _, _, hl, hj, hc, ho⟩ := z.counted hρ
    have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hcopy := hs.signedCopies hcos.ne' hn hb hr (fun N e L R h ↦
      let b := z.band N e L R h
      ⟨b.left, b.right, b.regular, fun p hp x hx y hy ↦ (b.mirror p hp x hx y hy).counts⟩)
    refine ⟨e, L, hs, hl, hj.trans hJ, hc, fun q hq p hp ↦ ?_⟩
    have boxes := hs.boxSupport he z.support z.growth q hq
    have le : z.T * 2 ^ (L.length - 1) ≤ z.T * 2 ^ (a.size - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hj 1))
    obtain ⟨centers, hcen⟩ := (boxes.terms p hp).mono le
    obtain ⟨cap, t, ⟨z'⟩⟩ := ho q hq p hp centers hcen
    exact ⟨cap, z'.caps, z'.inputs z.radius z.room hcen h₀ h₁ hδ hf (hcopy q hq p hp)⟩
  · intro axis k D₁ D₂ E₁ E₂ _
    exact (tagCost_cut (vacuumLog lam M) axis k he D₁ D₂ E₁ E₂).trans_le
      (le_add_of_nonneg_right hK)

/-- From geometry, the local rules and the two root estimates to all the hypotheses
of the original finite-volume bound, on this very stencil. -/
theorem Local.supported {t : TorusStencil} {x y : Flag t.M}
    {E : Comb t.M → ℝ → Comb t.M → Comb t.M → Prop}
    (z : a.Local lam A δ K n r P Q G (t.D.stencilTerms lam t.v t.l t.m t.a t.b) E)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ) (hρ : |ρ| ≤ 1)
    (hJ : a.size ≤ J) (hg : Geometry lam J r t.D t.v t.l t.m t.a t.b x y)
    (ha : Angular lam E) (hf : t.D.FeatureBounds lam c₀ A δ K n P Q G)
    (hnorm : exp (budget lam t.D) ≤ t.B * exp K) : t.Supported lam c₀ A δ K J n := by
  have hβ : ∀ p ∈ t.D.stencilTerms lam t.v t.l t.m t.a t.b, budget lam p.2 = budget lam t.D :=
    tagCost_stencil t.D _
  refine ⟨r, x, y, E, P, Q, G, budget lam, hg, hβ,
    z.inputs h₀ h₁ hδ hρ hJ hg.regular.even ?_ (fun _ hp ↦ norm_coeff_stencilTerms hp)
      ?_ ha hf hnorm⟩
  · intro h
    have hlen := length_stencilTerms (D := t.D) (lam := lam) t.v t.l t.m t.a t.b
    simp [h] at hlen
  · exact ready_of_leaves h₀ (by linarith [pi_pos]) hg.regular hg.source hg.banks hg.drop_left
      hg.drop_right hg.left hg.right hg.apart hg.marks hg.marks_s hg.marks_t hg.points
      hg.charge_pos hβ

end Design
end StatMech.Tiles
