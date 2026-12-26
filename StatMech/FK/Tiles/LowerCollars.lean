module

public import StatMech.FK.Tiles.PointRegions
public import StatMech.FK.Tiles.Polygon
public import StatMech.FK.Tiles.TipLocalization
public import StatMech.FK.Tiles.Vacuum

/-!
# The lower comparison at the root

Step 7 of [10.5281/zenodo.25583534](https://doi.org/10.5281/zenodo.25583534).
Condition once per distant point and per free tip. The surface comparison for the slits
is separate. The law can be a finite marginal of a plane law or a capped torus law.
Identifying the marginal and proving the uniform one-patch comparisons remain inputs.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {w X Y : (Tile M → Bool) → ℝ} {I R : Finset (Tile M)}
  {L c : ℝ}

/-- A log lower bound on one conditional expectation. Clearing the exterior mass
allows empty fibers and leaves the weights unnormalized. -/
def LowerCollar (w : (Tile M → Bool) → ℝ) (R : Finset (Tile M))
    (X : (Tile M → Bool) → ℝ) (L : ℝ) : Prop :=
  ∀ η, exp L * (∑ σ with switchTrace Rᶜ σ = η, w σ) ≤
    ∑ σ with switchTrace Rᶜ σ = η, w σ * X σ

/-- Compare to a reference law on inner patterns. The density loss is paid once,
in addition to any change of cutoff already included in the reference bound. -/
theorem LowerCollar.of_density (ν : (Tile M → Bool) → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (hx : ∀ σ, 0 ≤ X σ) (hi : SwitchLocal I X) (href : exp L ≤ ∑ ξ, ν ξ * X ξ)
    (h : ∀ η ξ, exp (-c) * ν ξ * (∑ σ with switchTrace Rᶜ σ = η, w σ) ≤
      ∑ σ ∈ univ.filter (fun σ ↦ switchTrace Rᶜ σ = η) with switchTrace I σ = ξ, w σ) :
    LowerCollar w R X (L - c) := by
  intro η
  rw [sub_eq_add_neg, add_comm, exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left href (exp_pos _).le)
    (sum_nonneg fun σ _ ↦ hw σ)).trans ?_
  rw [mul_sum univ _ (exp (-c)), sum_mul,
    ← sum_fiberwise _ (switchTrace I) (fun σ ↦ w σ * X σ)]
  refine sum_le_sum fun ξ _ ↦ ?_
  rw [← mul_assoc, mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (h η ξ) (hx ξ)).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun σ hσ ↦ congrArg (w σ * ·) (hi ξ σ ?_)
  intro t ht
  rw [← (mem_filter.mp hσ).2, switchTrace, ite_eq_left ht]

/-- Multiply by any nonnegative exterior observable before averaging. -/
theorem LowerCollar.mul (h : LowerCollar w R X L) (hy : ∀ σ, 0 ≤ Y σ)
    (hY : SwitchLocal Rᶜ Y) :
    exp L * (∑ σ, w σ * Y σ) ≤ ∑ σ, w σ * (X σ * Y σ) := by
  rw [← sum_fiberwise univ (switchTrace Rᶜ) (fun σ ↦ w σ * Y σ), mul_sum,
    ← sum_fiberwise univ (switchTrace Rᶜ) (fun σ ↦ w σ * (X σ * Y σ))]
  refine sum_le_sum fun η _ ↦ ?_
  have he (σ) (hσ : σ ∈ univ.filter (fun σ ↦ switchTrace Rᶜ σ = η)) : Y σ = Y η := by
    apply hY
    intro t ht
    rw [← (mem_filter.mp hσ).2, switchTrace, ite_eq_left ht]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h η) (hy η)).trans_eq ?_)
  · rw [mul_assoc, sum_mul]
    exact le_of_eq (congrArg (exp L * ·) (sum_congr rfl fun σ hσ ↦ by rw [he σ hσ]))
  · rw [sum_mul]
    exact sum_congr rfl fun σ hσ ↦ by rw [he σ hσ, mul_assoc]

/-- Each patch contributes its own log lower bound. Other factors need only depend
on switches outside that patch. No assumption of independence is used. -/
theorem LowerCollar.prod {ι : Type*} (s : Finset ι) (U : ι → Finset (Tile M))
    (F : ι → (Tile M → Bool) → ℝ) (g : ι → ℝ) (hw : 0 < ∑ σ, w σ)
    (hf : ∀ i ∈ s, ∀ σ, 0 ≤ F i σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → SwitchLocal (U i)ᶜ (F j))
    (h : ∀ i ∈ s, LowerCollar w (U i) (F i) (g i)) :
    exp (∑ i ∈ s, g i) ≤ (∑ σ, w σ * ∏ i ∈ s, F i σ) / ∑ σ, w σ := by
  rw [le_div_iff₀ hw]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sub : s ⊆ insert i s := subset_insert _ _
    have hm := mem_insert_self i s
    rw [sum_insert hi, exp_add, mul_assoc]
    simp only [prod_insert hi]
    have ih' := ih (fun j hj ↦ hf j (sub hj)) (fun j hj k hk ↦ he j (sub hj) k (sub hk))
      (fun j hj ↦ h j (sub hj))
    refine (mul_le_mul_of_nonneg_left ih' (exp_pos _).le).trans ((h i hm).mul
      (fun σ ↦ prod_nonneg fun j hj ↦ hf j (sub hj) σ) ?_)
    intro σ τ hστ
    exact prod_congr rfl fun j hj ↦ he i hm j (sub hj) (by rintro rfl; contradiction) σ τ hστ

variable {D : Diagram M} {r s : ℕ} {lam : ℝ}

/-- Index by site so that two equal charges contribute two factors. Marks have
no factor in the root insertion. -/
def rootSites (D : Diagram M) : Finset (Tile M ⊕ Flag M) :=
  (univ.filter D.Point).disjSum D.tipEnds

/-- The positive insertion at a distant point or a free tip of the polygon. -/
def rootFactor (D : Diagram M) (lam : ℝ) (r : ℕ) : Tile M ⊕ Flag M → (Tile M → Bool) → ℝ
  | .inl v, σ => (cos (lam + D.charge v) / cos lam) ^ D.loopsAround r σ v
  | .inr t, σ => (cos lam / sin lam) ^ #(D.tipStrands r σ t)

/-- The corresponding point or tip entry in the original feature costs. -/
def rootLog (D : Diagram M) (G : ℝ → ℝ) (T : Flag M → ℝ) : Tile M ⊕ Flag M → ℝ
  | .inl v => G |D.charge v|
  | .inr t => T t

/-- Center of the square at a point or at the terminal wall flag of a tip. -/
def rootCenter : Tile M ⊕ Flag M → Tile M := Sum.elim id Prod.fst

theorem rootTilt_eq_prod (hD : D.Regular r) (lam : ℝ) (σ : Tile M → Bool) :
    D.rootTilt lam r σ = ∏ i ∈ D.rootSites, D.rootFactor lam r i σ := by
  simp only [rootTilt, arcsAtTips_eq_sum hD, rootSites, prod_disjSum, rootFactor,
    prod_pow_eq_pow_sum]

private def tipTest (D : Diagram M) (r : ℕ) (t : Flag M) (S : Finset (Flag M)) : Prop :=
  Small r S ∧ ∃ a b c, D.TipCrossing r S t a b c

/-- The switches in the inner square suffice for the individual root factor. -/
theorem rootFactor_local (hD : D.Regular r) (lam : ℝ) (i : Tile M ⊕ Flag M) :
    SwitchLocal (univ.filter (Near r (rootCenter i))) (D.rootFactor lam r i) := by
  cases i with
  | inl v =>
    have e : ∀ σ, D.loopsAround r σ v = #{S ∈ D.strands σ | D.Around r S v} := fun _ ↦
      congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
    intro σ τ he
    simp only [rootFactor, e]
    apply D.strandPower_local (fun S ↦ D.Around r S v) _ σ τ
    intro t ht
    obtain ⟨_, S, -, hS, f, hf, rfl⟩ := (mem_filter.mp ht).2
    exact he _ (mem_filter.mpr ⟨mem_univ _, (hS.2.1 f hf).2⟩)
  | inr t =>
    have e : ∀ σ, #(D.tipStrands r σ t) = #{S ∈ D.strands σ | D.tipTest r t S} :=
      fun _ ↦ congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
    intro σ τ he
    simp only [rootFactor, e]
    apply D.strandPower_local (D.tipTest r t) (cos lam / sin lam) σ τ
    intro v hv
    obtain ⟨_, S, hS, ⟨hs, a, b, c, h⟩, f, hf, rfl⟩ := (mem_filter.mp hv).2
    obtain ⟨x, y, hx, hy, eq⟩ := h.window hD hS hs hf
    apply he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change Near r t.1 f.1
    rw [eq, ← show place t (0, 0) = t.1 from congrArg Prod.fst (lift_zero t)]
    exact near_place (by simpa using hx.le) (by simpa using hy.le)

namespace Polygon

variable {ι : Type*} [Fintype ι] {P : PolygonRoutes M ι} {a : Fin 4 → Fin 4}
  {A B : ChargeList lam} {G : ℝ → ℝ} {T F : Flag M → ℝ} {Z b H K : ℝ}

theorem rootFactor_pos (p : D.Polygon lam s P a A B) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (r : ℕ) (i : Tile M ⊕ Flag M) (hi : i ∈ D.rootSites) (σ : Tile M → Bool) :
    0 < D.rootFactor lam r i σ := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  cases i with
  | inl v =>
    obtain ⟨x, he, hx, -, hu⟩ := (p.partition h₀).entry v (by simpa [rootSites] using hi)
    have hp := mul_pos h₀ hx
    rw [rootFactor, he]
    exact pow_pos (div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩) hc) _
  | inr t =>
    exact pow_pos (div_pos hc (sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos]))) _

private theorem tips_eq (p : D.Polygon lam s P a A B) {f g : Flag M}
    (hf : f ∈ D.tipEnds) (hg : g ∈ D.tipEnds) (hn : Near (4 * s) f.1 g.1) : f = g := by
  obtain ⟨hf, hf'⟩ := (mem_filter.mp hf).2
  obtain ⟨hg, hg'⟩ := (mem_filter.mp hg).2
  obtain ⟨l, u, hlen, hwall, hnear⟩ := p.fragment f hf
  have hu : u = 0 := by
    by_contra hu
    exact Bool.false_ne_true (hf'.symm.trans (hwall 1 (by omega) (by omega)))
  obtain ⟨k, hl, hk, hb, rfl | rfl⟩ := hnear g hg hn
  · by_cases h : k = 0
    · simp [h, along_zero]
    rw [along_add, hwall _ (by omega) (by omega)] at hg'
    contradiction
  · have := p.pos
    rw [abs_le] at hb
    rw [along_opp_along, p.wall_opp, hwall _ (by omega) (by omega)] at hg'
    contradiction

/-- The root collars fit simultaneously. Even the two tips of a single fragment
have disjoint outer squares. -/
theorem rootBoxes_disjoint (p : D.Polygon lam s P a A B) (h₀ : 0 < lam)
    (i : Tile M ⊕ Flag M) (hi : i ∈ D.rootSites) (j : Tile M ⊕ Flag M) (hj : j ∈ D.rootSites)
    (hne : i ≠ j) : Disjoint (pointBox s (rootCenter i)) (pointBox s (rootCenter j)) := by
  refine disjoint_left.mpr fun v hv hv' ↦ hne ?_
  obtain ⟨x, y, hx, hy, e⟩ := near_add (near_of_pointBox hv) (near_symm (near_of_pointBox hv'))
  have hn : Near (4 * s) (rootCenter i) (rootCenter j) := ⟨x, y, by omega, by omega, e⟩
  have clear (v : Tile M) (hv : D.Point v) (f : Flag M) (hf : f ∈ D.tipEnds)
      (h : Near (4 * s) v f.1) : False := by
    obtain ⟨k, rfl⟩ := (p.located.point_iff p.string h₀ v).mp hv
    exact Bool.false_ne_true ((p.clear k f h).symm.trans (mem_filter.mp hf).2.1)
  cases i <;> cases j <;> simp [rootSites] at hi hj
  · exact congrArg _ ((p.regular h₀).point_point _ _ hi hj hn)
  · exact (clear _ hi _ hj hn).elim
  · exact (clear _ hj _ hi (near_symm hn)).elim
  · exact congrArg _ (p.tips_eq hi hj hn)

/-- The conditional bounds give the lower bound for the full tilt. The cutoff `r`
may be smaller than the separation scale `s` used for the outer squares. -/
theorem rootTilt_lower (p : D.Polygon lam s P a A B) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hD : D.Regular r) (hr : r ≤ s) (hw : 0 < ∑ σ, w σ)
    (h : ∀ i ∈ D.rootSites, LowerCollar w (pointBox s (rootCenter i))
      (D.rootFactor lam r i) (D.rootLog G T i - c)) :
    exp ((∑ v with D.Point v, G |D.charge v|) + (∑ t ∈ D.tipEnds, T t) -
      ((A.entries.card + B.entries.card + D.tipEnds.card : ℕ) : ℝ) * c) ≤
      (∑ σ, w σ * D.rootTilt lam r σ) / ∑ σ, w σ := by
  have he (i) (hi : i ∈ D.rootSites) (j) (hj : j ∈ D.rootSites) (hne : i ≠ j) :
      SwitchLocal (pointBox s (rootCenter i))ᶜ (D.rootFactor lam r j) := by
    intro σ τ hστ
    refine rootFactor_local hD lam j σ τ fun v hv ↦ hστ v (mem_compl.mpr ?_)
    intro hvi
    apply disjoint_left.mp (p.rootBoxes_disjoint h₀ i hi j hj hne) hvi
    obtain ⟨x, y, hx, hy, e⟩ := (mem_filter.mp hv).2
    have := p.pos
    exact mem_filter.mpr ⟨mem_univ _, x, y, by omega, by omega, e⟩
  have hl := LowerCollar.prod D.rootSites (fun i ↦ pointBox s (rootCenter i))
    (D.rootFactor lam r) (fun i ↦ D.rootLog G T i - c) hw
    (fun i hi σ ↦ (p.rootFactor_pos h₀ h₁ r i hi σ).le) he h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hl
  simp only [rootTilt_eq_prod hD, rootSites, sum_disjSum, rootLog, card_disjSum,
    (p.partition h₀).card] at hl ⊢
  exact hl

/-- **Lower bound for the common root baseline.** The surface estimate compares the
product of isolated fragment partitions to the joint partition `Z`. For a plane
normalizer `b`, the finite weights must give its actual local insertion mean.
The cost is `H` for the surface and `c` for each entry of both lists and each tip. -/
theorem root_lower (p : D.Polygon lam s P a A B) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hD : D.Regular r) (hr : r ≤ s) (hw : 0 < ∑ σ, w σ)
    (h : ∀ i ∈ D.rootSites, LowerCollar w (pointBox s (rootCenter i))
      (D.rootFactor lam r i) (D.rootLog G T i - c))
    (hs : (∏ t ∈ D.fragmentEnds, exp (F t)) ≤ Z * exp H)
    (hb : b = Z * ((∑ σ, w σ * D.rootTilt lam r σ) / ∑ σ, w σ))
    (hK : H + ((A.entries.card + B.entries.card + D.tipEnds.card : ℕ) : ℝ) * c ≤ K) :
    exp ((∑ v with D.Point v, G |D.charge v|) + (∑ t ∈ D.tipEnds, T t) +
      ∑ t ∈ D.fragmentEnds, F t) ≤ b * exp K := by
  have ht := p.rootTilt_lower h₀ h₁ hD hr hw h
  rw [← exp_sum, ← div_le_iff₀ (exp_pos _), ← exp_sub] at hs
  rw [hb, ← div_le_iff₀ (exp_pos K), ← exp_sub]
  refine le_trans ?_ (mul_le_mul hs ht (exp_pos _).le ((exp_pos _).le.trans hs))
  rw [← exp_add, exp_le_exp]
  linarith

/-- In the torus comparison use the capped law and the loop vacuum for both
partition ratios. This supplies the finite placement bound without a plane limit. -/
theorem loopRatio_root_lower (p : D.Polygon lam s P a A B) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hD : D.Regular r) (hr : r ≤ s) (cap : Flag M → Flag M)
    (h : ∀ i ∈ D.rootSites, LowerCollar (D.capWeight lam cap) (pointBox s (rootCenter i))
      (D.rootFactor lam r i) (D.rootLog G T i - c))
    (hs : (∏ t ∈ D.fragmentEnds, exp (F t)) ≤ D.loopRatio lam cap 1 * exp H)
    (hK : H + ((A.entries.card + B.entries.card + D.tipEnds.card : ℕ) : ℝ) * c ≤ K) :
    exp ((∑ v with D.Point v, G |D.charge v|) + (∑ t ∈ D.tipEnds, T t) +
      ∑ t ∈ D.fragmentEnds, F t) ≤ D.loopRatio lam cap (D.rootTilt lam r) * exp K :=
  p.root_lower h₀ h₁ hD hr (D.sum_capWeight_pos cap h₀ h₁) h hs
    (D.loopRatio_eq_mul_capMean cap h₀ h₁ _) hK

end Polygon

end StatMech.Tiles.Diagram
