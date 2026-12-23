module

public import StatMech.Percolation.InfiniteCuts.ScaleSum
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Infinite cuts have probability zero

Let `X` be a random subset of `ℤ^d`. If the probability that finitely many given edges lead from `X`
to its complement is at most `exp (-(κ + c))` to the number of edges, where `κ` is the constant in
the counting bound for the sides of a cut in a cube, then almost surely no infinite cut leads from
`X` to its complement. The proof is a union bound over the good sets of each cube, followed by the
Borel–Cantelli lemma.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Real
open StatMech.CMR.Torus (grid)
namespace StatMech.CutCount
namespace ScaleEvent
open ScaleSplit ScaleGood ScaleSum

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The probability that finitely many oriented edges, on distinct underlying edges, all lead from
`X` to its complement is at most `exp (-r)` to the number of edges. -/
def Rare (μ : Measure Ω) (X : Ω → Set (Fin d → ℤ)) (r : ℝ) : Prop :=
  ∀ L : Finset ((Fin d → ℤ) × (Fin d → ℤ)), (∀ p ∈ L, (grid d).Adj p.1 p.2) →
    (∀ p ∈ L, p.swap ∉ L) → μ {ω | ∀ p ∈ L, p.1 ∈ X ω ∧ p.2 ∉ X ω} ≤
      ENNReal.ofReal (exp (-(r * #L)))

theorem Rare.image_slide {μ : Measure Ω} {X : Ω → Set (Fin d → ℤ)} {r : ℝ} (h : Rare μ X r)
    (v : ℤ) : Rare μ (fun ω ↦ slide v '' X ω) r := by
  classical
  intro L hL hL'
  let f := (slide (d := d) (-v)).toEquiv.prodCongr (slide (d := d) (-v)).toEquiv
  have hf (x : Fin d → ℤ) (Y : Set (Fin d → ℤ)) :
      slide (-v) x ∈ Y ↔ x ∈ slide v '' Y := by
    rw [mem_slide]
    exact iff_of_eq (congrArg (· ∈ Y) (funext fun i ↦ (sub_eq_add_neg _ _).symm))
  have h' := h (L.map f.toEmbedding) ?_ ?_
  · rw [card_map] at h'
    refine le_trans (le_of_eq (congrArg μ (Set.ext fun ω ↦ ?_))) h'
    simp only [Set.mem_ofPred_eq, Finset.forall_mem_map]
    exact forall₂_congr fun p _ ↦ and_congr (hf p.1 _).symm (not_congr (hf p.2 _).symm)
  · simp only [Finset.forall_mem_map]
    exact fun p hp ↦ (slide (-v)).map_adj_iff.mpr (hL p hp)
  · simp only [Finset.forall_mem_map]
    intro p hp hp'
    obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp hp'
    refine hL' p hp ?_
    have : q = p.swap := f.injective hqp
    rwa [← this]

/-- The probability that all split edges of a given set in a finite set `K` lead from `X` to its
complement. -/
theorem measure_split_le {μ : Measure Ω} {X : Ω → Set (Fin d → ℤ)} {r : ℝ} (h : Rare μ X r)
    {K : Set (Fin d → ℤ)} (hK : K.Finite) (A : Set (Fin d → ℤ)) :
    μ {ω | ∀ x ∈ K ∩ A, ∀ y ∈ K \ A, (grid d).Adj x y → x ∈ X ω ∧ y ∉ X ω} ≤
      ENNReal.ofReal (exp (-(r * (split K A).ncard))) := by
  classical
  have hfin : {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ∈ K ∩ A ∧ p.2 ∈ K \ A ∧
      (grid d).Adj p.1 p.2}.Finite :=
    (hK.prod hK).subset fun p hp ↦ ⟨hp.1.1, hp.2.1.1⟩
  have hmem {p : (Fin d → ℤ) × (Fin d → ℤ)} : p ∈ hfin.toFinset ↔
      p.1 ∈ K ∩ A ∧ p.2 ∈ K \ A ∧ (grid d).Adj p.1 p.2 := hfin.mem_toFinset
  have hcard : (split K A).ncard = #hfin.toFinset := by
    have hinj : Set.InjOn (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ s(p.1, p.2)) hfin.toFinset := by
      rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' hpp
      rcases Sym2.eq_iff.mp hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have h3 := (hmem.mp hp).1.2
        exact absurd (h1 ▸ h3) (hmem.mp hp').2.1.2
    rw [← card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [coe_image, Set.mem_image, mem_coe, hmem]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  rw [hcard]
  refine le_trans (measure_mono ?_) (h hfin.toFinset (fun p hp ↦ (hmem.mp hp).2.2)
    fun p hp hp' ↦ (hmem.mp hp).2.1.2 (hmem.mp hp').1.2)
  intro ω hω p hp
  obtain ⟨h1, h2, h3⟩ := hmem.mp hp
  exact hω _ h1 _ h2 h3

/-- Some good set in the cube of side `2 n + 1` has all its split edges leading from `X` to its
complement. -/
def event (X : Ω → Set (Fin d → ℤ)) (n : ℕ) : Set Ω :=
  {ω | ∃ A ∈ good d n, ∀ x ∈ cube d (2 * n + 1) ∩ A, ∀ y ∈ cube d (2 * n + 1) \ A,
    (grid d).Adj x y → x ∈ X ω ∧ y ∉ X ω}

theorem measure_event_le (hd : 2 ≤ d) {κ : ℝ}
    (hcount : ∀ n : ℕ, 0 < n → ∀ (B : Set (Fin d → ℤ)) (m : ℕ),
      ((sides d n B m).ncard : ℝ) ≤ 2 ^ (split (shell d n) B).ncard * exp (κ * m))
    {c : ℝ} (hc : 0 < c) {μ : Measure Ω} {X : Ω → Set (Fin d → ℤ)} (h : Rare μ X (κ + c)) (n : ℕ) :
    μ (event X n) ≤ ENNReal.ofReal (total d c n) := by
  have hF {A : Set (Fin d → ℤ)} : A ∈ (finite_good d n).toFinset ↔ A ∈ good d n :=
    (finite_good d n).mem_toFinset
  calc μ (event X n)
      ≤ μ (⋃ A ∈ (finite_good d n).toFinset, {ω | ∀ x ∈ cube d (2 * n + 1) ∩ A,
          ∀ y ∈ cube d (2 * n + 1) \ A, (grid d).Adj x y → x ∈ X ω ∧ y ∉ X ω}) :=
        measure_mono fun ω ⟨A, hA, hω⟩ ↦ Set.mem_biUnion (hF.mpr hA) hω
    _ ≤ ∑ A ∈ (finite_good d n).toFinset,
          ENNReal.ofReal (exp (-((κ + c) * (split (cube d (2 * n + 1)) A).ncard))) :=
        (measure_biUnion_finset_le _ _).trans
          (sum_le_sum fun A _ ↦ measure_split_le h (finite_cube d _) A)
    _ = ENNReal.ofReal (∑ A ∈ (finite_good d n).toFinset,
          exp (-((κ + c) * (split (cube d (2 * n + 1)) A).ncard))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (total d c n) :=
        ENNReal.ofReal_le_ofReal (sum_good_le hd hcount hc n _ fun _ hA ↦ hF.mp hA)

end ScaleEvent

open ScaleSplit ScaleGood ScaleSum ScaleEvent

variable {d : ℕ}

/-- **Infinite cuts, from the count of the sides of a cut in a cube.** Let `d ≥ 2`, `c > 0`, and let
`X` be a random subset of `ℤ^d`. Suppose that for every finite set `L` of oriented edges, on
distinct underlying edges, the probability that all tails lie in `X` and all heads outside `X` is at
most `exp (-(κ_d + c) |L|)`. If the number of sets counted by `sides` is at most `2^ℓ exp (κ_d m)`,
then almost surely there is no infinite cut, between two connected sides `A` and `Aᶜ`, whose edges
all lead from a point of `X` in `A` to a point outside `X` in `Aᶜ`. -/
theorem ae_no_infinite_cut_of (hd : 2 ≤ d)
    (hcount : ∀ n : ℕ, 0 < n → ∀ (B : Set (Fin d → ℤ)) (m : ℕ),
      ((sides d n B m).ncard : ℝ) ≤ 2 ^ (split (shell d n) B).ncard * exp (slope d * m))
    {c : ℝ} (hc : 0 < c) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Set (Fin d → ℤ))
    (hX : ∀ L : Finset ((Fin d → ℤ) × (Fin d → ℤ)), (∀ p ∈ L, (grid d).Adj p.1 p.2) →
      (∀ p ∈ L, p.swap ∉ L) → μ {ω | ∀ p ∈ L, p.1 ∈ X ω ∧ p.2 ∉ X ω} ≤
        ENNReal.ofReal (exp (-((slope d + c) * #L)))) :
    ∀ᵐ ω ∂μ, ¬ ∃ A : Set (Fin d → ℤ), ((grid d).induce A).Connected ∧
      ((grid d).induce Aᶜ).Connected ∧ (boundary (grid d) A).Infinite ∧
        ∀ x ∈ A, ∀ y ∉ A, (grid d).Adj x y → x ∈ X ω ∧ y ∉ X ω := by
  have hrare : Rare μ X (slope d + c) := hX
  have hsum : ∑' n : ℕ, μ (event (fun ω ↦ slide n '' X ω) n) ≠ ⊤ :=
    ne_top_of_le_ne_top (summable_total d hc).tsum_ofReal_ne_top
      (tsum_le_tsum fun n ↦ measure_event_le hd hcount hc (hrare.image_slide n) n)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rintro ⟨A, hA, hAc, hinf, hcut⟩
  obtain ⟨n, hn, hn'⟩ := ((frequently_good hd hA hAc hinf).and_eventually hω).exists
  refine hn' ⟨_, hn, fun x hx y hy hxy ↦ ?_⟩
  have hyA : y ∉ slide n '' A := fun h ↦ hy.2 ⟨hy.1, h⟩
  obtain ⟨x, hxA, rfl⟩ := hx.2.2
  obtain ⟨y, rfl⟩ := (slide (d := d) n).surjective y
  obtain ⟨h1, h2⟩ := hcut x hxA y (fun h ↦ hyA (Set.mem_image_of_mem _ h))
    ((slide n).map_adj_iff.mp hxy)
  exact ⟨Set.mem_image_of_mem _ h1, fun h ↦ h2 ((slide n).injective.mem_set_image.mp h)⟩

end StatMech.CutCount
