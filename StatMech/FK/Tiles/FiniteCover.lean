module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Baire.Lemmas

/-!
# Fixed reflection templates on a compact set of probes

Starting with feasible real cuts at each probe, avoid proper affine coincidences, select
finitely many templates and round with a common mesh cutoff. The probe can include the
polygon data that move when the lattice changes. Feasibility can encode the strict
clearances and the successful copies of a particular reflection history.
-/

@[expose] public section
noncomputable section
open Filter Metric Topology

namespace StatMech.Tiles

/-- A reflection history and its nominal cuts. Different histories can have different lengths. -/
structure CutTemplate {T : Type*} (arity : T → ℕ) where
  history : T
  cuts : Fin (arity history) → ℝ

namespace CutTemplate

variable {X T : Type*} [MetricSpace X] {arity : T → ℕ}

/-- Within any prescribed tolerance, keep the open conditions and separate finitely many
affine pairs. The offsets may move with the probe. The conclusion is a joint neighborhood
so that the separations survive subsequent rounding. -/
theorem exists_generic_cuts {d : ℕ} {ι : Type*} [Finite ι] {x : X} {c : Fin d → ℝ}
    {U : Set (X × (Fin d → ℝ))} (ho : IsOpen U) (h : (x, c) ∈ U)
    (L : ι → (Fin d → ℝ) →L[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (b : ι → X → ℝ) (hb : ∀ i, Continuous (b i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Fin d → ℝ, dist c' c < ε ∧
      {z | z ∈ U ∧ ∀ i, L i z.2 ≠ b i z.1} ∈ 𝓝 (x, c') := by
  have hd : Dense (⋂ i, L i ⁻¹' ({b i x}ᶜ : Set ℝ)) := by
    apply dense_iInter_of_isOpen fun i ↦ (isClosed_singleton.isOpen_compl).preimage (L i).continuous
    intro i
    have hn : (L i).toLinearMap ≠ 0 :=
      fun e ↦ hL i (ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun e y)
    exact (dense_compl_singleton _).preimage
      ((L i).isOpenMap (LinearMap.surjective_iff_ne_zero.mpr hn))
  have hV : IsOpen {y : Fin d → ℝ | (x, y) ∈ U} :=
    ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨c', ⟨hc', he⟩, hg⟩ := hd.inter_open_nonempty _ (hV.inter isOpen_ball)
    ⟨c, h, mem_ball_self hε⟩
  refine ⟨c', he, ?_⟩
  change ∀ᶠ z in 𝓝 (x, c'), z ∈ U ∧ ∀ i, L i z.2 ≠ b i z.1
  refine Filter.Eventually.and (ho.mem_nhds hc') (eventually_all.mpr fun i ↦ ?_)
  exact (isOpen_ne_fun ((L i).continuous.comp continuous_snd)
    ((hb i).comp continuous_fst)).mem_nhds (Set.mem_iInter.mp hg i)

/-- All perturbed probes and cuts in the open product box satisfy the template's conditions. -/
def Covers (p : CutTemplate arity) (U : Set (X × (Fin (arity p.history) → ℝ))) (x : X)
    (r : ℝ) : Prop :=
  ∀ y c, dist y x < r → dist c p.cuts < r → (y, c) ∈ U

variable {K : Set X}
    {U : (p : CutTemplate arity) → Set (X × (Fin (arity p.history) → ℝ))}

/-- To supply the local hypothesis of `exists_rounded_cover`, it suffices to exhibit a history
with positive margins at each probe. Proper affine coincidences can be excluded afterwards.
Both inventories can vary with the history. -/
theorem feasible_of_strict {I J : T → Type*} [∀ t, Finite (I t)] [∀ t, Finite (J t)]
    (margin : ∀ t, I t → X × (Fin (arity t) → ℝ) → ℝ)
    (hc : ∀ t i, Continuous (margin t i))
    (L : ∀ t, J t → (Fin (arity t) → ℝ) →L[ℝ] ℝ) (hL : ∀ t j, L t j ≠ 0)
    (b : ∀ t, J t → X → ℝ) (hb : ∀ t j, Continuous (b t j))
    (h : ∀ x ∈ K, ∃ t c, ∀ i, 0 < margin t i (x, c)) :
    ∀ x ∈ K, ∃ p : CutTemplate arity,
      {z : X × (Fin (arity p.history) → ℝ) | (∀ i, 0 < margin p.history i z) ∧
        ∀ j, L p.history j z.2 ≠ b p.history j z.1} ∈ 𝓝 (x, p.cuts) := by
  intro x hx
  obtain ⟨t, c, hpos⟩ := h x hx
  have ho : IsOpen {z | ∀ i, 0 < margin t i z} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hc t i)
  obtain ⟨c', _, hg⟩ := exists_generic_cuts (x := x) (c := c) ho hpos (L t) (hL t)
    (b t) (hb t) zero_lt_one
  exact ⟨⟨t, c'⟩, hg⟩

/-- Pointwise strict feasibility gives a finite menu with one perturbation radius. The
feasible set can depend on the nominal cuts, for instance through the gaps they determine. -/
theorem exists_finite_cover (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ p, U p ∈ 𝓝 (x, p.cuts)) :
    ∃ M : Finset (CutTemplate arity), ∃ r > 0, ∀ x ∈ K, ∃ p ∈ M, p.Covers (U p) x r := by
  classical
  choose p hp using fun x : K ↦ h x x.property
  choose R hR hsub using fun x : K ↦ Metric.mem_nhds_iff.mp (hp x)
  obtain ⟨S, hS⟩ := hK.elim_nhds_subcover' (fun x hx ↦ ball x (R ⟨x, hx⟩ / 2))
    (fun x hx ↦ ball_mem_nhds _ (half_pos (hR ⟨x, hx⟩)))
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ S, r < R a / 2 :=
    S.eventually_all.mpr fun a _ ↦ mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (hR a)))
  obtain ⟨r, hr, hrS⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨S.image p, r, hr, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hS hx)
  refine ⟨p a, Finset.mem_image_of_mem p ha, fun y c hy hc ↦ hsub a ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  have hya := (add_lt_add (hy.trans (hrS a ha)) hxa).trans_eq (add_halves _)
  exact ⟨(dist_triangle y x a).trans_lt hya, hc.trans ((hrS a ha).trans (half_lt_self (hR a)))⟩

/-- Round within one more mesh unit than the number of forbidden residues. Modulus zero
excludes individual lines, since reduction modulo zero is the identity on integers. -/
theorem round_avoiding (u : ℝ) (F : Finset ℤ) {m : ℤ} (hm : m = 0 ∨ (F.card : ℤ) < m) :
    ∃ z : ℤ, z % m ∉ F ∧ |(z : ℝ) - u| ≤ (F.card : ℝ) + 1 := by
  -- The consecutive candidates have pairwise distinct residues, also for negative cuts.
  let f (j : ℕ) := (⌊u⌋ + j) % m
  let S := Finset.range (F.card + 1)
  have hinj : Set.InjOn f S := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have e : (i : ℤ) % m = (j : ℤ) % m := Int.ModEq.add_left_cancel' ⌊u⌋ he
    rcases hm with rfl | hm
    · simpa using e
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  have hcard : F.card < (S.image f).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨a, ha, hF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  have hj' : (j : ℝ) ≤ F.card := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine ⟨⌊u⌋ + j, hF, ?_⟩
  rw [Int.cast_add, Int.cast_natCast, abs_le]
  constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u, Nat.cast_nonneg (α := ℝ) j]

/-- Select the menu and radius before the mesh limit. At every sufficiently fine mesh
each menu item can be rounded once for all probes it covers. The forbidden lines can
depend on the scale and on the cut. All displacements by at most `C` mesh units of the
probe data and the rounded cuts preserve feasibility. -/
theorem exists_rounded_cover (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ p, U p ∈ 𝓝 (x, p.cuts)) :
    ∃ M : Finset (CutTemplate arity), ∃ r > 0,
      (∀ x ∈ K, ∃ p ∈ M, p.Covers (U p) x r) ∧
      ∀ (B : ℕ) (C : ℝ), 0 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ p ∈ M,
        ∀ (m : Fin (arity p.history) → ℤ) (F : Fin (arity p.history) → Finset ℤ),
          (∀ i, (F i).card ≤ B) → (∀ i, m i = 0 ∨ ((F i).card : ℤ) < m i) →
          ∃ z : Fin (arity p.history) → ℤ,
            (∀ i, z i % m i ∉ F i ∧ |(z i : ℝ) - p.cuts i * n| ≤ (B : ℝ) + 1) ∧
            ∀ x, p.Covers (U p) x r → ∀ y, dist y x ≤ C / n →
              ∀ s : Fin (arity p.history) → ℝ, (∀ i, |s i| ≤ C) →
                (y, fun i ↦ ((z i : ℝ) + s i) / n) ∈ U p := by
  obtain ⟨M, r, hr, hM⟩ := exists_finite_cover hK h
  refine ⟨M, r, hr, hM, fun B C hC ↦ ?_⟩
  have ht := tendsto_const_div_atTop_nhds_zero_nat ((B : ℝ) + 1 + C)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hr)] with n hn hsmall
  intro p _ m F hB hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose z hz herr using fun i ↦ round_avoiding (p.cuts i * n) (F i) (hm i)
  have hz' (i) : |(z i : ℝ) - p.cuts i * n| ≤ (B : ℝ) + 1 :=
    (herr i).trans (by gcongr; exact hB i)
  refine ⟨z, fun i ↦ ⟨hz i, hz' i⟩, fun x hx y hy s hs ↦ hx y _ ?_ ?_⟩
  · exact hy.trans_lt ((div_le_div_of_nonneg_right (by linarith : C ≤ B + 1 + C)
      hn'.le).trans_lt hsmall)
  refine (dist_pi_lt_iff hr).mpr fun i ↦ ?_
  rw [Real.dist_eq, div_sub' hn'.ne', mul_comm (n : ℝ), abs_div, abs_of_pos hn']
  apply lt_of_le_of_lt _ hsmall
  apply div_le_div_of_nonneg_right _ hn'.le
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (hz' i) (hs i))

end CutTemplate
end StatMech.Tiles
