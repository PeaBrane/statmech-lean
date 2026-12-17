module

public import StatMech.CFT.Atlas
public import StatMech.CFT.Exchange
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Two-spin generation in the three-state model

A first appearance at depth three would give a nonzero triple matrix element. We rule
this out from a chiral atlas and the local pair channels of §9. Stability under one more
spin then handles every higher depth. The construction of the filtered radial space,
its primary tests and the channel decompositions are inputs.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech.ThreeState

variable {n : ℕ} {D : (Fin n → ℂ) → ℂ}

/-- A local exponent in fifteenths, required only at simple diagonals. -/
def PairOrder (u : (Fin n → ℂ) → ℝ) (p : Fin n × Fin n) (k : ℤ) : Prop :=
  ∀ y : Fin n → ℂ, y p.1 = y p.2 → (∀ q ∈ pairs n, y q.1 = y q.2 → q = p) →
    ∃ M : ℝ, ∀ᶠ z in 𝓝 y, Function.Injective z →
      u z ≤ M * ‖z p.1 - z p.2‖ ^ ((k : ℝ) / 15)

private theorem PairOrder.on_line {x b : Fin n → ℂ} {u : (Fin n → ℂ) → ℝ}
    {p : Fin n × Fin n} {k : ℤ} (h : PairOrder u p k) (hb : Function.Injective b)
    (ha : Set.InjOn (collisionTime x b) ↑(pairs n)) (hp : p ∈ pairs n) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝[≠] (collisionTime x b p),
      u (line x b w) ≤ M * ‖w - collisionTime x b p‖ ^ ((k : ℝ) / 15) := by
  let z := collisionTime x b p
  have huniq (q) (hq : q ∈ pairs n) (he : line x b z q.1 = line x b z q.2) : q = p :=
    ha hq hp ((line_eq_iff x hb hq z).mp he).symm
  obtain ⟨M, hM⟩ := h (line x b z) ((line_eq_iff x hb hp z).mpr rfl) huniq
  refine ⟨M * ‖b p.1 - b p.2‖ ^ ((k : ℝ) / 15), ?_⟩
  have hc := (differentiable_line x b z).continuousAt.continuousWithinAt (s := {z}ᶜ)
  let S := (pairs n).image (collisionTime x b)
  have he : z ∉ S.erase z := notMem_erase _ _
  have hr : ∀ᶠ w in 𝓝[≠] z, Function.Injective (line x b w) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds he] with w hw
    exact fun hwz ↦ injective_line hb fun h' ↦ hw (mem_erase.mpr ⟨hwz, h'⟩)
  filter_upwards [hc.tendsto.eventually hM, hr] with w hw hw'
  have hbound := hw hw'
  rwa [line_sub x hb hp, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← mul_assoc] at hbound

/-- The degree inequality (9.1) in one chirality, allowing arbitrary signed pair
orders and arbitrary output weight in fifteenths. -/
theorem ChiralAtlas.degree_bound (A : ChiralAtlas D) {j : ℤ}
    (hd : A.Dilation (((j : ℝ) - n) / 15)) {x : Fin n → ℂ}
    (hx : Function.Injective x) (hne : D x ≠ 0) (k : Fin n × Fin n → ℤ)
    (hk : ∀ p ∈ pairs n, PairOrder A.length p (k p)) :
    (n : ℤ) + ∑ p ∈ pairs n, k p ≤ j := by
  obtain ⟨b, hb, ha⟩ := generic_line x hx
  let u := A.length ∘ line x b
  have hu (w) : 0 ≤ u w := A.length_nonneg _
  have h0 := origin_regular hx hb
  have hp : 0 < u 0 := by
    obtain ⟨d, f, c, _, he⟩ := A.branches x hb 0 h0
    obtain ⟨hf, hD⟩ := he.self_of_nhds
    rw [show u 0 = _ from hf, norm_pos_iff]
    intro hz
    have hline : line x b 0 = x := by funext i; simp [line]
    apply hne
    simpa [hline, hz] using hD
  have hdeg : 0 ≤ (j : ℝ) - n + ∑ p ∈ pairs n, ((-k p : ℤ) : ℝ) := by
    refine divisor_exponent_nonneg (pairs n) (collisionTime x b) (fun p ↦ -k p) ha
      (u := fun w ↦ u w ^ 15) (fun w ↦ pow_nonneg (hu w) _) ?_ ?_
      ⟨0, h0, pow_pos hp 15⟩ (K := (A.length b + 1) ^ 15) ?_
    · intro w hw
      obtain ⟨d, f, c, hd', he⟩ := A.branches x hb w hw
      exact (SupportedAt.of_local_norm hd' (he.mono fun _ e ↦ e.1)).pow 15
    · intro p hmem
      obtain ⟨M, hm⟩ := (hk p hmem).on_line hb ha hmem
      apply local_clearing hu (M := M)
      simpa only [u, Function.comp_apply, Int.cast_neg, neg_neg] using hm
    · have ht := A.limit_at_infinity hd.homogeneous x hb
      filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)),
        tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with w hw hw'
      have hpow := pow_le_pow_left₀ (hu w)
        ((div_le_iff₀ (Real.rpow_pos_of_pos hw' _)).mp hw.le) 15
      rw [mul_pow, ← Real.rpow_mul_natCast hw'.le, Nat.cast_ofNat,
        div_mul_cancel₀ _ (by norm_num : (15 : ℝ) ≠ 0)] at hpow
      exact hpow
  simp only [Int.cast_neg, sum_neg_distrib] at hdeg
  have h : (n : ℝ) + ∑ p ∈ pairs n, (k p : ℝ) ≤ j := by linarith
  exact_mod_cast h

namespace Generation

/-- Chiral fusion graph (8.1), with labels in the order of `scaledWeight`.
Label 4 is the spin, 5 the parafermion, and 2 and 3 the thermal doublet. -/
def SpinEdge (i b : Fin 6) : Prop :=
  i = 4 ∨ b = 4 ∨ (i = 5 ∧ (b = 2 ∨ b = 3)) ∨ (b = 5 ∧ (i = 2 ∨ i = 3))

instance (i b : Fin 6) : Decidable (SpinEdge i b) := by unfold SpinEdge; infer_instance

/-- A possible intermediate sector when a third spin is tested against a new primary.
The equal-charge gap uses vacuum exclusion and simplicity of the charged spins,
with the old spin copies killed by the shorter-word identity. The neutral gap is the
centered energy bound after removing the vacuum. Only left fusion is needed. -/
structure Sector (b : Fin 6) (same : Bool) (i j : Fin 6) : Prop where
  edge : SpinEdge i b
  loop : phase i ^ 2 = phase j ^ 2
  exchange : same = true → phase i = phase j
  charged : same = true → 2 < scaledWeight i + scaledWeight j
  neutral : same = false → 12 ≤ scaledWeight i + scaledWeight j

/-- For output 3 no channel survives, so any lower order works. For output 7/5
the remaining predecessor is 2/3, giving the improved order 8. -/
def lower (b : Fin 6) (same : Bool) : ℤ :=
  if b = 4 then if same then 4 else -2
  else if b = 5 then 4 else if b = 1 then 15 else 8

theorem Sector.order {b i j : Fin 6} {same : Bool} (h : Sector b same i j) :
    lower b same ≤ scaledWeight i - 2 := by
  have gap : 2 < scaledWeight i + scaledWeight j := by
    cases he : same
    · exact lt_of_lt_of_le (by decide : (2 : ℤ) < 12) (h.neutral he)
    · exact h.charged he
  have hi : i ≠ 4 := by
    rintro rfl
    have hj : j = 4 := by
      rcases (phase_sq_eq_iff _ _).mp h.loop with e | e
      · exact e.symm
      · simp [Opposite] at e
    subst j
    exact (by decide : ¬ (2 < scaledWeight 4 + scaledWeight 4)) gap
  have hv (he : same = true) : i ≠ 0 := by
    rintro rfl
    have hj := phase_injective (h.exchange he)
    subst j
    exact (by decide : ¬ (2 < scaledWeight 0 + scaledWeight 0)) gap
  have table : ∀ (a c : Fin 6) (e : Bool), SpinEdge a c → a ≠ 4 → (e = true → a ≠ 0) →
      lower c e ≤ scaledWeight a - 2 := by decide
  exact table i b same h.edge hi hv

abbrev Config := Fin 3 → ℂ
abbrev Pair := Fin 3 × Fin 3

/-- Even with one equal-charge pair and two opposite pairs, a spin output
would need weight at least 3/15. Other outputs are ruled out uniformly. -/
theorem triple_cost (b : Fin 6) (s : Fin 3 → Bool) :
    scaledWeight b < 3 + ∑ p ∈ pairs 3, lower b (s p.1 == s p.2) := by
  have h : pairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have table : ∀ (a : Fin 6) (x y z : Bool), scaledWeight a <
      3 + (lower a (x == y) + (lower a (x == z) + lower a (y == z))) := by decide
  exact table b (s 0) (s 1) (s 2)

/-- On the cover ξ¹⁵ = zᵢ − zⱼ each sector has a continuous residual column.
A sector can include any number of copies. No linear independence is required. -/
structure PairGerm (b : Fin 6) (same : Bool) (u : Config → ℝ) (p : Pair) (y : Config) where
  sectors : Finset (Fin 6 × Fin 6)
  allowed : ∀ q ∈ sectors, Sector b same q.1 q.2
  dim : ℕ
  residual : Fin 6 × Fin 6 → Config × ℂ → EuclideanSpace ℂ (Fin dim)
  regular : ∀ q ∈ sectors, ContinuousAt (residual q) (y, 0)
  expansion : ∀ᶠ w in 𝓝 (y, (0 : ℂ)), Function.Injective w.1 →
    w.2 ^ 15 = w.1 p.1 - w.1 p.2 →
      u w.1 = ‖∑ q ∈ sectors, w.2 ^ (scaledWeight q.1 - 2) • residual q w‖

variable {b : Fin 6} {same : Bool} {u : Config → ℝ} {p : Pair} {y : Config}

theorem PairGerm.bound (G : PairGerm b same u p y) (hp : p ∈ pairs 3) (hy : y p.1 = y p.2) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 y, Function.Injective z →
      u z ≤ M * ‖z p.1 - z p.2‖ ^ ((lower b same : ℝ) / 15) := by
  let root (a : ℂ) := a ^ (((15 : ℕ) : ℂ)⁻¹)
  let lift (z : Config) := (z, root (z p.1 - z p.2))
  let K (q) := ‖G.residual q (y, 0)‖ + 1
  have ht : Tendsto lift (𝓝 y) (𝓝 (y, 0)) := by
    refine tendsto_id.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hn : Tendsto (fun z : Config ↦ ‖z p.1 - z p.2‖) (𝓝 y) (𝓝 0) := by
      simpa [hy] using (((continuous_apply p.1).sub (continuous_apply p.2)).norm.tendsto y)
    simpa only [root, Complex.norm_cpow_inv_nat, Real.zero_rpow (by norm_num :
      (((15 : ℕ) : ℝ)⁻¹) ≠ 0)] using
      hn.rpow_const (Or.inr (by norm_num : 0 ≤ ((15 : ℕ) : ℝ)⁻¹))
  have hr : ∀ᶠ z in 𝓝 y, ∀ q ∈ G.sectors, ‖G.residual q (lift z)‖ < K q := by
    rw [eventually_all_finset]
    exact fun q hq ↦ ((G.regular q hq).norm.tendsto.comp ht).eventually
      (gt_mem_nhds (lt_add_one _))
  have hs : ∀ᶠ z in 𝓝 y, ‖z p.1 - z p.2‖ < 1 :=
    (((continuous_apply p.1).sub (continuous_apply p.2)).norm.continuousAt).eventually
      (gt_mem_nhds (by simp [hy]))
  refine ⟨∑ q ∈ G.sectors, K q, ?_⟩
  filter_upwards [ht.eventually G.expansion, hr, hs] with z he hz hs'
  intro hinj
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (mem_filter.mp hp).2.ne))
  have hpow : (lift z).2 ^ 15 = z p.1 - z p.2 := Complex.cpow_nat_inv_pow _ (by decide)
  rw [he hinj hpow, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq ↦ ?_)
  have hx (k : ℤ) : ‖(lift z).2 ^ k‖ = ‖z p.1 - z p.2‖ ^ ((k : ℝ) / 15) := by
    dsimp only [lift, root]
    rw [norm_zpow, Complex.norm_cpow_inv_nat,
      ← Real.rpow_mul_intCast hn.le, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]
  rw [norm_smul, hx, mul_comm]
  refine mul_le_mul (hz q hq).le (Real.rpow_le_rpow_of_exponent_ge hn hs'.le ?_)
    (Real.rpow_nonneg hn.le _) ((norm_nonneg _).trans (hz q hq).le)
  exact div_le_div_of_nonneg_right (by exact_mod_cast (G.allowed q hq).order) (by norm_num)

/-- A triple tested against a primary orthogonal to all shorter words vanishes
as soon as its pair expansions obey the sector restrictions. -/
theorem triple_vanishes {F : Config → ℂ} (A : ChiralAtlas F) (s : Fin 3 → Bool)
    (hd : A.Dilation (((scaledWeight b : ℝ) - 3) / 15))
    (hg : ∀ p ∈ pairs 3, ∀ y : Config, y p.1 = y p.2 →
      (∀ q ∈ pairs 3, y q.1 = y q.2 → q = p) →
      Nonempty (PairGerm b (s p.1 == s p.2) A.length p y))
    {x : Config} (hx : Function.Injective x) : F x = 0 := by
  by_contra hne
  apply (triple_cost b s).not_ge
  refine A.degree_bound (j := scaledWeight b) (by simpa using hd) hx hne
    (fun p ↦ lower b (s p.1 == s p.2)) ?_
  intro p hp y hy hu
  obtain ⟨G⟩ := hg p hp y hy hu
  exact G.bound hp hy

/-- Closed reducing spaces generated by words of length at most `n`. The step
condition says that appending a spin preserves inclusions of generated spaces.
It is the point where bounded spin insertion and transfer to descendants enter. -/
structure SpinTower (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  V : ℕ → ClosedSubmodule ℂ H
  mono : Monotone V
  step : ∀ n m, V n ≤ V m → V (n + 1) ≤ V (m + 1)
  dense : (⨆ n, V n) = ⊤

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Stability at a single depth implies generation at that depth. -/
theorem SpinTower.stabilize (T : SpinTower H) {k : ℕ} (h : T.V (k + 1) ≤ T.V k) :
    T.V k = ⊤ := by
  apply top_unique
  rw [← T.dense]
  apply iSup_le
  intro n
  induction n with
  | zero => exact T.mono (Nat.zero_le _)
  | succ n ih => exact (T.step n k ih).trans h

/-- Primary tests against three spins in the quotient by the shorter words.
The separation hypothesis includes Ward transfer from primary to descendant bras.
Only triples require analytic input, independently of the final word length. -/
theorem two_spin_generation (T : SpinTower H) {I : Type*}
    (triple : (Fin 3 → Bool) → Config → H)
    (test : I → (H ⧸ (T.V 2).toSubmodule) →ₗ[ℂ] ℂ) (label : I → Fin 6)
    (separate : (∀ i s x, Function.Injective x →
      test i ((T.V 2).toSubmodule.mkQ (triple s x)) = 0) → T.V 3 ≤ T.V 2)
    (charts : ∀ i s, ∃ A : ChiralAtlas
        (fun x ↦ test i ((T.V 2).toSubmodule.mkQ (triple s x))),
      A.Dilation (((scaledWeight (label i) : ℝ) - 3) / 15) ∧
      ∀ p ∈ pairs 3, ∀ y : Config, y p.1 = y p.2 →
        (∀ q ∈ pairs 3, y q.1 = y q.2 → q = p) →
        Nonempty (PairGerm (label i) (s p.1 == s p.2) A.length p y)) :
    T.V 2 = ⊤ := by
  apply T.stabilize
  apply separate
  intro i s x hx
  obtain ⟨A, hd, hg⟩ := charts i s
  exact triple_vanishes A s hd hg hx

/-- The primary multiplicity bound for a space spanned by the four ordered
pair coefficients. In the paper these are the primary spaces outside the vacuum
and the two original spins. The exchange relation also excludes every label
outside the diagonal and the two doublets, without assuming a finite dimension. -/
theorem primary_multiplicity {M : Type*} [AddCommGroup M] [Module ℂ M]
    (i j : Fin 6) (v : Bool × Bool → M)
    (hs : Submodule.span ℂ (Set.range v) = ⊤)
    (he : ∀ a b, phase i • v (a, b) = phase j • v (b, a)) :
    Module.Finite ℂ M ∧
      Module.finrank ℂ M ≤ if i = j then 3 else if Opposite i j then 1 else 0 := by
  refine ⟨Module.Finite.of_fg_top (hs ▸ Submodule.fg_span (Set.finite_range v)), ?_⟩
  have bound {k : ℕ} (w : Fin k → M)
      (hw : ∀ a b, v (a, b) ∈ Submodule.span ℂ (Set.range w)) : Module.finrank ℂ M ≤ k := by
    have h : Submodule.span ℂ (Set.range w) = ⊤ := by
      apply top_unique
      rw [← hs]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact hw a b
    simpa using finrank_le_of_span_eq_top h
  have rev (S : Submodule ℂ M) (h : v (false, true) ∈ S) : v (true, false) ∈ S := by
    apply (S.smul_mem_iff (phase_ne_zero i)).mp
    rw [he]
    exact S.smul_mem _ h
  split
  · apply bound (k := 3) ![v (false, false), v (false, true), v (true, true)]
    intro a b
    cases a <;> cases b
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact rev _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.subset_span ⟨2, rfl⟩
  next hij =>
    have diag (a) : v (a, a) = 0 := by
      by_contra h
      exact hij (phase_injective (smul_left_injective ℂ h (he a a)))
    split
    · apply bound (k := 1) (fun _ ↦ v (false, true))
      intro a b
      cases a <;> cases b
      · simp [diag]
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact rev _ (Submodule.subset_span ⟨0, rfl⟩)
      · simp [diag]
    next ho =>
      apply bound (k := 0) (fun _ ↦ 0)
      intro a b
      suffices v (a, b) = 0 by simp [this]
      by_contra h
      have hloop : phase i ^ 2 • v (a, b) = phase j ^ 2 • v (a, b) := by
        rw [sq, sq, mul_smul, he a b, smul_comm, he b a, mul_smul]
      exact ho (((phase_sq_eq_iff i j).mp (smul_left_injective ℂ h hloop)).resolve_left hij)

end Generation
end StatMech.ThreeState
