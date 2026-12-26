module

public import StatMech.FK.Tiles.TransferLaw

/-!
# Plane observables from consistent finite traces

At a fixed mesh, a successful window determines an insertion if any two sufficiently large
tori with the same switches there give the same answer. Any two successful windows of a plane
configuration can be read on a single torus by realizing their union. This constructs the plane
observable before invoking cylinder convergence or any almost sure closure estimate.
-/

@[expose] public section
noncomputable section
open Filter Finset Classical MeasureTheory
open scoped Topology
namespace StatMech.Tiles.LocalLaw

/-- Switches visible in a finite set of tiles. -/
def pattern (s : Finset (ℤ × ℤ)) (ω : Plane) : ↥s → Bool := fun x ↦ ω x.val

private theorem eventually_cast_injective (x y : ℤ) :
    ∀ᶠ m : ℕ in atTop, (x : ZMod m) = (y : ZMod m) → x = y := by
  filter_upwards [eventually_gt_atTop (y - x).natAbs] with m hm he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp he
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hm)
  omega

/-- Every switch pattern, even on a disconnected window, is realized on every sufficiently
large square torus. This is a set-theoretic statement independent of the torus law. -/
theorem eventually_surjective_pattern (s : Finset (ℤ × ℤ)) :
    ∀ᶠ m : ℕ in atTop, Function.Surjective (fun σ : Tile m → Bool ↦ pattern s (periodic σ)) := by
  let π (m : ℕ) (x : ↥s) : Tile m := (x.val.1, x.val.2)
  have hi : ∀ᶠ m in atTop, Function.Injective (π m) := by
    suffices h : ∀ᶠ m in atTop, ∀ x y, π m x = π m y → x = y from
      h.mono fun _ hm _ _ ↦ hm _ _
    refine eventually_all.mpr fun x ↦ eventually_all.mpr fun y ↦ ?_
    filter_upwards [eventually_cast_injective x.val.1 y.val.1,
      eventually_cast_injective x.val.2 y.val.2] with m h₁ h₂ he
    exact Subtype.ext (Prod.ext (h₁ (congrArg Prod.fst he)) (h₂ (congrArg Prod.snd he)))
  filter_upwards [hi] with m hm w
  exact ⟨Function.extend (π m) w (fun _ ↦ false),
    funext fun x ↦ hm.extend_apply w (fun _ ↦ false) x⟩

/-- The success test inspects only the switches in its window. A sufficiently large torus
must agree with all sufficiently late tori realizing the same successful pattern. The first
threshold may depend on the window, and the second may also depend on the first torus. -/
structure TraceConsistency (N : ℕ → ℕ) (s : ℕ → Finset (ℤ × ℤ))
    (F : ∀ k, (Tile (N k) → Bool) → ℂ) where
  grows : Tendsto N atTop atTop
  success : ∀ r, (↥(s r) → Bool) → Prop
  agree : ∀ r, ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ σ τ,
    success r (pattern (s r) (periodic σ)) →
    pattern (s r) (periodic σ) = pattern (s r) (periodic τ) → F k σ = F l τ

namespace TraceConsistency

variable {N : ℕ → ℕ} {s : ℕ → Finset (ℤ × ℤ)} {F : ∀ k, (Tile (N k) → Bool) → ℂ}
  (T : TraceConsistency N s F)

theorem exists_read (r : ℕ) :
    ∃ g : (↥(s r) → Bool) → ℂ, ∀ᶠ k in atTop, ∀ σ, T.success r (pattern (s r) (periodic σ)) →
      F k σ = g (pattern (s r) (periodic σ)) := by
  obtain ⟨k, hk, ha⟩ := ((T.grows.eventually (eventually_surjective_pattern (s r))).and
    (T.agree r)).exists
  choose realize hr using hk
  dsimp only at hr
  refine ⟨fun w ↦ F k (realize w), ?_⟩
  filter_upwards [ha] with l hl τ ht
  exact (hl (realize _) τ (by rwa [hr]) (hr _)).symm

/-- Read a pattern using a representative finite configuration. Only successful patterns
are used to define the plane insertion. -/
def read (r : ℕ) : (↥(s r) → Bool) → ℂ := (T.exists_read r).choose

theorem correct (r : ℕ) :
    ∀ᶠ k in atTop, ∀ σ, T.success r (pattern (s r) (periodic σ)) →
      F k σ = T.read r (pattern (s r) (periodic σ)) :=
  (T.exists_read r).choose_spec

/-- For each successful window every sufficiently large finite realization gives its reading. -/
theorem read_eq {r : ℕ} {ω : Plane} (h : T.success r (pattern (s r) ω)) :
    ∀ᶠ k in atTop, ∀ σ, pattern (s r) (periodic σ) = pattern (s r) ω →
      F k σ = T.read r (pattern (s r) ω) := by
  filter_upwards [T.correct r] with k hk σ he
  rw [← he] at h ⊢
  exact hk σ h

/-- Two successful windows agree by realizing their union on one large torus. -/
theorem read_eq_read {r t : ℕ} {ω : Plane} (hr : T.success r (pattern (s r) ω))
    (ht : T.success t (pattern (s t) ω)) :
    T.read r (pattern (s r) ω) = T.read t (pattern (s t) ω) := by
  obtain ⟨k, hk, hkr, hkt⟩ := ((T.grows.eventually
    (eventually_surjective_pattern (s r ∪ s t))).and ((T.read_eq hr).and (T.read_eq ht))).exists
  obtain ⟨σ, he⟩ := hk (pattern _ ω)
  exact (hkr σ (funext fun x ↦ congrFun he ⟨x.val, mem_union_left _ x.property⟩)).symm.trans
    (hkt σ (funext fun x ↦ congrFun he ⟨x.val, mem_union_right _ x.property⟩))

/-- The insertion read on any successful window, set to zero if no window succeeds. -/
def value (ω : Plane) : ℂ :=
  if h : ∃ r, T.success r (pattern (s r) ω) then T.read h.choose (pattern (s h.choose) ω) else 0

theorem correct_plane {r : ℕ} {ω : Plane} (h : T.success r (pattern (s r) ω)) :
    T.value ω = T.read r (pattern (s r) ω) := by
  have hex : ∃ t, T.success t (pattern (s t) ω) := ⟨r, h⟩
  rw [value, dite_eq_left hex]
  exact T.read_eq_read hex.choose_spec h

/-- A successful trace agrees with every sufficiently large torus realizing the pattern. -/
theorem value_eq {r : ℕ} {ω : Plane} (h : T.success r (pattern (s r) ω)) :
    ∀ᶠ k in atTop, ∀ σ, pattern (s r) (periodic σ) = pattern (s r) ω → F k σ = T.value ω := by
  rw [T.correct_plane h]
  exact T.read_eq h

/-- The insertion is strongly measurable everywhere, even without a closure assumption. -/
theorem stronglyMeasurable : StronglyMeasurable T.value := by
  have hm (A : Set ℂ) (hz : 0 ∉ A) : MeasurableSet (T.value ⁻¹' A) := by
    have he : T.value ⁻¹' A = ⋃ r, {ω | T.success r (pattern (s r) ω) ∧
        T.read r (pattern (s r) ω) ∈ A} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases hω : ∃ r, T.success r (pattern (s r) ω)
        · obtain ⟨r, hr⟩ := hω
          exact ⟨r, hr, T.correct_plane hr ▸ h⟩
        simp [value, hω, hz] at h
      · rintro ⟨r, hr, hA⟩
        rwa [T.correct_plane hr]
    rw [he]
    refine MeasurableSet.iUnion fun r ↦ ?_
    have hp : Measurable (pattern (s r)) := Measurable.of_eval fun x ↦ measurable_pi_apply x.val
    exact hp (Set.to_countable {w | T.success r w ∧ T.read r w ∈ A}).measurableSet
  apply Measurable.stronglyMeasurable
  intro A _
  by_cases hz : 0 ∈ A
  · simpa using (hm Aᶜ (by simpa using hz)).compl
  exact hm A hz

/-- Transfer any pointwise property stable on the tails of finite volumes. No uniform
positive lower bound is needed to transfer strict positivity. -/
theorem value_property {p : ℂ → Prop} (hp : ∀ᶠ k in atTop, ∀ σ, p (F k σ))
    {r : ℕ} {ω : Plane} (h : T.success r (pattern (s r) ω)) : p (T.value ω) := by
  obtain ⟨k, hk, hpk, hv⟩ := ((T.grows.eventually (eventually_surjective_pattern (s r))).and
    (hp.and (T.value_eq h))).exists
  obtain ⟨σ, he⟩ := hk (pattern _ ω)
  rw [← hv σ he]
  exact hpk σ

theorem norm_value_le {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ k in atTop, ∀ σ, ‖F k σ‖ ≤ C)
    (ω : Plane) : ‖T.value ω‖ ≤ C := by
  by_cases h : ∃ r, T.success r (pattern (s r) ω)
  · exact T.value_property (p := fun z ↦ ‖z‖ ≤ C) hb h.choose_spec
  simpa [value, h] using hC

/-- A real insertion stays real, including the zero convention on a failed trace. -/
theorem ofReal_value_re (hr : ∀ᶠ k in atTop, ∀ σ, ((F k σ).re : ℂ) = F k σ) :
    (fun ω ↦ ((T.value ω).re : ℂ)) = T.value := by
  funext ω
  by_cases h : ∃ r, T.success r (pattern (s r) ω)
  · exact T.value_property (p := fun z ↦ (z.re : ℂ) = z) hr h.choose_spec
  simp [value, h]

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- A pointwise positive real insertion has positive limiting mass. It suffices that one
window succeeds almost surely, and the finite lower bounds need not be uniform. -/
theorem integral_re_pos (hc : ∀ᵐ ω ∂μ, ∃ r, T.success r (pattern (s r) ω))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ k in atTop, ∀ σ, ‖F k σ‖ ≤ C)
    (hp : ∀ᶠ k in atTop, ∀ σ, 0 < (F k σ).re) :
    0 < ∫ ω, (T.value ω).re ∂μ := by
  have hi : Integrable T.value μ := Integrable.of_bound T.stronglyMeasurable.aestronglyMeasurable
    C (ae_of_all _ (T.norm_value_le hC hb))
  have hpos : ∀ᵐ ω ∂μ, 0 < (T.value ω).re := by
    filter_upwards [hc] with ω hω using
      T.value_property (p := fun z ↦ 0 < z.re) hp hω.choose_spec
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ (T.value ω).re := hpos.mono fun _ h ↦ h.le
  refine (integral_nonneg_of_ae hnonneg).lt_of_ne' fun he ↦ ?_
  obtain ⟨ω, hω, hz⟩ := (hpos.and ((integral_eq_zero_iff_of_nonneg_ae hnonneg hi.re).mp he)).exists
  exact hω.ne' hz

variable [∀ k, NeZero (N k)] {P : ∀ k, FiniteLaw (Tile (N k) → Bool)}

/-- Convert a finite consistency test to a local trace for the periodic cylinder limit.
The single mark tests all required closures jointly. -/
def localTrace (h : Converges atTop N (fun k ↦ mean (P k).prob) (fun f ↦ ∫ ω, f ω ∂μ))
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, T.success r (pattern (s r) ω))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ k in atTop, ∀ σ, ‖F k σ‖ ≤ C) :
    LocalTrace (h.cylinders s) F T.value where
  marks := 1
  closed r _ := T.success r
  read := T.read
  closes _ := hc
  correct r := by
    filter_upwards [T.correct r] with k hk σ hs using hk σ (hs 0)
  correct_plane r := ae_of_all _ fun _ hs ↦ T.correct_plane (hs 0)
  bound := ⟨C, hC, hb, ae_of_all _ (T.norm_value_le hC hb)⟩

/-- The torus expectations converge to the integral of the insertion constructed from
finite windows alone. The bound need only be uniform in the torus size at fixed mesh. -/
theorem tendsto (h : Converges atTop N (fun k ↦ mean (P k).prob) (fun f ↦ ∫ ω, f ω ∂μ))
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ r in atTop, T.success r (pattern (s r) ω))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ k in atTop, ∀ σ, ‖F k σ‖ ≤ C) :
    Tendsto (fun k ↦ (P k).mean (F k)) atTop (𝓝 (∫ ω, T.value ω ∂μ)) :=
  (T.localTrace h hc hC hb).tendsto

open Real Diagram

/-- The positive limiting mass required for the capped root follows from its finite trace
and the point-charge range. No convergence estimate for the normalizing constants is needed. -/
theorem integral_root_pos {lam : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    {D : ∀ k, Diagram (N k)} {cap : ∀ k, Flag (N k) → Flag (N k)} {a : ℕ → ℕ}
    (T : TraceConsistency N s (fun k σ ↦
      ((D k).loopInsertion lam (cap k) ((D k).rootTilt lam (a k)) σ : ℂ)))
    (hc : ∀ᵐ ω ∂μ, ∃ r, T.success r (pattern (s r) ω))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ k in atTop, ∀ σ,
      ‖((D k).loopInsertion lam (cap k) ((D k).rootTilt lam (a k)) σ : ℂ)‖ ≤ C)
    (hp : ∀ᶠ k in atTop, ∀ v, (D k).Point v →
      0 < (D k).charge v ∧ lam + (D k).charge v < π / 2) :
    0 < ∫ ω, (T.value ω).re ∂μ := by
  refine T.integral_re_pos hc hC hb ?_
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsin := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  filter_upwards [hp] with k hk σ
  rw [Complex.ofReal_re, loopInsertion, rootTilt]
  refine div_pos (mul_pos (by positivity) (mul_pos (prod_pos ?_) (by positivity))) (by positivity)
  intro v hv
  obtain ⟨hv₀, hv₁⟩ := hk v (mem_filter.mp hv).2
  exact pow_pos (div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hv₁⟩) hcos) _

end TraceConsistency
end StatMech.Tiles.LocalLaw
