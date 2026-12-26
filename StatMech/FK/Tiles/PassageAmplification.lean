module

public import StatMech.FK.Tiles.JointMoments

/-!
# Amplifying a conditional passage moment

Keep a parent trace fixed while exposing the smaller buffers in one color class.
If every passage contributes to at least `ℓ` smaller counts, a maximum over `m` colors
amplifies the local exponential rate by a factor `ℓ / m`. The cover and the one-rate
estimate on each small buffer are inputs. The buffers of different colors may overlap.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles.Diagram

variable {M : ℕ} [NeZero M] {D : Diagram M} {lam t t₀ L C : ℝ} {cap : Flag M → Flag M}
    {σ : Tile M → Bool} {R U : Finset (Tile M)} {X Y : (Tile M → Bool) → ℝ}

/-- Multiply by an observable known on the finer trace, keeping the coarser trace fixed. -/
theorem TraceBound.mul_of_subset (h : D.TraceBound lam cap σ U X L)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hL : 0 ≤ L) (hR : R ⊆ U)
    (hY : SwitchLocal U Y) (hy : ∀ τ, 0 ≤ Y τ) (hb : D.TraceBound lam cap σ R Y C) :
    D.TraceBound lam cap σ R (fun τ ↦ X τ * Y τ) (L * C) := by
  intro η S
  let F := fun τ ↦ if switchTrace R τ = η then Y τ else 0
  have hf : SwitchLocal U F := by
    intro τ υ he
    have eq : switchTrace R τ = switchTrace R υ := by
      funext v
      by_cases hv : v ∈ R
      · simp [switchTrace, hv, he v (hR hv)]
      simp [switchTrace, hv]
    simp only [F, eq, hY τ υ he]
  have step := h.mul_le h₀ h₁ hf (fun τ ↦ by unfold F; split <;> simp [hy])
  rw [bondMean, bondMean, ← mul_div_assoc, div_le_div_iff_of_pos_right
    (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty)] at step
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb η) hL)
  simpa only [F, S, fkSum, sum_filter, mul_ite, mul_zero] using step

/-- Iterated conditioning within one group preserves any trace exposed at every step. -/
theorem ShellGroup.trace_moment_le {G : ShellGroup M} (h : G.Moment D lam cap σ t L)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hL : 0 ≤ L)
    (hR : ∀ j < G.length, R ⊆ G.exposed j) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * G.total τ)) (L ^ G.length) := by
  let F (j : ℕ) (τ : Tile M → Bool) := exp (t * ∑ i ∈ range j, (G.count i τ : ℝ))
  have step (j : ℕ) (hj : j ≤ G.length) : D.TraceBound lam cap σ R (F j) (L ^ j) := by
    induction j with
    | zero =>
      have he : F 0 = 1 := by funext τ; simp [F]
      rw [he, pow_zero]
      intro η S
      rw [one_mul]
    | succ j ih =>
      have hF : SwitchLocal (G.exposed j) (F j) := by
        intro τ υ he
        exact congrArg (fun x ↦ exp (t * x))
          (sum_congr rfl fun i hi ↦ G.past j hj i (mem_range.mp hi) τ υ he)
      have he : F (j + 1) = fun τ ↦ exp (t * G.count j τ) * F j τ := by
        funext τ
        unfold F
        rw [sum_range_succ, mul_add, exp_add, mul_comm]
      rw [he, pow_succ']
      exact (h j hj).mul_of_subset h₀ h₁ hL (hR j hj) hF (fun _ ↦ (exp_pos _).le)
        (ih (by omega))
  simpa only [total, Nat.cast_sum, F] using step G.length le_rfl

variable {m ℓ H : ℕ}

private theorem traceBound_of_sum (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (F : Fin m → (Tile M → Bool) → ℝ) (h : ∀ τ, X τ ≤ ∑ c, F c τ)
    (hb : ∀ c, D.TraceBound lam cap σ R (F c) C) :
    D.TraceBound lam cap σ R X (m * C) := by
  intro η S
  calc
    _ ≤ D.fkSum lam cap σ S (fun τ ↦ ∑ c, F c τ) := by
      refine sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (h _) ?_
      simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)).le
    _ = ∑ c, D.fkSum lam cap σ S (F c) := by
      simp only [fkSum, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ : Fin m, C * D.fkSum lam cap σ S 1 := sum_le_sum fun c _ ↦ hb c η
    _ = m * C * D.fkSum lam cap σ S 1 := by rw [mul_assoc]; simp

/-- **Amplification across color classes.** The local rate is `t₀` and each class has
at most `H` increments. An `ℓ`-fold cover gives a conditional moment at any nonnegative
rate `t` with `t * m ≤ t₀ * ℓ`, for the original parent trace. -/
theorem TraceBound.exp_of_groups (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : 0 ≤ t) (hL : 1 ≤ L) (hm : 0 < m) (hℓ : 0 < ℓ) (hrate : t * m ≤ t₀ * ℓ)
    (G : Fin m → ShellGroup M) (hlen : ∀ c, (G c).length ≤ H)
    (hR : ∀ c, ∀ j < (G c).length, R ⊆ (G c).exposed j)
    (hmom : ∀ c, (G c).Moment D lam cap σ t₀ L)
    (Z : (Tile M → Bool) → ℕ) (hZ : ∀ τ, ℓ * Z τ ≤ ∑ c, (G c).total τ) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * Z τ)) (m * L ^ H) := by
  let F (c : Fin m) (τ : Tile M → Bool) := exp (t₀ * (G c).total τ)
  refine traceBound_of_sum h₀ h₁ F ?_ ?_
  · intro τ
    obtain ⟨c, hc, hmax⟩ := exists_max_image univ (fun c ↦ (G c).total τ)
      ⟨⟨0, hm⟩, mem_univ _⟩
    have hsum : ℓ * Z τ ≤ m * (G c).total τ := by
      refine (hZ τ).trans ?_
      simpa using (sum_le_sum hmax : ∑ i, (G i).total τ ≤ ∑ _ : Fin m, (G c).total τ)
    have hsum' : (ℓ : ℝ) * Z τ ≤ (m : ℝ) * (G c).total τ := by exact_mod_cast hsum
    refine le_trans ?_ (single_le_sum (f := fun i ↦ F i τ) (fun _ _ ↦ (exp_pos _).le) hc)
    apply exp_le_exp.mpr
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hℓ : 0 < (ℓ : ℝ))
    calc
      _ = t * (ℓ * (Z τ : ℝ)) := by ring
      _ ≤ t * (m * ((G c).total τ : ℝ)) := mul_le_mul_of_nonneg_left hsum' ht
      _ ≤ t₀ * (G c).total τ * ℓ := by
        rw [← mul_assoc, mul_right_comm t₀]
        exact mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
  intro c
  rw [traceBound_iff h₀ h₁]
  intro η S hS
  have hc := ShellGroup.trace_moment_le (hmom c) h₀ h₁ (zero_le_one.trans hL) (hR c)
  exact ((traceBound_iff h₀ h₁).mp hc η hS).trans (pow_le_pow_right₀ hL (hlen c))

/-- Exponential tails with the same amplified rate and prefactor, on every parent trace. -/
theorem TraceBound.tail_of_groups (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : 0 ≤ t) (hL : 1 ≤ L) (hm : 0 < m) (hℓ : 0 < ℓ) (hrate : t * m ≤ t₀ * ℓ)
    (G : Fin m → ShellGroup M) (hlen : ∀ c, (G c).length ≤ H)
    (hR : ∀ c, ∀ j < (G c).length, R ⊆ (G c).exposed j)
    (hmom : ∀ c, (G c).Moment D lam cap σ t₀ L)
    (Z : (Tile M → Bool) → ℕ) (hZ : ∀ τ, ℓ * Z τ ≤ ∑ c, (G c).total τ) (k : ℕ) :
    D.TraceBound lam cap σ R (fun τ ↦ if k ≤ Z τ then 1 else 0)
      (m * L ^ H * exp (-(t * k))) :=
  tail_of_exp h₀ h₁ ht Z (exp_of_groups h₀ h₁ ht hL hm hℓ hrate G hlen hR hmom Z hZ) k

/-- A fixed positive local rate permits the multiplicity to be chosen before the mesh,
the diagram and the parent patch. -/
theorem exists_passage_multiplicity (ht₀ : 0 < t₀) (t : ℝ) (m : ℕ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ t * m ≤ t₀ * ℓ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t * m / t₀)
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  rw [mul_comm t₀, ← div_le_iff₀ ht₀]
  exact hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))

/-! ### Finite colored families of raw square crossings -/

/-- The maximum number of flag-disjoint crossings of a square annulus of radii `s, 2s`. -/
def rawSquareCount (D : Diagram M) (x : Tile M) (s : ℕ) (τ : Tile M → Bool) : ℕ :=
  Nat.findGreatest (D.rawPassages (.square x s) τ) (4 * (2 * s + 1) ^ 2)

omit [NeZero M] in
theorem le_rawSquareCount {x : Tile M} {s k : ℕ} :
    k ≤ D.rawSquareCount x s σ ↔ D.rawPassages (.square x s) σ k := by
  constructor
  · intro hk
    have h₀ : D.rawPassages (.square x s) σ 0 := ⟨∅, by simp⟩
    obtain ⟨A, ha, hA⟩ := Nat.findGreatest_spec (PointShell.rawPassages_le h₀) h₀
    exact ⟨A, hk.trans ha, hA⟩
  intro h
  exact Nat.le_findGreatest (PointShell.rawPassages_le h) h

variable {ι : Type*}

-- Enumerating a class preserves multiplicities even when different indices have equal counts.
private theorem group_of_finset (s : Finset ι) (E : ι → Finset (Tile M))
    (W : ι → (Tile M → Bool) → ℕ)
    (hpast : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → SwitchLocal (E j) (fun τ ↦ (W i τ : ℝ)))
    (hR : ∀ i ∈ s, R ⊆ E i)
    (hmom : ∀ i ∈ s, D.TraceBound lam cap σ (E i) (fun τ ↦ exp (t₀ * W i τ)) L) :
    ∃ G : ShellGroup M, G.length = #s ∧ (∀ j < G.length, R ⊆ G.exposed j) ∧
      G.Moment D lam cap σ t₀ L ∧ ∀ τ, G.total τ = ∑ i ∈ s, W i τ := by
  let e := s.equivFin.symm
  let G : ShellGroup M := {
    length := #s
    exposed j := if h : j < #s then E (e ⟨j, h⟩) else ∅
    count j := if h : j < #s then W (e ⟨j, h⟩) else 0
    past := by
      intro j hj i hi
      simp only [dite_eq_left hj, dite_eq_left (hi.trans hj)]
      refine hpast _ (e ⟨i, hi.trans hj⟩).property _ (e ⟨j, hj⟩).property ?_
      exact fun h ↦ hi.ne (congrArg Fin.val (e.injective (Subtype.ext h))) }
  refine ⟨G, rfl, ?_, ?_, ?_⟩
  · intro j hj
    simpa only [G, dite_eq_left (show j < #s from hj)] using hR _ (e ⟨j, hj⟩).property
  · intro j hj
    simpa only [G, dite_eq_left (show j < #s from hj)] using hmom _ (e ⟨j, hj⟩).property
  intro τ
  unfold ShellGroup.total
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ G.count j τ), ← sum_coe_sort s (fun i ↦ W i τ)]
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  simp only [G, dite_eq_left j.isLt]

/-- **Amplification on a finite colored cover.** Each small square uses its own switch
trace outside radius `3 * r i`. Within a color, disjoint enlarged squares ensure that
this trace determines the other raw counts. Only the small squares need a moment input. -/
theorem TraceBound.exp_of_colored_squares (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (ht : 0 ≤ t) (hL : 1 ≤ L) (hm : 0 < m) (hℓ : 0 < ℓ) (hrate : t * m ≤ t₀ * ℓ)
    (s : Finset ι) (x : ι → Tile M) (r : ι → ℕ) (color : ι → Fin m)
    (hlen : ∀ c, #{i ∈ s | color i = c} ≤ H)
    (hR : ∀ i ∈ s, ∀ v ∈ R, ¬Near (3 * r i) (x i) v)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → color i = color j →
      Disjoint {v | Near (3 * r i) (x i) v} {v | Near (3 * r j) (x j) v})
    (hmom : ∀ i ∈ s, D.TraceBound lam cap σ (univ.filter fun v ↦ ¬Near (3 * r i) (x i) v)
      (fun τ ↦ exp (t₀ * D.rawSquareCount (x i) (r i) τ)) L)
    (Z : (Tile M → Bool) → ℕ)
    (hZ : ∀ τ, ℓ * Z τ ≤ ∑ i ∈ s, D.rawSquareCount (x i) (r i) τ) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * Z τ)) (m * L ^ H) := by
  let E (i : ι) := univ.filter fun v ↦ ¬Near (3 * r i) (x i) v
  let W (i : ι) := D.rawSquareCount (x i) (r i)
  let T (c : Fin m) := s.filter fun i ↦ color i = c
  have step (c : Fin m) : ∃ G : ShellGroup M, G.length = #(T c) ∧
      (∀ j < G.length, R ⊆ G.exposed j) ∧ G.Moment D lam cap σ t₀ L ∧
      ∀ τ, G.total τ = ∑ i ∈ T c, W i τ := by
    refine group_of_finset (T c) E W ?_ ?_ (fun i hi ↦ hmom i (mem_filter.mp hi).1)
    · intro i hi j hj hne τ υ he
      obtain ⟨hsi, hci⟩ := mem_filter.mp hi
      obtain ⟨hsj, hcj⟩ := mem_filter.mp hj
      have hd := hsep i hsi j hsj hne (hci.trans hcj.symm)
      have eq : ∀ v ∈ (PassagePatch.square (x i) (r i)).buffer, τ v = υ v := by
        rintro v ⟨a, b, ha, hb, e⟩
        exact he v (mem_filter.mpr ⟨mem_univ _, Set.disjoint_left.mp hd
          ⟨a, b, by omega, by omega, e⟩⟩)
      apply congrArg Nat.cast
      apply Nat.le_antisymm
      · exact le_rawSquareCount.mpr ((rawPassages_congr eq _).mp (le_rawSquareCount.mp le_rfl))
      exact le_rawSquareCount.mpr ((rawPassages_congr eq _).mpr (le_rawSquareCount.mp le_rfl))
    exact fun i hi v hv ↦ mem_filter.mpr ⟨mem_univ _, hR i (mem_filter.mp hi).1 v hv⟩
  choose G hlen' hR' hmom' htotal using step
  refine exp_of_groups h₀ h₁ ht hL hm hℓ hrate G
    (fun c ↦ (hlen' c).trans_le (hlen c)) hR' hmom' Z (fun τ ↦ (hZ τ).trans_eq ?_)
  exact (sum_fiberwise s color (fun i ↦ W i τ)).symm.trans
    (sum_congr rfl fun c _ ↦ (htotal c τ).symm)

/-- At small mesh radii a deterministic bound suffices, for any exterior trace. -/
theorem TraceBound.exp_of_bounded {N : ℕ} (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (ht : 0 ≤ t)
    (Z : (Tile M → Bool) → ℕ) (hZ : ∀ τ, Z τ ≤ N) (hC : exp (t * N) ≤ C) :
    D.TraceBound lam cap σ R (fun τ ↦ exp (t * Z τ)) C := by
  intro η S
  simp only [fkSum, Pi.one_apply, mul_one, mul_sum]
  refine sum_le_sum fun A _ ↦ ?_
  rw [mul_comm C]
  refine mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hZ _)) ht)).trans hC) ?_
  simpa [fkSum] using (D.fkSum_one_pos cap σ h₀ h₁ {A} (singleton_nonempty A)).le

/-- Forget the exterior trace to obtain the marginal test for a buffered passage count. -/
theorem TraceBound.bondMean_le (h : D.TraceBound lam cap σ R X L)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) : D.bondMean lam cap σ X ≤ L := by
  have he : D.bondMean lam cap σ 1 = 1 :=
    div_self (D.fkSum_one_pos cap σ h₀ h₁ univ univ_nonempty).ne'
  simpa only [Pi.one_apply, mul_one, he] using h.mul_le h₀ h₁
    (Y := 1) (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)

end StatMech.Tiles.Diagram
