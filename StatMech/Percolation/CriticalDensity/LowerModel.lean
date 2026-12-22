module

public import StatMech.Percolation.Excess
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Percolation on the line with bits indexed by pairs of integers

The law `lawZ K` of independent open pairs of integers, paths of open pairs whose steps obey a rule,
and three facts about events: events that depend on disjoint sets of pairs are independent, finitely
many decreasing events that depend on finitely many pairs are positively correlated, and
probabilities do not change under translations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Classical NNReal Finset Filter Topology
open OAI.ProductCylinder (law)
open Peapods.LongRange (Vertex Pair Config Connected InfiniteAt Adj)
namespace StatMech.Excess.Lower

/-! ### Events of independent bits -/

section Events
variable {E : Type} {A B : Set (E → Bool)} {S T : Set E} {p : E → Set.Icc (0 : ℝ) 1}

/-- The event `A` depends only on the bits in `S`. -/
def Det (S : Set E) (A : Set (E → Bool)) : Prop :=
  ∀ ω ω', (∀ e ∈ S, ω' e = ω e) → (ω' ∈ A ↔ ω ∈ A)

theorem Det.mono (h : S ⊆ T) (hA : Det S A) : Det T A :=
  fun ω ω' hω ↦ hA ω ω' fun e he ↦ hω e (h he)

theorem Det.inter (hA : Det S A) (hB : Det S B) : Det S (A ∩ B) :=
  fun ω ω' hω ↦ and_congr (hA ω ω' hω) (hB ω ω' hω)

theorem Det.compl (hA : Det S A) : Det S Aᶜ :=
  fun ω ω' hω ↦ not_congr (hA ω ω' hω)

theorem Det.iInter {I : Type*} {A : I → Set (E → Bool)} (hA : ∀ i, Det S (A i)) :
    Det S (⋂ i, A i) := fun ω ω' hω ↦ by
  simp only [Set.mem_iInter]
  exact forall_congr' fun i ↦ hA i ω ω' hω

theorem Det.measurableSet {J : Finset E} (hA : Det (J : Set E) A) : MeasurableSet A :=
  OAI.ProductCylinder.measurableSet_determined J A hA

theorem det_bit (e : E) (b : Bool) : Det {e} {ω | ω e = b} := fun ω ω' h ↦ by
  simp only [Set.mem_ofPred_eq, h e rfl]

/-- A measurable event that depends only on the bits in `S` is measurable for these bits. -/
theorem Det.measurable_bits (hA : Det S A) (hm : MeasurableSet A) :
    MeasurableSet[⨆ e ∈ S, MeasurableSpace.comap (fun ω : E → Bool ↦ ω e) inferInstance] A := by
  let f : (E → Bool) → E → Bool := fun ω e ↦ if e ∈ S then ω e else false
  have hf : @Measurable _ _ (⨆ e ∈ S, MeasurableSpace.comap (fun ω : E → Bool ↦ ω e) inferInstance)
      inferInstance f := by
    apply @Measurable.of_eval (E → Bool) E (fun _ ↦ Bool) (⨆ e ∈ S, _) _ f
    intro e
    by_cases he : e ∈ S
    · simp only [f, ite_eq_left he]
      exact Measurable.of_comap_le (le_iSup_of_le e (le_iSup_of_le he le_rfl))
    · simp only [f, ite_eq_right he]
      exact measurable_const
  have h : f ⁻¹' A = A := by
    ext ω
    exact hA ω (f ω) fun e he ↦ by simp only [f, ite_eq_left he]
  rw [← h]
  exact hf hm

theorem iIndepFun_law (p : E → Set.Icc (0 : ℝ) 1) :
    iIndepFun (fun e (ω : E → Bool) ↦ ω e) (law p) :=
  iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id

/-- Events that depend on disjoint sets of bits are independent. -/
theorem law_inter (hA : Det S A) (hB : Det T B) (hST : Disjoint S T) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) : (law p).real (A ∩ B) = (law p).real A * (law p).real B := by
  have h := indep_iSup_of_disjoint (fun e ↦ (measurable_pi_apply e).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_law p)) hST
  have := (Indep_iff _ _ _).mp h A B (hA.measurable_bits hAm) (hB.measurable_bits hBm)
  rw [Measure.real_def, this, ENNReal.toReal_mul]
  rfl

/-- Harris's inequality for a finite family of decreasing events of finitely many bits. -/
theorem harris_forall {I : Type*} [Fintype I] {A : I → Set (E → Bool)}
    (hA : ∀ i, ∃ J : Finset E, Det (J : Set E) (A i))
    (hm : ∀ i, Antitone fun ω ↦ ω ∈ A i) :
    ∏ i, (law p).real (A i) ≤ (law p).real (⋂ i, A i) := by
  choose J hJ using hA
  exact OAI.ProductCylinder.decreasing_forall (univ.biUnion J) p A (fun i ↦ (hJ i).mono
    (Finset.coe_subset.mpr (subset_biUnion_of_mem J (mem_univ i)))) hm

/-- Harris's inequality for two decreasing events of finitely many bits. -/
theorem harris_inter (hA : ∃ J : Finset E, Det (J : Set E) A)
    (hB : ∃ J : Finset E, Det (J : Set E) B) (hAm : Antitone fun ω ↦ ω ∈ A)
    (hBm : Antitone fun ω ↦ ω ∈ B) :
    (law p).real A * (law p).real B ≤ (law p).real (A ∩ B) := by
  have h := harris_forall (p := p) (A := fun b : Bool ↦ cond b A B)
    (by rintro (_ | _); exacts [hB, hA]) (by rintro (_ | _); exacts [hBm, hAm])
  rwa [Fintype.prod_bool, ← Set.inter_eq_iInter] at h

end Events

/-! ### Open pairs of integers -/

/-- Configurations of open and closed pairs of integers. -/
abbrev Conf := Sym2 ℤ → Bool

/-- The length `|x - y|` of the pair `{x, y}`. -/
def gap : Sym2 ℤ → ℕ :=
  Sym2.lift ⟨fun x y ↦ (x - y).natAbs, fun x y ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩

@[simp] theorem gap_mk (x y : ℤ) : gap s(x, y) = (x - y).natAbs := rfl

/-- Independent pairs of integers, open with probability `1 - exp (-K |x - y|)`. -/
def lawZ (K : ℕ → ℝ≥0) : Measure Conf := law fun e ↦ openProb (K (gap e))

instance (K : ℕ → ℝ≥0) : IsProbabilityMeasure (lawZ K) := by
  unfold lawZ; infer_instance

/-- A path of open pairs from `x` to `y` whose steps `u → v` all satisfy `A u v`. -/
def Conn (A : ℤ → ℤ → Prop) (ω : Conf) (x y : ℤ) : Prop :=
  Relation.ReflTransGen (fun u v ↦ A u v ∧ ω s(u, v) = true) x y

variable {K : ℕ → ℝ≥0} {A B : ℤ → ℤ → Prop} {ω ω' : Conf} {x y z : ℤ}

theorem Conn.imp (h : ∀ u v, A u v → ω s(u, v) = true → B u v ∧ ω' s(u, v) = true)
    (hc : Conn A ω x y) : Conn B ω' x y :=
  Relation.ReflTransGen.mono (fun u v huv ↦ h u v huv.1 huv.2) _ _ hc

theorem Conn.mono (h : ω ≤ ω') (hc : Conn A ω x y) : Conn A ω' x y :=
  hc.imp fun u v ha ho ↦ ⟨ha, Bool.eq_true_of_true_le (ho ▸ h s(u, v))⟩

theorem Conn.symm (hA : ∀ u v, A u v → A v u) (hc : Conn A ω x y) : Conn A ω y x := by
  induction hc with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨hA _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩ ih

theorem measurableSet_conn (A : ℤ → ℤ → Prop) (x y : ℤ) : MeasurableSet {ω | Conn A ω x y} :=
  OAI.CriticalZ3.measurableSet_rtg (fun (ω : Conf) u v ↦ A u v ∧ ω s(u, v) = true)
    (fun _ _ ↦ (MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)) x y

/-- The probability that the pair `e` is closed. -/
theorem lawZ_closed (K : ℕ → ℝ≥0) (e : Sym2 ℤ) :
    (lawZ K).real {ω | ω e = false} = Real.exp (-K (gap e)) := by
  have h : (lawZ K).map (fun ω ↦ ω e) =
      bernoulliMeasure true false (openProb (K (gap e))) := Measure.infinitePi_map_eval _ e
  have := map_measureReal_apply (μ := lawZ K) (measurable_pi_apply e)
    (measurableSet_singleton false)
  rw [h, bernoulliMeasure_real_apply _ (measurableSet_singleton _)] at this
  refine Eq.trans this.symm ?_
  simp [unitInterval.coe_symm_eq, openProb, Bond.activation]

theorem lawZ_open_le (K : ℕ → ℝ≥0) (e : Sym2 ℤ) :
    (lawZ K).real {ω | ω e = true} ≤ K (gap e) := by
  have h : {ω : Conf | ω e = true} = {ω | ω e = false}ᶜ := by ext ω; simp
  have hm : MeasurableSet {ω : Conf | ω e = false} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  rw [h, probReal_compl_eq_one_sub hm, lawZ_closed]
  have := Real.add_one_le_exp (-(K (gap e) : ℝ))
  linarith

/-! ### Translations -/

/-- The configuration seen from `a`. -/
def shift (a : ℤ) (ω : Conf) : Conf := fun e ↦ ω (Sym2.map (· + a) e)

theorem measurable_shift (a : ℤ) : Measurable (shift a) := by
  unfold shift; fun_prop

theorem lawZ_shift (K : ℕ → ℝ≥0) (a : ℤ) : (lawZ K).map (shift a) = lawZ K := by
  refine (law_map_comp (Sym2.map.injective (add_left_injective a)) _).trans ?_
  unfold lawZ
  congr 1
  funext e
  induction e using Sym2.ind with
  | _ x y => simp

theorem real_shift (K : ℕ → ℝ≥0) (a : ℤ) {A : Set Conf} (hA : MeasurableSet A) :
    (lawZ K).real (shift a ⁻¹' A) = (lawZ K).real A := by
  rw [← map_measureReal_apply (measurable_shift a) hA, lawZ_shift]

theorem conn_shift (a : ℤ) (h : ∀ u v, B u v ↔ A (u + a) (v + a)) :
    Conn B (shift a ω) x y ↔ Conn A ω (x + a) (y + a) := by
  constructor
  · intro hc
    exact Relation.ReflTransGen.lift (· + a) (fun u v huv ↦ ⟨(h u v).mp huv.1, huv.2⟩) _ _ hc
  · intro hc
    have := Relation.ReflTransGen.lift (p := fun u v ↦ B u v ∧ shift a ω s(u, v) = true) (· - a)
      (fun u v huv ↦ ⟨(h _ _).mpr (by simpa using huv.1), by simpa [shift] using huv.2⟩) _ _ hc
    simpa [Function.onFun, Conn] using this

/-! ### The density of the infinite cluster -/

/-- The cluster of `x` is infinite. -/
def InfAt (x : ℤ) : Set Conf := {ω | {y | Conn (fun _ _ ↦ True) ω x y}.Infinite}

theorem measurableSet_inf (x : ℤ) : MeasurableSet (InfAt x) :=
  OAI.CriticalZ3.measurableSet_infinite_fiber (fun ω y ↦ Conn (fun _ _ ↦ True) ω x y)
    (measurableSet_conn _ x)

/-- The density `θ_K` in terms of pairs of integers. -/
theorem lawZ_inf (K : ℕ → ℝ≥0) : (lawZ K).real (InfAt 0) = theta K := by
  have hmap : (lineLaw K).map (fun ω e ↦ ω (Sym2.map point e)) = lawZ K := by
    refine (law_map_comp (Sym2.map.injective point_injective) _).trans ?_
    unfold lawZ
    congr 1
    funext e
    induction e using Sym2.ind with
    | _ x y => rfl
  rw [theta, ← hmap, map_measureReal_apply (by fun_prop) (measurableSet_inf 0)]
  congr 1
  ext ω
  have hc (y : ℤ) : Conn (fun _ _ ↦ True) (fun e ↦ ω (Sym2.map point e)) 0 y ↔
      Connected ω 0 (point y) := by
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | @tail u v _ h ih =>
        by_cases huv : u = v
        · exact huv ▸ ih
        · exact ih.tail ⟨fun h ↦ huv (point_injective h), h.2⟩
    · intro h
      have := Relation.ReflTransGen.lift
        (p := fun u v ↦ True ∧ (fun e ↦ ω (Sym2.map point e)) s(u, v) = true)
        (fun x : Vertex 1 ↦ x 0) (fun u v huv ↦ ⟨trivial, by
          simpa [point_apply_zero] using huv.2⟩) _ _ h
      exact this
  have hs : Peapods.LongRange.cluster ω 0 =
      point '' {y | Conn (fun _ _ ↦ True) (fun e ↦ ω (Sym2.map point e)) 0 y} := by
    ext v
    simp only [Peapods.LongRange.cluster, Set.mem_ofPred_eq, Set.mem_image, hc]
    exact ⟨fun h ↦ ⟨v 0, by rwa [point_apply_zero], point_apply_zero v⟩, by
      rintro ⟨y, hy, rfl⟩; exact hy⟩
  simp only [InfiniteAt, InfAt, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hs, Set.infinite_image_iff point_injective.injOn]

theorem lawZ_inf_eq (K : ℕ → ℝ≥0) (x : ℤ) : (lawZ K).real (InfAt x) = theta K := by
  rw [← lawZ_inf, ← real_shift K x (measurableSet_inf 0)]
  congr 1
  ext ω
  simp only [InfAt, Set.mem_preimage, Set.mem_ofPred_eq]
  have h : {y | Conn (fun _ _ ↦ True) ω x y} =
      (· + x) '' {y | Conn (fun _ _ ↦ True) (shift x ω) 0 y} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq,
      conn_shift (A := fun _ _ ↦ True) (B := fun _ _ ↦ True) x fun _ _ ↦ Iff.rfl, zero_add]
    exact ⟨fun h ↦ ⟨y - x, by simpa using h, by simp⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩
  rw [h, Set.infinite_image_iff (add_left_injective x).injOn]

end StatMech.Excess.Lower
