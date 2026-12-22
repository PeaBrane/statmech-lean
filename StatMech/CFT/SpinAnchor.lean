module

public import StatMech.CFT.SpinSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrating the same-charge spin triples by successive collisions

The scalar expansion at a simple equal-charge collision recovers the lower moment
after stripping the two spin powers. Apply this to the four-spin metric and the
six-spin tree with three ordered negative pairs in §12 of the revised three-state
paper. Charge reversal gives the other sign. The tests below concern the limits
of the individual chart blocks, independent of the moment coefficients.
All collisions are successive, after the point limit.
-/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace StatMech.ThreeState
namespace Fusion

variable {n : ℕ} {s : Fin (n + 1) → Bool} {p : Pair n} {y : Points n}
  {C : RightCharts n} {A : PairChart C s p y} {W : WardData p}
  {F : Correlations} {g : ℂ}

private theorem Expansion.diagonal (E : Expansion A W F g) (he : s p.1 = s p.2)
    (hy : y p.1 = y p.2) (hx : Function.Injective (y ∘ p.2.succAbove)) :
    contract (E.L y) (fun i ↦ A.B i (star y)) =
      g * F n (fused s p) (y ∘ p.2.succAbove) := by
  rw [← level_zero W g F s y hx]
  refine (E.ward he).self_of_nhds.unique (hasSum_single (0, 0) ?_)
  rintro ⟨a, b⟩ h
  cases a <;> cases b <;> simp_all [level]

private theorem Expansion.spin_sheet_limit (E : Expansion A W F g) (hp : p ∈ pairs (n + 1))
    (he : s p.1 = s p.2) (hy : y p.1 = y p.2)
    (hx : Function.Injective (y ∘ p.2.succAbove)) {ι : Type*} {l : Filter ι}
    {w : ι → Points n × ℂ} (hw : Tendsto w l (𝓝 (y, 0))) (hs : ∀ᶠ j in l, Sheet p (w j)) :
    Tendsto (fun j ↦ (w j).2 * star (w j).2 * F (n + 1) s (w j).1) l
      (𝓝 (g * F n (fused s p) (y ∘ p.2.succAbove))) := by
  have hz := (lifted_tendsto hy).comp hw
  have hξ : Tendsto (fun j ↦ (w j).2) l (𝓝 (0 : ℂ)) :=
    (continuous_snd.tendsto _).comp hw
  have hr := (hξ.pow 9).smul (E.residual.continuousAt.tendsto.comp hz)
  have hv := (E.spin.continuousAt.tendsto.comp hz).add hr
  simp only [zero_pow (by decide : (9 : ℕ) ≠ 0), zero_smul, add_zero] at hv
  rw [← E.diagonal he hy hx]
  unfold contract
  have ht := tendsto_finsetSum univ fun i _ ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin C.dim ↦ ℂ) i).tendsto _).comp hv).mul
      ((A.analytic i).continuousAt.tendsto.comp hz.star)
  refine ht.congr' ?_
  filter_upwards [hs, hw.eventually E.scalar] with j hj hE
  have hn : (w j).2 ≠ 0 := by
    intro h
    exact hj.1.ne (mem_filter.mp hp).2.ne (sub_eq_zero.mp (hj.2.symm.trans (by simp [h])))
  rw [hE hj, pairValue, ite_eq_left he, channel, order, ite_eq_left he]
  simp only [zpow_neg_one, show -(-8 : ℤ) = (8 : ℕ) by decide, zpow_natCast, contract,
    Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsn : star (w j).2 ≠ 0 := star_ne_zero.mpr hn
  field_simp

/-- Leading physical limit at a simple equal-charge collision. The spectators may
move. Only the Ward sum at the diagonal is used, with no uniformity assumption. -/
theorem Expansion.spin_limit (E : Expansion A W F g) (hp : p ∈ pairs (n + 1))
    (he : s p.1 = s p.2) (hy : y p.1 = y p.2)
    (hx : Function.Injective (y ∘ p.2.succAbove)) :
    Tendsto (fun z ↦ (‖z p.1 - z p.2‖ ^ ((2 : ℝ) / 15) : ℝ) * F (n + 1) s z)
      (𝓝[{z | Function.Injective z}] y) (𝓝 (g * F n (fused s p) (y ∘ p.2.succAbove))) := by
  let ξ (z : Points n) := (z p.1 - z p.2) ^ (((15 : ℕ) : ℂ)⁻¹)
  have hξ : Tendsto ξ (𝓝 y) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hr : Tendsto (fun z : Points n ↦ ‖z p.1 - z p.2‖) (𝓝 y) (𝓝 0) := by
      simpa [hy] using (((continuous_apply p.1).sub (continuous_apply p.2)).norm.tendsto y)
    simpa only [ξ, Complex.norm_cpow_inv_nat, Real.zero_rpow (by norm_num :
      (((15 : ℕ) : ℝ)⁻¹) ≠ 0)] using
      hr.rpow_const (Or.inr (by norm_num : 0 ≤ ((15 : ℕ) : ℝ)⁻¹))
  have hw := (tendsto_id.prodMk_nhds hξ).mono_left
    (nhdsWithin_le_nhds (s := {z | Function.Injective z}))
  refine (E.spin_sheet_limit hp he hy hx hw ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨hz, Complex.cpow_nat_inv_pow _ (by decide)⟩
  filter_upwards with z
  simp only [id_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ξ,
    Complex.norm_cpow_inv_nat, ← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num [div_eq_mul_inv, mul_comm]

end Fusion

namespace SpinAnchor

open Fusion ProbeSewing ProductSupport SquareBox

variable {d n : ℕ}

/-- A tuple of points and the values of each block there. After a collision we
retain every attainable tuple of limiting values. -/
abbrev Samples (n d : ℕ) := (Fin n → ℂ) → (Fin d → ℂ) → Prop

def samples (C : Chart n) : Samples n C.dim :=
  fun x b ↦ ∃ h : x ∈ C.domain, ∀ i, b i = C.block i ⟨x, h⟩

/-- Only simple collisions of separated points are allowed. A sequence at the
next step consists of limits from this one, with no joint rate requirement. -/
def collide (p : Pair n) (D : Samples (n + 1) d) : Samples n d :=
  fun x b ↦ ∃ y : Points n, y p.1 = y p.2 ∧
    (∀ q ∈ pairs (n + 1), y q.1 = y q.2 → q = p) ∧
    x = y ∘ p.2.succAbove ∧ Function.Injective x ∧
    ∃ (w : ℕ → Points n) (a : ℕ → Fin d → ℂ), Tendsto w atTop (𝓝 y) ∧
      (∀ᶠ j in atTop, Function.Injective (w j) ∧ D (w j) (a j)) ∧
      ∀ i, Tendsto (fun j ↦ (‖w j p.1 - w j p.2‖ ^ ((2 : ℝ) / 15) : ℝ) * a j i)
        atTop (𝓝 (b i))

/-- At the last three separated points the selected block has the scalar
three-point shape and all others vanish. No spin correlations enter this test. -/
def calibrated (slot : Option (Fin d)) (D : Samples 3 d) : Prop :=
  ∃ x, Function.Injective x ∧
    D x (fun i ↦ if slot = some i then (threeFactor x : ℂ) else 0)

def Metric (C : Chart 4) : Prop :=
  C.spin = fourWord 0 ∧ calibrated C.slot (collide (2, 3) (samples C))

/-- In the word ------ fuse the three pairs in order, renumbering after each
removal. The intermediate words are +----, ++-- and +++. -/
def Triple (C : Chart 6) : Prop :=
  C.spin = (fun _ ↦ false) ∧
    calibrated C.slot (collide (2, 3) (collide (1, 2) (collide (0, 1) (samples C))))

private def ExpansionOn (D : Samples n d) (a : Fin d → ℂ) (F : Correlations)
    (s : Fin n → Bool) (r : ℂ) : Prop :=
  ∀ x b, D x b → ∑ i, a i * b i = r * F n s x

variable {F G : Correlations} {r : ℂ} {g : ℝ} {a : Fin d → ℂ}

private theorem expand {C : Chart n} {v : ℂ} (h : C.Reads F v) :
    ∃ a, C.slot.elim 0 a = v ∧ ExpansionOn (samples C) a F C.spin 1 := by
  obtain ⟨a, ha, hv⟩ := h
  refine ⟨a, hv, ?_⟩
  rintro x b ⟨hx, hb⟩
  simpa only [hb, one_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (congrFun ha ⟨x, hx⟩).symm

private theorem ExpansionOn.fuse {D : Samples (n + 1) d} {s : Fin (n + 1) → Bool}
    {B : Fusion.Basis s} (h : ExpansionOn D a F s r) (hB : B.Realizes F g)
    (p : Pair n) (hp : p ∈ pairs (n + 1)) (he : s p.1 = s p.2) :
    ExpansionOn (collide p D) a F (fused s p) (r * g) := by
  rintro _ b ⟨y, hy, hu, rfl, hx, w, v, hw, hs, hv⟩
  let c : Collision n := ⟨p, hp, y, hy, hu⟩
  have hw' : Tendsto w atTop (𝓝[{z | Function.Injective z}] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, hs.mono fun _ hj ↦ hj.1⟩
  have ht := (((hB.2 c).some.spin_limit hp he hy hx).comp hw').const_mul r
  have ht' := tendsto_finsetSum univ fun i _ ↦ (hv i).const_mul (a i)
  rw [mul_assoc]
  apply tendsto_nhds_unique ht'
  refine ht.congr' ?_
  filter_upwards [hs] with j hj
  dsimp only [Function.comp_apply]
  rw [mul_left_comm, ← h _ _ hj.2, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem ExpansionOn.finish {D : Samples 3 d} (h : ExpansionOn D a F (fun _ ↦ true) r)
    {slot : Option (Fin d)} (hc : calibrated slot D) (ht : ThreeForm F g) :
    slot.elim 0 a = r * g := by
  obtain ⟨x, hx, hd⟩ := hc
  have he := h _ _ hd
  rw [ht x hx, Complex.ofReal_mul, ← mul_assoc] at he
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (threeFactor_pos hx).ne')
  cases slot <;> simpa [Option.elim] using he

variable {S : ArmInput} {b : Bool → ℂ}

/-- The three separate scalar expansions used for this test. Only the spin side
is required. None of the expansions mentions a probe realization. -/
structure Channels (F : Correlations) (g : ℝ) : Prop where
  four : ∃ B : Fusion.Basis (n := 3) (fourWord 0), B.Realizes F g
  five : ∃ B : Fusion.Basis (n := 4) ![true, false, false, false, false], B.Realizes F g
  six : ∃ B : Fusion.Basis (n := 5) (fun _ ↦ false), B.Realizes F g

theorem Channels.ofComparison (h : SphereComparison F G g b) : Channels F g := by
  obtain ⟨B₆, h₆, _⟩ := h.higher 5 (by decide) (fun _ ↦ false) (by
    rw [Fin.sum_univ_six]; decide)
  obtain ⟨B₅, h₅, _⟩ := h.higher 4 (by decide) ![true, false, false, false, false] (by
    rw [Fin.sum_univ_five]; decide)
  obtain ⟨B₄, h₄, _⟩ := h.four
  exact ⟨⟨B₄, h₄⟩, ⟨B₅, h₅⟩, ⟨B₆, h₆⟩⟩

theorem Metric.value {C : Chart 4} {v : ℂ} (hc : Metric C) (h : C.Reads S.F v)
    {B : Fusion.Basis (n := 3) (fourWord 0)} (hB : B.Realizes S.F S.K) :
    v = (S.K : ℂ) ^ 2 := by
  obtain ⟨a, rfl, ha⟩ := expand h
  rw [hc.1] at ha
  have h₃ := ha.fuse hB (2, 3) (by decide) rfl
  rw [show fused (fourWord 0) (2, 3) = fun _ ↦ true by apply funext; decide] at h₃
  simpa [sq] using h₃.finish hc.2 S.triple

theorem Triple.value {C : Chart 6} {v : ℂ} (hc : Triple C) (h : C.Reads S.F v)
    (ch : Channels S.F S.K) : v = (S.K : ℂ) ^ 4 := by
  obtain ⟨a, rfl, ha⟩ := expand h
  rw [hc.1] at ha
  obtain ⟨⟨B₄, h₄⟩, ⟨B₅, h₅⟩, ⟨B₆, h₆⟩⟩ := ch
  have ha₅ := ha.fuse h₆ (0, 1) (by decide) rfl
  rw [show fused (fun _ : Fin 6 ↦ false) (0, 1) = ![true, false, false, false, false] by
    apply funext; decide] at ha₅
  have ha₄ := ha₅.fuse h₅ (1, 2) (by decide) rfl
  rw [show fused ![true, false, false, false, false] (1, 2) = fourWord 0 by
    apply funext; decide] at ha₄
  have ha₃ := ha₄.fuse h₄ (2, 3) (by decide) rfl
  rw [show fused (fourWord 0) (2, 3) = fun _ ↦ true by apply funext; decide] at ha₃
  rw [ha₃.finish hc.2 S.triple]
  ring

variable {P : Probes Label} {q : Bool}

/-- Express a probe in the positive-spin convention by a global charge flip
for the negative label. Leave all locations and blocks unchanged. -/
def orient (q : Bool) (C : Chart n) : Chart n :=
  { C with spin := if q then C.spin else fun i ↦ !C.spin i }

theorem orient_reads (q : Bool) {C : Chart n} {v : ℂ} (h : C.Reads S.F v) :
    (orient q C).Reads S.F v := by
  cases q
  · obtain ⟨a, ha, hv⟩ := h
    refine ⟨a, ?_, hv⟩
    exact (funext fun x : C.domain ↦ S.laws.reverse C.spin (C.separated x x.property)).trans ha
  · exact h

/-- Fix the two charts that read the spin coefficient for charge `q`. -/
structure Calibration (P : Probes Label) (q : Bool) : Prop where
  metric : Metric (orient q (P.metric (spin q)))
  triple : Triple (orient q (P.tree 3 ![spin q, spin q, spin q]))

private theorem previous {D : Samples (n + 1) d} {p : Pair n} {x a}
    (h : collide p D x a) : ∃ y b, D y b := by
  obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := h
  obtain ⟨_, _, hb⟩ := hs.exists
  exact ⟨_, _, hb⟩

private theorem infinite_domain {C : Chart (n + 1)} {p : Pair n} {x a}
    (h : collide p (samples C) x a) (hp : p.1 ≠ p.2) : C.domain.Infinite := by
  obtain ⟨y, hy, _, _, _, _, _, hw, hs, _⟩ := h
  intro hf
  have hm := hf.isClosed.mem_of_tendsto hw (hs.mono fun _ hj ↦ hj.2.choose)
  exact hp (C.separated y hm hy)

/-- Both probes require infinitely many separated inputs. An absent slot is
also impossible, even if the remaining blocks have the required limits. -/
theorem Calibration.nonvacuous (hc : Calibration P q) (ch : Channels S.F S.K)
    (L : Realization P S.F) :
    (P.metric (spin q)).domain.Infinite ∧ (P.metric (spin q)).slot ≠ none ∧
    (P.tree 3 ![spin q, spin q, spin q]).domain.Infinite ∧
    (P.tree 3 ![spin q, spin q, spin q]).slot ≠ none := by
  obtain ⟨_, _, hm⟩ := hc.metric.2
  obtain ⟨_, _, ht⟩ := hc.triple.2
  obtain ⟨_, _, ht'⟩ := previous ht
  obtain ⟨_, _, ht''⟩ := previous ht'
  have hk := Complex.ofReal_ne_zero.mpr S.K_pos.ne'
  refine ⟨infinite_domain hm (by decide), ?_, infinite_domain ht'' (by decide), ?_⟩
  · intro h
    obtain ⟨_, h₄⟩ := ch.four
    have r := L.reflected (spin q)
    exact pow_ne_zero 2 hk ((hc.metric.value (orient_reads q r) h₄).symm.trans
      (r.zero_of_absent h))
  intro h
  have r := L.projected 3 ![spin q, spin q, spin q]
  exact pow_ne_zero 4 hk ((hc.triple.value (orient_reads q r) ch).symm.trans (r.zero_of_absent h))

theorem Calibration.norm (hc : Calibration P q) (ch : Channels S.F S.K)
    (L : Realization P S.F) : L.norm (spin q) = S.K := by
  obtain ⟨_, h₄⟩ := ch.four
  have he := hc.metric.value (orient_reads q (L.reflected _)) h₄
  rw [← Complex.ofReal_pow] at he
  exact (sq_eq_sq₀ (L.nonneg _) S.K_pos.le).mp (Complex.ofReal_injective he)

/-- The three positive reflected norms divide the six-spin coefficient.
In particular, a zero primary tensor fails the calibration. -/
theorem Calibration.primary (hc : Calibration P q) (ch : Channels S.F S.K)
    (L : Realization P S.F) : L.primary 3 ![spin q, spin q, spin q] = S.K := by
  have he := hc.triple.value (orient_reads q (L.projected _ _)) ch
  rw [Fin.prod_univ_three] at he
  change (L.norm (spin q) : ℂ) * L.norm (spin q) * L.norm (spin q) *
    L.primary 3 ![spin q, spin q, spin q] = _ at he
  rw [hc.norm ch L] at he
  have hn := Complex.ofReal_ne_zero.mpr S.K_pos.ne'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn hn) hn)
  rw [he]
  ring

open GradeTransfer

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {A : Frame H}
  {T : Tensor H} {c : Fin 3 → Residues} {L : Realization P S.F}

theorem spin_weight (q t : Bool) : GradeTransfer.weight (spin q) t = 1 / 15 := by
  have hw : ∀ q t : Bool, scaledWeight (if t then left (spin q) else right (spin q)) = 1 :=
    by decide
  rw [GradeTransfer.weight, hw q t, Int.cast_one]

/-- The test for a ket of charge `q` is the opposite incoming leg. The
half-turn is positive for both scalar spins. -/
theorem spin_coordinate {x y v : H} (hv : Output A T (fun _ ↦ 1 / 15) x y v) (q : Bool) :
    A.test (spin q) v = T x y (A.top (spin (!q))) := by
  have hm : reaches (fun _ ↦ 1 / 15) (spin q) [] := by
    intro t
    rw [shift, sub_zero, spin_weight]
  have he := hv.read (spin q) [] (by simp) hm
  have hd : ∀ a, dual (spin a) = spin (!a) := by decide
  have hs : ∀ a, jointSpin (spin a) = 0 := by decide
  rw [Frame.word, LinearMap.id_apply, Frame.bra, hd, parity_rule, hs] at he
  simpa using he

/-- Even with no assumptions on the other three-leg charts, the incoming
same-charge test forces a nonzero output in the spin grade. -/
theorem Calibration.nonzero (hc : Calibration P q) (ch : Channels S.F S.K)
    (h : SphereTensor L A c T) :
    T (A.top (spin q)) (A.top (spin q)) (A.top (spin q)) ≠ 0 ∧
    ∃ v, Output A T (fun _ ↦ 1 / 15) (A.top (spin q)) (A.top (spin q)) v ∧
      A.test (spin (!q)) v = S.K ∧ v ≠ 0 := by
  have hk := Complex.ofReal_ne_zero.mpr S.K_pos.ne'
  have ht := (h.primary (spin q) (spin q) (spin q)).trans (hc.primary ch L)
  obtain ⟨v, hv, _⟩ := h.ward.existsUnique_output (fun _ ↦ 1 / 15)
    (A.top (spin q)) (A.top (spin q))
  have he := spin_coordinate hv (!q)
  rw [Bool.not_not, ht] at he
  refine ⟨ht.trans_ne hk, v, hv, he, ?_⟩
  intro hz
  exact hk (he.symm.trans (by rw [hz, map_zero]))

private theorem shift_nonneg (t : Bool) {w : Modes} (hw : ∀ a ∈ w, 0 ≤ a.2) :
    0 ≤ (shift t w).re := by
  induction w with
  | nil => simp [shift]
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    have hm : 0 ≤ m := hw _ List.mem_cons_self
    rw [shift, Complex.add_re]
    refine add_nonneg ?_ (ih fun b hb ↦ hw b (List.mem_cons_of_mem _ hb))
    split <;> simp [hm]

/-- In the spin grade the two top tests suffice. A strictly positive mode
would already lower some energy below zero. -/
theorem spin_grade_ext {x y : H} (hx : A.Grade (fun _ ↦ 1 / 15) x)
    (hy : A.Grade (fun _ ↦ 1 / 15) y)
    (ht : ∀ q, A.test (spin q) x = A.test (spin q) y) : x = y := by
  apply A.separate
  intro i w hw
  induction w with
  | nil =>
    by_cases hr : reaches (fun _ ↦ 1 / 15) i []
    · have hi := hr true
      simp only [shift, sub_zero, GradeTransfer.weight, ↓reduceIte] at hi
      have h₁ : scaledWeight (left i) = 1 := by
        exact_mod_cast (div_left_inj₀ (by norm_num : (15 : ℂ) ≠ 0)).mp hi.symm
      have lab : ∀ j, scaledWeight (left j) = 1 → j = spin true ∨ j = spin false := by decide
      rcases lab i h₁ with rfl | rfl
      · exact ht true
      · exact ht false
    rw [hx.vanish hr, hy.vanish hr]
  | cons a w ih =>
    obtain ⟨s, m⟩ := a
    have hm : 0 ≤ m := hw _ List.mem_cons_self
    have hw' : ∀ a ∈ w, 0 ≤ a.2 := fun a ha ↦ hw a (List.mem_cons_of_mem _ ha)
    rcases hm.eq_or_lt with h | h
    · subst m
      rw [Frame.word, LinearMap.comp_apply, LinearMap.comp_apply, hx s, hy s,
        map_smul, map_smul, map_smul, map_smul, ih hw']
    have hr : ¬ reaches (fun _ ↦ 1 / 15) i ((s, m) :: w) := by
      intro hreach
      have hs := congrArg Complex.re (hreach s)
      simp only [shift, ↓reduceIte, Complex.sub_re, Complex.add_re, Complex.intCast_re,
        GradeTransfer.weight, Complex.div_ofNat_re, Complex.one_re] at hs
      have hn : ∀ j, 0 ≤ scaledWeight j := by decide
      have hi : (0 : ℝ) ≤ scaledWeight (if s then left i else right i) := by
        exact_mod_cast hn _
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
      linarith [shift_nonneg s hw']
    rw [hx.vanish hr, hy.vanish hr]

/-- A charge test on the ordinary six-spin word rules out the other possible
output coordinate. The opposite metric is needed only for this exclusion. -/
theorem Calibration.output (hc : Calibration P q) (ch : Channels S.F S.K)
    (h : SphereTensor L A c T) (hn : L.norm (spin (!q)) ≠ 0)
    (wrong : ∑ i, clock ((P.tree 3 ![spin q, spin q, spin (!q)]).spin i) ≠ 0) :
    Output A T (fun _ ↦ 1 / 15) (A.top (spin q)) (A.top (spin q))
      ((S.K : ℂ) • A.top (spin (!q))) := by
  let z := ![spin q, spin q, spin (!q)]
  have hz : (P.tree 3 z).Reads S.F 0 := by
    refine ⟨0, ?_, by cases (P.tree 3 z).slot <;> rfl⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    funext p
    exact S.laws.selection _ ((P.tree 3 z).separated p p.property) wrong
  have he := (L.projected 3 z).eq hz (fun _ _ _ ↦ rfl)
  have hprod : (∏ i, (L.norm (z i) : ℂ)) ≠ 0 := by
    rw [Fin.prod_univ_three]
    have hp := Complex.ofReal_ne_zero.mpr ((hc.norm ch L).trans_ne S.K_pos.ne')
    exact mul_ne_zero (mul_ne_zero hp hp) (Complex.ofReal_ne_zero.mpr hn)
  have ht : L.primary 3 z = 0 := (mul_eq_zero.mp he).resolve_left hprod
  obtain ⟨_, v, hv, hdual, _⟩ := hc.nonzero ch h
  have hv' : v = (S.K : ℂ) • A.top (spin (!q)) := by
    refine spin_grade_ext hv.grade ?_ ?_
    · intro t
      rw [map_smul, (A.highest _ t).energy, spin_weight, smul_comm]
    intro r
    rw [map_smul, smul_eq_mul, A.dual]
    rcases (show r = (!q) ∨ r = q by cases r <;> cases q <;> decide) with rfl | rfl
    · simpa using hdual
    · rw [spin_coordinate hv, h.primary, ht]
      cases r <;> simp [spin]
  exact hv' ▸ hv

private theorem wrong_charge (words : ∀ t, ∃ e : Equiv.Perm (Fin 6),
    (P.tree 3 t).spin = probeWord t ∘ e) (q : Bool) :
    ∑ i, clock ((P.tree 3 ![spin q, spin q, spin (!q)]).spin i) ≠ 0 := by
  let z := ![spin q, spin q, spin (!q)]
  obtain ⟨e, he⟩ := words z
  rw [he]
  change ∑ i, clock (probeWord z (e i)) ≠ 0
  rw [Equiv.sum_comp e (fun i ↦ clock (probeWord z i)), probeWord_charge]
  cases q <;> decide

/-- With a unit vacuum coefficient and calibrated charts, two same-charge spins multiply in the
spin grade to the positive triple constant times the opposite spin, on both sides. -/
theorem Calibration.comparison_of_vacuum {K : Type*} [AddCommGroup K] [Module ℂ K] {B : Frame K}
    {U : Tensor K} (hc : Calibration P q) (hv : ReferenceGauge.UnitVacuum S.F)
    (cmp : SphereComparison S.F G S.K b) (cuts : FourCuts P S.F)
    (words : ∀ t, ∃ e : Equiv.Perm (Fin 6), (P.tree 3 t).spin = probeWord t ∘ e)
    {R : Realization P (matchedSpins G S.K b)}
    (lattice : SphereTensor L A c T) (reference : SphereTensor R B c U) :
    (∀ v, Output A T (fun _ ↦ 1 / 15) (A.top (spin q)) (A.top (spin q)) v ↔
      v = (S.K : ℂ) • A.top (spin (!q))) ∧
    (∀ v, Output B U (fun _ ↦ 1 / 15) (B.top (spin q)) (B.top (spin q)) v ↔
      v = (S.K : ℂ) • B.top (spin (!q))) := by
  have hl := hc.output (.ofComparison cmp) lattice (L.norm_ne_of_cuts cuts _)
    (wrong_charge words q)
  have he := (sphere_products_of_vacuum S hv cmp L cuts R lattice reference).1
  have hr := hl.transfer he
  rw [A.identify_top, map_smul, A.identify_top] at hr
  exact ⟨fun v ↦ ⟨fun h ↦ h.unique hl, fun h ↦ h ▸ hl⟩,
    fun v ↦ ⟨fun h ↦ h.unique hr, fun h ↦ h ▸ hr⟩⟩

/-- With the chart order and comparison data of §12, the product of two
same-charge spins in the spin grade is exactly the positive triple constant
times the opposite spin, on both sides. The only extra condition on the
blocks is the leading test for that sign. -/
theorem Calibration.comparison {K : Type*} [AddCommGroup K] [Module ℂ K] {B : Frame K}
    {U : Tensor K} (hc : Calibration P q) (upper : NeutralPairUpper S.F)
    (cmp : SphereComparison S.F G S.K b) (cuts : FourCuts P S.F)
    (words : ∀ t, ∃ e : Equiv.Perm (Fin 6), (P.tree 3 t).spin = probeWord t ∘ e)
    {R : Realization P (matchedSpins G S.K b)}
    (lattice : SphereTensor L A c T) (reference : SphereTensor R B c U) :
    (∀ v, Output A T (fun _ ↦ 1 / 15) (A.top (spin q)) (A.top (spin q)) v ↔
      v = (S.K : ℂ) • A.top (spin (!q))) ∧
    (∀ v, Output B U (fun _ ↦ 1 / 15) (B.top (spin q)) (B.top (spin q)) v ↔
      v = (S.K : ℂ) • B.top (spin (!q))) := by
  obtain ⟨_, hs⟩ := S.finite
  exact hc.comparison_of_vacuum (upper.unitVacuum hs (hs.pairScaling S.base)) cmp cuts words
    lattice reference

end SpinAnchor
end StatMech.ThreeState
