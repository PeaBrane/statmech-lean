module

public import StatMech.Potts.LowPoints
public import StatMech.Potts.Association
public import StatMech.CFT.Correlations

/-!
# From three-state clock spins to separated correlation functions

At each mesh a single site map, field normalization and finite Potts law serve
all insertions. The convergence hypotheses refer only to distinct continuum
locations. No uniform convergence, or even separation at each mesh, is used.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.ThreeState

variable {n : ℕ}

def clock (b : Bool) : ZMod 3 := if b then 1 else -1

/-- One finite approximation. The types of sites and edges may change with the mesh. -/
structure SpinMesh where
  V : Type
  E : Type
  [sites : Fintype V]
  [edges : Fintype E]
  net : Network V E
  v : E → ℝ
  nonneg : ∀ e, 0 ≤ v e
  site : ℂ → V
  scale : ℝ
  pos : 0 < scale

attribute [instance] SpinMesh.sites SpinMesh.edges

namespace SpinMesh
variable (M : SpinMesh)

/-- The actual complex spin moment with one real factor per field insertion. -/
def moment : Correlations := fun n s x ↦
  (M.scale ^ n : ℝ) • (M.net.potts M.v M.nonneg (ZMod 3)).expect
    (spinWord ZMod.stdAddChar (M.site ∘ x) (clock ∘ s))

def event (n : ℕ) (P : Finset M.E → Prop) : ℝ :=
  M.scale ^ n * (M.net.fk M.v M.nonneg 3 (by norm_num)).expect
    (fun A ↦ if P A then (1 : ℝ) else 0)

def balanced (s : Fin n → Bool) (x : Fin n → ℂ) (A : Finset M.E) : Prop :=
  M.net.Neutral A (M.site ∘ x) (clock ∘ s)

theorem event_nonneg (n : ℕ) (P : Finset M.E → Prop) : 0 ≤ M.event n P := by
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  refine mul_nonneg (pow_nonneg M.pos.le _) ?_
  unfold Weight.expect
  simp only [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr μ.total_pos.le)
    (sum_nonneg fun A _ ↦ mul_nonneg (μ.nonneg A) (by split <;> simp))

private theorem expect_indicator {Ω : Type} [Fintype Ω] (μ : Weight Ω) (P : Ω → Prop) :
    μ.expect (fun a ↦ if P a then (1 : ℂ) else 0) =
      ↑(μ.expect (fun a ↦ if P a then (1 : ℝ) else 0)) := by
  simp only [Weight.expect, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_sum]
  refine congrArg _ (sum_congr rfl ?_)
  intro a _
  split <;> simp

theorem moment_eq (s : Fin n → Bool) (x : Fin n → ℂ) :
    M.moment n s x = ↑(M.event n (M.balanced s x)) := by
  unfold moment
  rw [M.net.multipoint M.v M.nonneg (ZMod.isPrimitive_stdAddChar 3)]
  rw [expect_indicator]
  simp only [event, ZMod.card, Nat.cast_ofNat, Complex.real_smul, Complex.ofReal_mul]
  rfl

theorem selection (s : Fin n → Bool) (x : Fin n → ℂ) (h : ∑ i, clock (s i) ≠ 0) :
    M.moment n s x = 0 := by
  unfold moment
  rw [M.net.nonneutral_vanishes M.v M.nonneg (ZMod.isPrimitive_stdAddChar 3) _ (clock ∘ s) h,
    smul_zero]

theorem reverse (s : Fin n → Bool) (x : Fin n → ℂ) :
    M.moment n (fun i ↦ !s i) x = M.moment n s x := by
  rw [moment_eq, moment_eq]
  have h (b : Bool) : clock (!b) = -clock b := by cases b <;> simp [clock]
  apply congrArg Complex.ofReal
  apply congrArg (M.event n)
  funext A
  simp [balanced, Network.Neutral, fiberCharge, h, sum_neg_distrib]

theorem permute (s : Fin n → Bool) (x : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    M.moment n (s ∘ e) (x ∘ e) = M.moment n s x := by
  have h (σ : M.V → ZMod 3) :
      spinWord ZMod.stdAddChar (M.site ∘ (x ∘ e)) (clock ∘ (s ∘ e)) σ =
        spinWord ZMod.stdAddChar (M.site ∘ x) (clock ∘ s) σ :=
    Equiv.prod_comp e fun i ↦ ZMod.stdAddChar (σ (M.site (x i)) * clock (s i))
  unfold moment
  rw [funext h]

end SpinMesh

/-- Convergence of the clock moments along one common sequence. -/
def SpinLimit (M : ℕ → SpinMesh) (F : Correlations) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℂ), Function.Injective x →
    Tendsto (fun k ↦ (M k).moment n s x) atTop (𝓝 (F n s x))

namespace SpinLimit

variable {M : ℕ → SpinMesh} {F : Correlations} (h : SpinLimit M F)
  (s : Fin n → Bool) {x : Fin n → ℂ} (hx : Function.Injective x)
include h hx

theorem balanced :
    Tendsto (fun k ↦ (M k).event n ((M k).balanced s x)) atTop (𝓝 (F n s x).re) := by
  simpa only [Function.comp_def, SpinMesh.moment_eq, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp (h s x hx)

theorem real : ↑(F n s x).re = F n s x := by
  apply tendsto_nhds_unique (h.balanced s hx).ofReal
  simpa only [SpinMesh.moment_eq] using h s x hx

theorem nonneg : 0 ≤ (F n s x).re :=
  ge_of_tendsto (h.balanced s hx) (Eventually.of_forall fun k ↦ (M k).event_nonneg _ _)

theorem selection (hs : ∑ i, clock (s i) ≠ 0) : F n s x = 0 := by
  apply tendsto_nhds_unique (h s x hx)
  simp only [fun k ↦ (M k).selection s x hs]
  exact tendsto_const_nhds

theorem reverse : F n (fun i ↦ !s i) x = F n s x := by
  apply tendsto_nhds_unique (h _ x hx)
  simpa only [SpinMesh.reverse] using h s x hx

theorem permute (e : Equiv.Perm (Fin n)) : F n (s ∘ e) (x ∘ e) = F n s x := by
  apply tendsto_nhds_unique (h _ _ (hx.comp e.injective))
  simpa only [SpinMesh.permute] using h s x hx

end SpinLimit

namespace SpinMesh

variable (M : SpinMesh)

def linked (x y : ℂ) (A : Finset M.E) : Prop := M.net.Linked A (M.site x) (M.site y)

theorem pair (s : Fin 2 → Bool) (x : Fin 2 → ℂ) (hs : s 0 ≠ s 1) :
    M.balanced s x = M.linked (x 0) (x 1) := by
  funext A
  apply propext
  have h : clock (s 1) = -clock (s 0) := by
    revert hs
    cases s 0 <;> cases s 1 <;> simp [clock]
  have hn : clock (s 0) ≠ 0 := by cases s 0 <;> decide
  simp only [balanced, Network.Neutral, fiberCharge, sum_filter, Fin.sum_univ_two,
    Function.comp_apply, linked, Network.Linked, h]
  constructor
  · intro he
    by_contra hne
    simpa [Ne.symm hne, hn] using he (M.net.block A (M.site (x 0)))
  intro he b
  rw [he]
  split <;> simp

theorem triple (b : Bool) (x : Fin 3 → ℂ) :
    M.balanced (fun _ ↦ b) x =
      fun A ↦ M.linked (x 0) (x 1) A ∧ M.linked (x 0) (x 2) A := by
  funext A
  have hn : clock b ≠ 0 := by cases b <;> decide
  have hs : clock b + clock b + clock b = 0 := by cases b <;> decide
  have hx : M.site ∘ x = ![M.site (x 0), M.site (x 1), M.site (x 2)] := by
    funext i
    fin_cases i <;> rfl
  have hb : clock ∘ (fun _ : Fin 3 ↦ b) = ![clock b, clock b, clock b] := by
    funext i
    fin_cases i <;> rfl
  unfold balanced
  rw [hx, hb]
  exact propext (M.net.neutral_three A _ _ _ _ _ _ hn hn hn hs)

def matching (x y z w : ℂ) (A : Finset M.E) : Prop :=
  (M.linked x z A ∧ M.linked y w A) ∨ (M.linked x w A ∧ M.linked y z A)

theorem four (x : Fin 4 → ℂ) :
    M.balanced ![true,true,false,false] x = M.matching (x 0) (x 1) (x 2) (x 3) := by
  funext A
  have hx : M.site ∘ x = ![M.site (x 0), M.site (x 1), M.site (x 2), M.site (x 3)] := by
    funext i
    fin_cases i <;> rfl
  have hb : clock ∘ ![true,true,false,false] = ![1,1,-1,-1] := by
    funext i
    fin_cases i <;> rfl
  unfold balanced
  rw [hx, hb]
  exact propext (M.net.neutral_four_three_state A _ _ _ _)

end SpinMesh

/-- The separate normalization input is just the probability of a single connection. -/
def PairScaling (M : ℕ → SpinMesh) : Prop :=
  ∀ x y : ℂ, x ≠ y → Tendsto (fun k ↦ (M k).event 2 ((M k).linked x y)) atTop
    (𝓝 (‖x - y‖ ^ ((-4 : ℝ) / 15)))

/-- The vacuum and two-point conventions on the comparison hierarchy. -/
structure SpinBase (F : Correlations) : Prop where
  vacuum : ∀ s x, F 0 s x = 1
  one : ∀ s x, Function.Injective x → F 1 s x = 0
  two : ∀ s x, Function.Injective x → F 2 s x =
    if s 0 = s 1 then 0 else ↑(‖x 0 - x 1‖ ^ ((-4 : ℝ) / 15))

theorem SpinBase.agree {F G : Correlations} (h : SpinBase F) (h' : SpinBase G) :
    ∀ k ≤ 2, Agree F G k := by
  intro k hk s x hx
  interval_cases k
  · rw [h.vacuum, h'.vacuum]
  · rw [h.one s x hx, h'.one s x hx]
  · rw [h.two s x hx, h'.two s x hx]

namespace SpinLimit
variable {M : ℕ → SpinMesh} {F : Correlations} (h : SpinLimit M F)
include h

theorem base (hp : PairScaling M) : SpinBase F where
  vacuum s x := by
    apply tendsto_nhds_unique (h s x (Function.injective_of_subsingleton _))
    have he (k : ℕ) : (M k).moment 0 s x = 1 := by
      unfold SpinMesh.moment spinWord
      simp
    simp only [he]
    exact tendsto_const_nhds
  one s x hx := by
    apply h.selection s hx
    rw [Fin.sum_univ_one]
    cases s 0 <;> decide
  two s x hx := by
    split
    · rename_i he
      apply h.selection s hx
      rw [Fin.sum_univ_two, he]
      cases s 1 <;> decide
    rename_i he
    rw [← h.real s hx]
    apply congrArg Complex.ofReal
    apply tendsto_nhds_unique (h.balanced s hx)
    simp_rw [fun k ↦ (M k).pair s x he]
    exact hp _ _ (hx.ne (by decide))

theorem triple (b : Bool) {x : Fin 3 → ℂ} (hx : Function.Injective x) :
    Tendsto (fun k ↦ (M k).event 3 (fun A ↦
      (M k).linked (x 0) (x 1) A ∧ (M k).linked (x 0) (x 2) A))
      atTop (𝓝 (F 3 (fun _ ↦ b) x).re) := by
  simpa only [SpinMesh.triple] using h.balanced (fun _ ↦ b) hx

theorem four {x : Fin 4 → ℂ} (hx : Function.Injective x) :
    Tendsto (fun k ↦ (M k).event 4 ((M k).matching (x 0) (x 1) (x 2) (x 3)))
      atTop (𝓝 (F 4 ![true,true,false,false] x).re) := by
  simpa only [SpinMesh.four] using h.balanced ![true,true,false,false] hx

end SpinLimit

namespace SpinMesh
variable (M : SpinMesh)

/-- A union of support events can retain several sharp pair-product lower bounds. -/
theorem event_product {P Q R : Finset M.E → Prop}
    (hp : Monotone P) (hq : Monotone Q) (hr : ∀ A, P A → Q A → R A) (m n : ℕ) :
    M.event m P * M.event n Q ≤ M.event (m + n) R := by
  let μ := M.net.fk M.v M.nonneg 3 (by norm_num)
  let f := fun (S : Finset M.E → Prop) A ↦ if S A then (1 : ℝ) else 0
  have mono (S : Finset M.E → Prop) (hs : Monotone S) : Monotone (f S) := by
    intro A B hab
    by_cases ha : S A
    · simp [f, ha, show S B from hs hab ha]
    simp [f, ha]
    split <;> simp
  unfold event
  rw [mul_mul_mul_comm, pow_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg M.pos.le _) (pow_nonneg M.pos.le _))
  refine (M.net.fk_positive_association M.nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    (mono P hp) (mono Q hq)).trans ?_
  unfold Weight.expect
  simp only [smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr μ.total_pos.le)
  apply sum_le_sum
  intro A _
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg A)
  unfold f
  split_ifs <;> norm_num
  exact ‹¬R A› (hr A ‹P A› ‹Q A›)

theorem linked_mono (x y : ℂ) : Monotone (M.linked x y) :=
  fun A _ h ↦ M.net.linked_mono A h

theorem pair_lower (x y z w : ℂ) :
    M.event 2 (M.linked x z) * M.event 2 (M.linked y w) ≤
      M.event 4 (M.matching x y z w) :=
  M.event_product (M.linked_mono _ _) (M.linked_mono _ _) (fun _ a b ↦ .inl ⟨a,b⟩) 2 2

end SpinMesh

namespace SpinLimit
variable {M : ℕ → SpinMesh} {F : Correlations} (h : SpinLimit M F)
include h

theorem pair_lower (hp : PairScaling M) {x : Fin 4 → ℂ} (hx : Function.Injective x) :
    ‖x 0 - x 2‖ ^ ((-4 : ℝ) / 15) * ‖x 1 - x 3‖ ^ ((-4 : ℝ) / 15) ≤
      (F 4 ![true,true,false,false] x).re :=
  le_of_tendsto_of_tendsto'
    ((hp (x 0) (x 2) (hx.ne (by decide))).mul (hp (x 1) (x 3) (hx.ne (by decide))))
    (h.four hx) (fun k ↦ (M k).pair_lower _ _ _ _)

theorem four_pos (hp : PairScaling M) {x : Fin 4 → ℂ} (hx : Function.Injective x) :
    0 < (F 4 ![true,true,false,false] x).re :=
  lt_of_lt_of_le (mul_pos
    (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (hx.ne (by decide))) _)
    (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (hx.ne (by decide))) _)) (h.pair_lower hp hx)

end SpinLimit

namespace SpinMesh
variable (M : SpinMesh)

def joined (x : Fin 4 → ℂ) (A : Finset M.E) : Prop :=
  M.linked (x 0) (x 1) A ∧ M.linked (x 0) (x 2) A ∧ M.linked (x 0) (x 3) A

def apart (x : Fin 4 → ℂ) (A : Finset M.E) : Prop :=
  M.linked (x 0) (x 1) A ∧ M.linked (x 2) (x 3) A ∧ ¬M.linked (x 0) (x 2) A

def unionMass (x : Fin 4 → ℂ) : ℝ :=
  M.event 4 (M.matching (x 0) (x 1) (x 2) (x 3))

private theorem indicator_identity {V : Type} (x y z w : V) :
    (if (x = y ∧ z = w) ∨ (x = w ∧ z = y) then (1 : ℝ) else 0) +
    (if (x = z ∧ w = y) ∨ (x = y ∧ w = z) then 1 else 0) -
    (if (x = z ∧ y = w) ∨ (x = w ∧ y = z) then 1 else 0) =
    2 * (if x = y ∧ z = w ∧ ¬ x = z then 1 else 0) +
      (if x = y ∧ x = z ∧ x = w then 1 else 0) := by
  grind

theorem inversion (x : Fin 4 → ℂ) :
    M.unionMass (x ∘ Equiv.swap 1 2) + M.unionMass (x ∘ Equiv.swap 1 3) - M.unionMass x =
      2 * M.event 4 (M.apart x) + M.event 4 (M.joined x) := by
  have ind (A : Finset M.E) := indicator_identity
    (M.net.block A (M.site (x 0))) (M.net.block A (M.site (x 1)))
    (M.net.block A (M.site (x 2))) (M.net.block A (M.site (x 3)))
  unfold unionMass event Weight.expect
  simp only [two_mul, smul_eq_mul, ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
  apply congrArg
  apply congrArg
  apply sum_congr rfl
  intro A _
  apply congrArg
  simp only [two_mul] at ind
  convert ind A using 1 <;> congr!

end SpinMesh

/-- The spin observable corresponding to twice 01|23 plus the all-connected density. -/
def fourCombination (F : Correlations) (x : Fin 4 → ℂ) : ℝ :=
  (F 4 ![true,true,false,false] (x ∘ Equiv.swap 1 2)).re +
  (F 4 ![true,true,false,false] (x ∘ Equiv.swap 1 3)).re -
  (F 4 ![true,true,false,false] x).re

namespace SpinLimit
variable {M : ℕ → SpinMesh} {F : Correlations} (h : SpinLimit M F)
  {x : Fin 4 → ℂ} (hx : Function.Injective x)
include h hx

theorem inversion :
    Tendsto (fun k ↦ 2 * (M k).event 4 ((M k).apart x) + (M k).event 4 ((M k).joined x))
      atTop (𝓝 (fourCombination F x)) := by
  simp_rw [← SpinMesh.inversion]
  exact ((h.four (hx.comp (Equiv.swap 1 2).injective)).add
    (h.four (hx.comp (Equiv.swap 1 3).injective))).sub (h.four hx)

/-- Given the all-connected limit this determines each of the three separate
two-cluster limits by relabeling. No convergence of that missing input is inferred. -/
theorem apart_of_joined {d : ℝ}
    (hd : Tendsto (fun k ↦ (M k).event 4 ((M k).joined x)) atTop (𝓝 d)) :
    Tendsto (fun k ↦ (M k).event 4 ((M k).apart x)) atTop
      (𝓝 ((fourCombination F x - d) / 2)) := by
  convert ((h.inversion hx).sub hd).div_const 2 using 1
  ext
  ring

theorem joined_of_apart {a : ℝ}
    (ha : Tendsto (fun k ↦ (M k).event 4 ((M k).apart x)) atTop (𝓝 a)) :
    Tendsto (fun k ↦ (M k).event 4 ((M k).joined x)) atTop
      (𝓝 (fourCombination F x - 2 * a)) := by
  convert (h.inversion hx).sub (ha.const_mul 2) using 1
  ext
  ring

end SpinLimit

/-- The comparison family only needs the same charge and permutation laws.
These are derived from the Potts measure on the lattice side. -/
structure SpinLaws (F : Correlations) : Prop where
  selection : ∀ {n} (s : Fin n → Bool) {x}, Function.Injective x →
    ∑ i, clock (s i) ≠ 0 → F n s x = 0
  reverse : ∀ {n} (s : Fin n → Bool) {x}, Function.Injective x →
    F n (fun i ↦ !s i) x = F n s x
  permute : ∀ {n} (s : Fin n → Bool) {x}, Function.Injective x →
    ∀ e : Equiv.Perm (Fin n), F n (s ∘ e) (x ∘ e) = F n s x

theorem SpinLimit.laws {M : ℕ → SpinMesh} {F : Correlations} (h : SpinLimit M F) :
    SpinLaws F :=
  ⟨fun {_} s {_} hx ↦ h.selection s hx, fun {_} s {_} hx ↦ h.reverse s hx,
    fun {_} s {_} hx ↦ h.permute s hx⟩

namespace SpinLaws
variable {F G : Correlations} (hf : SpinLaws F) (hg : SpinLaws G)

include hf hg in
theorem reduce (hc : ∀ s : Fin (n + 1) → Bool, s 0 = true → ∑ i, clock (s i) = 0 →
    ∀ x, Function.Injective x → F (n + 1) s x = G (n + 1) s x) : Agree F G (n + 1) := by
  intro s x hx
  have he (t : Fin (n + 1) → Bool) (ht : t 0 = true) :
      F (n + 1) t x = G (n + 1) t x := by
    by_cases hz : ∑ i, clock (t i) = 0
    · exact hc t ht hz x hx
    rw [hf.selection t hx hz, hg.selection t hx hz]
  by_cases hs : s 0 = true
  · exact he s hs
  rw [← hf.reverse s hx, ← hg.reverse s hx]
  exact he _ (by simp [hs])

private theorem three_cases (s : Fin 3 → Bool) (hs : s 0 = true)
    (hz : ∑ i, clock (s i) = 0) : s = fun _ ↦ true := by
  have hc : ∀ b c : Bool, clock true + clock b + clock c = 0 →
      b = true ∧ c = true := by decide
  rw [Fin.sum_univ_three, hs] at hz
  obtain ⟨hb, hd⟩ := hc _ _ hz
  funext i
  fin_cases i <;> assumption

private theorem four_cases (s : Fin 4 → Bool) (hs : s 0 = true)
    (hz : ∑ i, clock (s i) = 0) :
    ∃ e : Equiv.Perm (Fin 4), s ∘ e = ![true,true,false,false] := by
  have hc : ∀ b c d : Bool, clock true + clock b + clock c + clock d = 0 →
      (b = true ∧ c = false ∧ d = false) ∨ (b = false ∧ c = true ∧ d = false) ∨
      (b = false ∧ c = false ∧ d = true) := by decide
  rw [Fin.sum_univ_four, hs] at hz
  rcases hc _ _ _ hz with ⟨hb,hc',hd⟩ | ⟨hb,hc',hd⟩ | ⟨hb,hc',hd⟩
  · refine ⟨Equiv.refl _, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨Equiv.swap 1 2, ?_⟩
    funext i
    fin_cases i <;> assumption
  · refine ⟨Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> assumption

include hf hg in
theorem agree_four (hbase : ∀ k ≤ 2, Agree F G k)
    (h₃ : ∀ x, Function.Injective x → F 3 (fun _ ↦ true) x = G 3 (fun _ ↦ true) x)
    (h₄ : ∀ x, Function.Injective x →
      F 4 ![true,true,false,false] x = G 4 ![true,true,false,false] x) :
    ∀ k ≤ 4, Agree F G k := by
  intro k hk
  by_cases hk₂ : k ≤ 2
  · exact hbase k hk₂
  have : k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl
  · apply hf.reduce hg (n := 2)
    intro s hs hz
    rw [three_cases s hs hz]
    exact h₃
  apply hf.reduce hg (n := 3)
  intro s hs hz x hx
  obtain ⟨e,he⟩ := four_cases s hs hz
  rw [← hf.permute s hx e, ← hg.permute s hx e, he]
  exact h₄ _ (hx.comp e.injective)

end SpinLaws

/-- To identify all orders through four, only one FK event at each nontrivial
order needs to be matched to the proposed continuum law. -/
theorem SpinLimit.agree_four {M : ℕ → SpinMesh} {F G : Correlations}
    (h : SpinLimit M F) (hp : PairScaling M) (hg : SpinLaws G) (hb : SpinBase G)
    (h₃ : ∀ x : Fin 3 → ℂ, Function.Injective x →
      Tendsto (fun k ↦ ((M k).event 3 (fun A ↦
        (M k).linked (x 0) (x 1) A ∧ (M k).linked (x 0) (x 2) A) : ℂ))
        atTop (𝓝 (G 3 (fun _ ↦ true) x)))
    (h₄ : ∀ x : Fin 4 → ℂ, Function.Injective x →
      Tendsto (fun k ↦ ((M k).unionMass x : ℂ)) atTop (𝓝 (G 4 ![true,true,false,false] x))) :
    ∀ k ≤ 4, Agree F G k := by
  apply h.laws.agree_four hg ((h.base hp).agree hb)
  · intro x hx
    rw [← h.real _ hx]
    exact tendsto_nhds_unique (h.triple true hx).ofReal (h₃ x hx)
  intro x hx
  rw [← h.real _ hx]
  exact tendsto_nhds_unique (h.four hx).ofReal (h₄ x hx)

/-- After the three FK comparisons, the analytic induction only needs channels
for neutral words starting with a positive spin, at orders five and above. -/
theorem SpinLimit.unique {M : ℕ → SpinMesh} {F G : Correlations}
    (h : SpinLimit M F) (hg : SpinLaws G) (low : ∀ k ≤ 4, Agree F G k)
    (channels : ∀ n : ℕ, 4 < n + 1 → (∀ j < n + 1, Agree F G j) →
      ∀ (s : Fin (n + 1) → Bool), s 0 = true → ∑ i, clock (s i) = 0 →
      ∀ (x b : Fin (n + 1) → ℂ), Function.Injective x → Function.Injective b →
      Set.InjOn (collisionTime x b) ↑(pairs (n + 1)) →
      ∃ u, Branches (fun y ↦ F (n + 1) s y - G (n + 1) s y) x b u ∧ Bounds s x b u) :
    ∀ k, Agree F G k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ 4
    · exact low k hk
    obtain _ | n := k
    · omega
    apply h.laws.reduce hg
    intro s hs hz x hx
    obtain ⟨b,hb,ha⟩ := generic_line x hx
    obtain ⟨u,hu,hu'⟩ := channels n (by omega) ih s hs hz x b hx hb ha
    exact sub_eq_zero.mp (vanish_on_line (by omega) hx hb ha hu hu')

end StatMech.ThreeState
