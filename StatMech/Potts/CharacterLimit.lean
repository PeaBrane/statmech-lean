module

public import StatMech.Potts.UnitPair

/-!
# Free square-lattice character moments

At self-dual activity √q the full-plane limit at each fixed mesh exists for
every mixed character word. Its positivity is equivalent to total neutrality.
Use one common positive field unit for every conjugate pair of nonzero charges.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology Finset
namespace StatMech.SquareWord
open ThreeState ThreeState.SquareBox

variable {C : Type} [CommRing C] [Fintype C] {n : ℕ}

/-- The square geometry is independent of the choice of colour group. -/
def boxMesh (q k r : ℕ) : SpinMesh where
  V := Vertex r
  E := Edge r
  net := net r
  v _ := Real.sqrt q
  nonneg _ := Real.sqrt_nonneg _
  site := site k r
  scale := 1
  pos := one_pos

def inclusion (q k r : ℕ) : (boxMesh q k r).Extension (boxMesh q k (r + 1)) :=
  ⟨vert r, edge r, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, rfl⟩

/-- The observable is a product of characters under the Potts spin law. -/
def moment (χ : AddChar C ℂ) (k r : ℕ) (s : Fin n → C) (x : Fin n → ℂ) : ℂ :=
  let M := boxMesh (Fintype.card C) k r
  (M.net.potts M.v M.nonneg C).expect (spinWord χ (M.site ∘ x) s)

def plane (χ : AddChar C ℂ) (k : ℕ) (s : Fin n → C) (x : Fin n → ℂ) : ℂ :=
  limUnder atTop (fun r ↦ moment χ k r s x)

variable {χ : AddChar C ℂ} (hχ : χ.IsPrimitive)
include hχ

private theorem increasing (k : ℕ) (s : Fin n → C) (x : Fin n → ℂ) :
    ∀ᶠ r in atTop, (moment χ k r s x).re ≤ (moment χ k (r + 1) s x).re := by
  filter_upwards [eventually_all.mpr (fun j ↦ stable k (x j))] with r hr
  let M := boxMesh (Fintype.card C) k r
  let N := boxMesh (Fintype.card C) k (r + 1)
  let i := inclusion (Fintype.card C) k r
  have hx (j : Fin n) : i.vert (M.site (x j)) = N.site (x j) := hr j
  have h := N.net.multipoint_mono i.padded_nonneg i.padded_le hχ (N.site ∘ x) s
  have he : spinWord χ (N.site ∘ x) s =
      fun σ ↦ spinWord χ (M.site ∘ x) s (σ ∘ i.vert) := by
    funext σ
    simp only [spinWord, Function.comp_apply, hx]
  rw [he, i.padded_expect, ← he] at h
  exact h

theorem moment_real (k r : ℕ) (s : Fin n → C) (x : Fin n → ℂ) :
    ((moment χ k r s x).re : ℂ) = moment χ k r s x := by
  unfold moment
  dsimp only
  rw [Network.multipoint _ _ _ hχ, Weight.expect_indicator, Complex.ofReal_re]

theorem moment_le_one (k r : ℕ) (s : Fin n → C) (x : Fin n → ℂ) :
    (moment χ k r s x).re ≤ 1 := by
  let M := boxMesh (Fintype.card C) k r
  let μ := M.net.fk M.v M.nonneg (Fintype.card C) (by positivity)
  unfold moment
  dsimp only
  rw [Network.multipoint_re _ _ hχ]
  refine le_trans (b := μ.expect (fun _ ↦ (1 : ℝ))) ?_ (μ.expect_const _).le
  exact μ.expect_mono fun _ ↦ by split <;> simp

theorem tendsto_plane (k : ℕ) (s : Fin n → C) (x : Fin n → ℂ) :
    Tendsto (fun r ↦ moment χ k r s x) atTop (𝓝 (plane χ k s x)) := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp (increasing hχ k s x)
  have hb : BddAbove ((fun t ↦ (moment χ k t s x).re) '' Set.Ici r) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact moment_le_one hχ k t s x
  have ht := Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici
    (monotoneOn_nat_Ici_of_le_succ hr) hb
  apply tendsto_nhds_limUnder
  exact ⟨_, ht.ofReal.congr' (Eventually.of_forall fun t ↦ moment_real hχ k t s x)⟩

theorem plane_zero (k : ℕ) (s : Fin n → C) (x : Fin n → ℂ) (hs : ∑ i, s i ≠ 0) :
    plane χ k s x = 0 := by
  apply tendsto_nhds_unique (tendsto_plane hχ k s x)
  simp only [moment, Network.nonneutral_vanishes _ _ _ hχ _ s hs]
  exact tendsto_const_nhds

private theorem positive (k r : ℕ) (s : Fin n → C) (x : Fin n → ℂ) (hs : ∑ i, s i = 0) :
    0 < (moment χ k r s x).re := by
  let M := boxMesh (Fintype.card C) k r
  let μ := M.net.fk M.v M.nonneg (Fintype.card C) (by positivity)
  have h : M.net.Neutral univ (M.site ∘ x) s := by
    intro b
    refine Quotient.inductionOn b (fun y ↦ ?_)
    have hb (j : Fin n) : M.net.block univ (M.site (x j)) = M.net.block univ y :=
      connected _ _
    change (∑ j with M.net.block univ (M.site (x j)) = M.net.block univ y, s j) = 0
    simpa only [hb, filter_true] using hs
  unfold moment
  dsimp only
  rw [Network.multipoint_re _ _ hχ]
  change 0 < μ.expect (fun A ↦ if M.net.Neutral A (M.site ∘ x) s then (1 : ℝ) else 0)
  rw [Weight.expect_prob]
  refine sum_pos' (fun A _ ↦ mul_nonneg (μ.prob_nonneg A) (by split <;> simp)) ?_
  refine ⟨univ, mem_univ _, ?_⟩
  rw [ite_eq_left h, mul_one]
  exact mul_pos (inv_pos.mpr μ.total_pos)
    (mul_pos (prod_pos fun _ _ ↦ Real.sqrt_pos.mpr (by positivity)) (pow_pos (by positivity) _))

/-- The all-open term in one stabilized box gives a strictly positive lower bound. -/
theorem plane_pos_iff (k : ℕ) (s : Fin n → C) (x : Fin n → ℂ) :
    0 < (plane χ k s x).re ↔ ∑ i, s i = 0 := by
  constructor
  · intro hp
    by_contra h
    simp [plane_zero hχ k s x h] at hp
  intro hs
  obtain ⟨r, hr⟩ := eventually_atTop.mp (increasing hχ k s x)
  have ht := (Complex.continuous_re.tendsto _).comp (tendsto_plane hχ k s x)
  refine lt_of_lt_of_le (positive hχ k r s x hs) (ge_of_tendsto ht ?_)
  filter_upwards [eventually_ge_atTop r] with t ht
  exact monotoneOn_nat_Ici_of_le_succ hr (Nat.le_refl r) ht ht

/-- The reference pair is a connectivity, independently of the chosen nonzero charge. -/
theorem pair (k r : ℕ) {a : C} (ha : a ≠ 0) (x y : ℂ) :
    moment χ k r ![a,-a] ![x,y] =
      let M := boxMesh (Fintype.card C) k r
      (M.net.fk M.v M.nonneg (Fintype.card C) (by positivity)).expect
        (fun A ↦ if M.linked x y A then (1 : ℂ) else 0) := by
  let M := boxMesh (Fintype.card C) k r
  unfold moment
  dsimp only
  rw [Network.multipoint _ _ _ hχ]
  apply congrArg
  funext A
  have h : M.net.Neutral A (M.site ∘ ![x,y]) ![a,-a] ↔ M.linked x y A := by
    simp only [Network.Neutral, fiberCharge, sum_filter, Fin.sum_univ_two,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      SpinMesh.linked, Network.Linked]
    constructor
    · intro he
      by_contra hn
      simpa [Ne.symm hn, ha] using he (M.net.block A (M.site x))
    intro he b
    by_cases h : M.net.block A (M.site y) = b <;> simp [he, h]
  rw [h]

omit hχ in
def pairValue (χ : AddChar C ℂ) (k : ℕ) (a : C) : ℝ :=
  (plane χ k ![a,-a] ![0,1]).re

theorem pairValue_pos (k : ℕ) (a : C) : 0 < pairValue χ k a :=
  (plane_pos_iff hχ k ![a,-a] ![0,1]).mpr (by simp [Fin.sum_univ_two])

theorem plane_pair (k : ℕ) {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) :
    plane χ k ![b,-b] ![0,1] = (pairValue χ k a : ℂ) := by
  apply tendsto_nhds_unique (tendsto_plane hχ k ![b,-b] ![0,1])
  have ht := (Complex.continuous_re.tendsto _).comp (tendsto_plane hχ k ![a,-a] ![0,1])
  refine ht.ofReal.congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [Function.comp_apply, moment_real hχ]
  rw [pair hχ k r ha, pair hχ k r hb]

omit hχ in
def unit (χ : AddChar C ℂ) (k : ℕ) (a : C) : ℝ := (Real.sqrt (pairValue χ k a))⁻¹

theorem unit_pos (k : ℕ) (a : C) : 0 < unit χ k a :=
  inv_pos.mpr (Real.sqrt_pos.mpr (pairValue_pos hχ k a))

theorem normalized_pair (k : ℕ) {a b : C} (ha : a ≠ 0) (hb : b ≠ 0) :
    unit χ k a ^ 2 • plane χ k ![b,-b] ![0,1] = 1 := by
  rw [plane_pair hχ k ha hb, unit, inv_pow, Real.sq_sqrt (pairValue_pos hχ k a).le,
    Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (pairValue_pos hχ k a).ne',
    Complex.ofReal_one]

/-- Positive changes of units are detected by one pair along any mesh sequence.
No power law or regularity of the normalizing factors is needed. -/
theorem change_units {a b : C} (ha : a ≠ 0) (hb : b ≠ 0)
    (k : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) {B : ℝ}
    (hp : Tendsto (fun j ↦ w j ^ 2 • plane χ (k j) ![b,-b] ![0,1]) atTop (𝓝 (B : ℂ)))
    (s : Fin n → C) (x : ℕ → Fin n → ℂ) {L : ℂ}
    (h : Tendsto (fun j ↦ unit χ (k j) a ^ n • plane χ (k j) s (x j)) atTop (𝓝 L)) :
    Tendsto (fun j ↦ w j ^ n • plane χ (k j) s (x j)) atTop (𝓝 (Real.sqrt B ^ n • L)) := by
  have ht : Tendsto (fun j ↦ w j / unit χ (k j) a) atTop (𝓝 (Real.sqrt B)) := by
    have hr := (Complex.continuous_re.tendsto _).comp hp
    rw [Complex.ofReal_re] at hr
    refine hr.sqrt.congr' (Eventually.of_forall fun j ↦ ?_)
    simp only [Function.comp_apply, plane_pair hχ _ ha hb, Complex.smul_re, smul_eq_mul,
      Complex.ofReal_re, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw j).le, unit,
      div_inv_eq_mul]
  refine ((ht.pow n).smul h).congr' (Eventually.of_forall fun j ↦ ?_)
  rw [smul_smul, ← mul_pow, div_mul_cancel₀ _ (unit_pos hχ _ _).ne']

theorem relabel (k : ℕ) (s : Fin n → C) (x : Fin n → ℂ) (e : C ≃+ C) :
    plane χ k (e ∘ s) x = plane χ k s x := by
  apply tendsto_nhds_unique (tendsto_plane hχ k _ _)
  refine (tendsto_plane hχ k s x).congr' (Eventually.of_forall fun r ↦ ?_)
  unfold moment
  dsimp only
  rw [Network.multipoint _ _ _ hχ, Network.multipoint _ _ _ hχ]
  apply congrArg
  funext A
  simp only [Network.Neutral, fiberCharge, Function.comp_apply, ← map_sum,
    map_eq_zero_iff e e.injective]

omit hχ in
/-- Probability that all three marks lie in one cluster, for FK cluster weight q. -/
def triple (q : ℕ) (hq : 0 < q) (k r : ℕ) (x y z : ℂ) : ℝ :=
  let M := boxMesh q k r
  (M.net.fk M.v M.nonneg q (by positivity)).expect (fun A ↦
    if M.linked x y A ∧ M.linked x z A then 1 else 0)

theorem triple_limit (k : ℕ) (x y z : ℂ) {a b c : C}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : a + b + c = 0) :
    Tendsto (fun r ↦ triple (Fintype.card C) Fintype.card_pos k r x y z) atTop
      (𝓝 (plane χ k ![a,b,c] ![x,y,z]).re) := by
  refine ((Complex.continuous_re.tendsto _).comp
    (tendsto_plane hχ k ![a,b,c] ![x,y,z])).congr' (Eventually.of_forall fun r ↦ ?_)
  let M := boxMesh (Fintype.card C) k r
  have ht : M.site ∘ ![x,y,z] = ![M.site x,M.site y,M.site z] := by
    funext i
    fin_cases i <;> rfl
  dsimp only [M] at ht
  simp only [Function.comp_apply, moment, triple, ht, Network.multipoint _ _ _ hχ,
    Network.neutral_three _ _ _ _ _ _ _ _ ha hb hc hs, SpinMesh.linked, Weight.expect_indicator,
    Complex.ofReal_re]
  apply congrArg
  funext A
  split <;> simp_all only [and_self, ↓reduceIte]

omit hχ in
theorem three_state_triple (k : ℕ) (x y z : ℂ) :
    Tendsto (fun r ↦ triple 3 (by decide) k r x y z) atTop
      (𝓝 (plane (ZMod.stdAddChar (N := 3)) k ![1,1,1] ![x,y,z]).re) := by
  simpa only [ZMod.card] using triple_limit (ZMod.isPrimitive_stdAddChar 3) k x y z
    (a := 1) (b := 1) (c := 1) (by decide) (by decide) (by decide) (by decide)

omit hχ in
theorem four_state_triple (k : ℕ) (x y z : ℂ) :
    Tendsto (fun r ↦ triple 4 (by decide) k r x y z) atTop
      (𝓝 (plane kleinSign k ![(1,0),(0,1),(1,1)] ![x,y,z]).re) := by
  have hcard : Fintype.card Klein = 4 := by simp [Klein, Fintype.card_prod, ZMod.card]
  simpa only [hcard] using triple_limit kleinSign_primitive k x y z
    (a := (1,0)) (b := (0,1)) (c := (1,1)) (by decide) (by decide) (by decide) (by decide)

end StatMech.SquareWord
