module

public import StatMech.Riesz.Kernel

@[expose] public section

/-!
# The anchored chamber and the Palm law

The chamber is open, convex and bounded; the Palm energy is convex, continuous and bounded on it;
and the Palm law is a probability measure with an explicit density.
-/

namespace Peapods.NegativeRiesz

noncomputable section

open MeasureTheory Set Filter Topology

variable {N : ℕ}

/-- A finite sum of convex functions is convex. -/
theorem convexOn_finsetSum {E ι : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ C (f i)) :
    ConvexOn ℝ C fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hC
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Positions -/

/-- Linear part of the anchored position `Y_i`. -/
def posL (N i : ℕ) : Config N →L[ℝ] ℝ :=
  if h : 1 ≤ i ∧ i ≤ N - 1 then EuclideanSpace.proj (⟨i - 1, by omega⟩ : Fin (N - 1)) else 0

/-- Constant part of the anchored position `Y_i`. -/
def posC (N i : ℕ) : ℝ := if 1 ≤ i ∧ i ≤ N - 1 then 0 else if i = N then N else 0

theorem pos_eq (y : Config N) (i : ℕ) : pos N y i = posL N i y + posC N i := by
  unfold pos posL posC
  split_ifs <;> simp

theorem continuous_pos (i : ℕ) : Continuous fun y : Config N ↦ pos N y i := by
  simp_rw [pos_eq]
  exact (posL N i).continuous.add continuous_const

theorem pos_zero (y : Config N) : pos N y 0 = 0 := by
  have h : ¬(1 ≤ 0 ∧ 0 ≤ N - 1) := by omega
  simp only [pos, h, ↓reduceDIte]
  split_ifs with h'
  · rw [← h']; simp
  · rfl

theorem pos_self (hN : 1 ≤ N) (y : Config N) : pos N y N = N := by
  have h : ¬(1 ≤ N ∧ N ≤ N - 1) := by omega
  simp [pos, h]

theorem pos_succ_coord (y : Config N) (k : Fin (N - 1)) : pos N y (k + 1) = y k := by
  have h : 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ N - 1 := ⟨by omega, by omega⟩
  simp [pos, h]

theorem pos_combo (y z : Config N) {s t : ℝ} (hst : s + t = 1) (i : ℕ) :
    pos N (s • y + t • z) i = s * pos N y i + t * pos N z i := by
  simp only [pos_eq, map_add, map_smul, smul_eq_mul]
  linear_combination (-posC N i) * hst

/-! ### The chamber -/

theorem mem_chamber {y : Config N} : y ∈ chamber N ↔ ∀ i < N, pos N y i < pos N y (i + 1) :=
  Iff.rfl

theorem convex_chamber : Convex ℝ (chamber N) := by
  intro y hy z hz s t hs ht hst i hi
  rw [pos_combo y z hst, pos_combo y z hst]
  have h1 := hy i hi
  have h2 := hz i hi
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have : t = 1 := by linarith
    subst this
    linarith
  · have := mul_lt_mul_of_pos_left h1 hs'
    have := mul_le_mul_of_nonneg_left h2.le ht
    linarith

theorem isOpen_chamber : IsOpen (chamber N) := by
  have : chamber N = ⋂ i ∈ Finset.range N, {y | pos N y i < pos N y (i + 1)} := by
    ext y; simp [chamber]
  rw [this]
  exact isOpen_biInter_finset fun i _ ↦ isOpen_lt (continuous_pos i) (continuous_pos (i + 1))

theorem measurableSet_chamber : MeasurableSet (chamber N) := isOpen_chamber.measurableSet

theorem pos_lt_pos {y : Config N} (hy : y ∈ chamber N) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    pos N y i < pos N y j := by
  induction j, hij using Nat.le_induction with
  | base => exact hy i (by omega)
  | succ n hn ih => exact (ih (by omega)).trans (hy n (by omega))

theorem pos_nonneg {y : Config N} (hy : y ∈ chamber N) {i : ℕ} (hi : i ≤ N) : 0 ≤ pos N y i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [pos_zero]
  · simpa [pos_zero] using (pos_lt_pos hy hi0 hi).le

theorem pos_le (hN : 1 ≤ N) {y : Config N} (hy : y ∈ chamber N) {i : ℕ} (hi : i ≤ N) :
    pos N y i ≤ N := by
  rcases eq_or_lt_of_le hi with rfl | hi'
  · rw [pos_self hN]
  · simpa [pos_self hN] using (pos_lt_pos hy hi' le_rfl).le

/-- Separations of distinct particles lie in `(0, N)`. -/
theorem sep_mem (hN : 1 ≤ N) {y : Config N} (hy : y ∈ chamber N) {i j : ℕ} (hij : i < j)
    (hj : j < N) : pos N y j - pos N y i ∈ Ioo 0 (N : ℝ) := by
  have h1 := pos_lt_pos hy hij hj.le
  have h2 := pos_lt_pos hy hj le_rfl
  have h3 := pos_nonneg hy (i := i) (by omega)
  rw [pos_self hN] at h2
  constructor <;> linarith

theorem chamber_subset_box (hN : 1 ≤ N) :
    chamber N ⊆ (EuclideanSpace.equiv (Fin (N - 1)) ℝ) ⁻¹' Set.univ.pi fun _ ↦ Icc 0 (N : ℝ) := by
  intro y hy
  simp only [mem_preimage, mem_univ_pi]
  intro k
  have h := pos_succ_coord y k
  refine ⟨?_, ?_⟩
  · have := pos_nonneg hy (i := (k : ℕ) + 1) (by omega)
    simpa [h] using this
  · have := pos_le hN hy (i := (k : ℕ) + 1) (by omega)
    simpa [h] using this

theorem isBounded_chamber (hN : 1 ≤ N) : Bornology.IsBounded (chamber N) :=
  (((EuclideanSpace.equiv (Fin (N - 1)) ℝ).toHomeomorph.isCompact_preimage).2
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).isBounded.subset (chamber_subset_box hN)

theorem volume_chamber_lt_top (hN : 1 ≤ N) : volume (chamber N) < ⊤ :=
  (isBounded_chamber hN).measure_lt_top

/-- The equally spaced configuration `Y_i = i`. -/
def lattice (N : ℕ) : Config N := WithLp.toLp 2 fun k ↦ (k : ℝ) + 1

theorem pos_lattice (hN : 1 ≤ N) {i : ℕ} (hi : i ≤ N) : pos N (lattice N) i = i := by
  unfold pos lattice
  split_ifs with h1 h2
  · change ((i - 1 : ℕ) : ℝ) + 1 = i
    rw [Nat.cast_sub h1.1]
    simp
  · simp [h2]
  · have : i = 0 := by omega
    simp [this]

theorem lattice_mem_chamber (hN : 1 ≤ N) : lattice N ∈ chamber N := by
  intro i hi
  rw [pos_lattice hN hi.le, pos_lattice hN hi]
  push_cast
  linarith

theorem volume_chamber_pos (hN : 1 ≤ N) : 0 < volume (chamber N) :=
  isOpen_chamber.measure_pos volume ⟨lattice N, lattice_mem_chamber hN⟩

/-! ### The Palm energy -/

variable {a : ℝ}

theorem continuousOn_energy (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hN : 1 ≤ N) :
    ContinuousOn (energy a N) (chamber N) := by
  have hL : (0 : ℝ) < N := by exact_mod_cast hN
  unfold energy
  refine continuousOn_finsetSum _ fun j hj ↦ continuousOn_finsetSum _ fun i hi ↦ ?_
  exact (continuousOn_kernel ha0 ha1 hL).comp
    ((continuous_pos j).sub (continuous_pos i)).continuousOn
    fun y hy ↦ sep_mem hN hy (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)

theorem convexOn_energy (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hN : 1 ≤ N) :
    ConvexOn ℝ (chamber N) (energy a N) := by
  have hL : (0 : ℝ) < N := by exact_mod_cast hN
  refine convexOn_finsetSum convex_chamber _ fun j hj ↦
    convexOn_finsetSum convex_chamber _ fun i hi ↦ ⟨convex_chamber, ?_⟩
  intro y hy z hz s t hs ht hst
  have hy' := Ioo_subset_Icc_self
    (sep_mem hN hy (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
  have hz' := Ioo_subset_Icc_self
    (sep_mem hN hz (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
  have := (convexOn_kernel ha0 ha1 hL).2 hy' hz' hs ht hst
  simp only [smul_eq_mul] at this ⊢
  rw [pos_combo y z hst, pos_combo y z hst]
  convert this using 2
  ring

theorem abs_energy_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hN : 1 ≤ N) {y : Config N}
    (hy : y ∈ chamber N) : |energy a N y| ≤ N * N * (N : ℝ) ^ a := by
  have hL : (0 : ℝ) < N := by exact_mod_cast hN
  unfold energy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range N, |∑ i ∈ Finset.range j, kernel a N (pos N y j - pos N y i)| ≤
      N * (N : ℝ) ^ a := by
    intro j hj
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range j, |kernel a N (pos N y j - pos N y i)|
        ≤ ∑ i ∈ Finset.range j, (N : ℝ) ^ a := Finset.sum_le_sum fun i hi ↦ by
          have h := Ioo_subset_Icc_self
            (sep_mem hN hy (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
          exact abs_kernel_le ha0 ha1 hL h.1 h.2
      _ = j * (N : ℝ) ^ a := by simp
      _ ≤ N * (N : ℝ) ^ a := by
          gcongr
          exact_mod_cast (Finset.mem_range.1 hj).le
  calc ∑ j ∈ Finset.range N, |∑ i ∈ Finset.range j, kernel a N (pos N y j - pos N y i)|
      ≤ ∑ j ∈ Finset.range N, N * (N : ℝ) ^ a := Finset.sum_le_sum hterm
    _ = N * N * (N : ℝ) ^ a := by simp [mul_assoc]

/-! ### The Palm law -/

variable {β : ℝ}

/-- The Boltzmann factor `exp(-β H_N)`. -/
def boltzmann (a β : ℝ) (N : ℕ) (y : Config N) : ℝ := Real.exp (-(β * energy a N y))

theorem palmWeight_eq (a β : ℝ) (N : ℕ) :
    palmWeight a β N = (volume.restrict (chamber N)).withDensity fun y ↦
      ENNReal.ofReal (boltzmann a β N y) := rfl

theorem boltzmann_le (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) {y : Config N}
    (hy : y ∈ chamber N) : boltzmann a β N y ≤ Real.exp (β * (N * N * (N : ℝ) ^ a)) := by
  have h := abs_energy_le ha0 ha1 hN hy
  rw [boltzmann, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h) hβ
  linarith

theorem exp_le_boltzmann (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) {y : Config N}
    (hy : y ∈ chamber N) : Real.exp (-(β * (N * N * (N : ℝ) ^ a))) ≤ boltzmann a β N y := by
  have h := abs_energy_le ha0 ha1 hN hy
  rw [boltzmann, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (le_of_abs_le h) hβ
  linarith

theorem palmWeight_univ (a β : ℝ) (N : ℕ) :
    palmWeight a β N univ = ∫⁻ y in chamber N, ENNReal.ofReal (boltzmann a β N y) := by
  rw [palmWeight_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem palmWeight_univ_lt_top (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    palmWeight a β N univ < ⊤ := by
  rw [palmWeight_univ]
  calc ∫⁻ y in chamber N, ENNReal.ofReal (boltzmann a β N y)
      ≤ ∫⁻ _ in chamber N, ENNReal.ofReal (Real.exp (β * (N * N * (N : ℝ) ^ a))) :=
        setLIntegral_mono' measurableSet_chamber fun y hy ↦
          ENNReal.ofReal_le_ofReal (boltzmann_le ha0 ha1 hβ hN hy)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_chamber_lt_top hN)

theorem palmWeight_univ_pos (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    0 < palmWeight a β N univ := by
  rw [palmWeight_univ]
  calc (0 : ENNReal) < ∫⁻ _ in chamber N, ENNReal.ofReal (Real.exp (-(β * (N * N * (N : ℝ) ^ a)))) := by
        rw [setLIntegral_const]
        exact ENNReal.mul_pos (by simp [Real.exp_pos]) (volume_chamber_pos hN).ne'
    _ ≤ ∫⁻ y in chamber N, ENNReal.ofReal (boltzmann a β N y) :=
        setLIntegral_mono' measurableSet_chamber fun y hy ↦
          ENNReal.ofReal_le_ofReal (exp_le_boltzmann ha0 ha1 hβ hN hy)

theorem isProbabilityMeasure_palmLaw (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    IsProbabilityMeasure (palmLaw a β N) := by
  constructor
  rw [palmLaw, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (palmWeight_univ_pos ha0 ha1 hβ hN).ne'
    (palmWeight_univ_lt_top ha0 ha1 hβ hN).ne

theorem palmLaw_compl_chamber (a β : ℝ) (N : ℕ) : palmLaw a β N (chamber N)ᶜ = 0 := by
  rw [palmLaw, smul_apply, palmWeight_eq,
    withDensity_apply _ measurableSet_chamber.compl, Measure.restrict_restrict
      measurableSet_chamber.compl]
  simp

theorem ae_palmLaw_chamber (a β : ℝ) (N : ℕ) : ∀ᵐ y ∂palmLaw a β N, y ∈ chamber N :=
  measure_eq_zero_iff_ae_notMem.1 (palmLaw_compl_chamber a β N) |>.mono fun _ h ↦ by simpa using h

/-- The normalized Palm density, zero off the chamber. -/
def palmDensity (a β : ℝ) (N : ℕ) : Config N → ℝ :=
  (chamber N).indicator fun y ↦ boltzmann a β N y / (palmWeight a β N univ).toReal

theorem measurable_palmDensity (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hN : 1 ≤ N) :
    Measurable (palmDensity a β N) := by
  classical
  rw [palmDensity, ← Set.piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_chamber
  exact ((continuousOn_energy ha0 ha1 hN).const_smul β |>.neg.rexp).div_const _

theorem palmDensity_nonneg (y : Config N) : 0 ≤ palmDensity a β N y := by
  unfold palmDensity
  exact Set.indicator_nonneg (fun y _ ↦ div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) y

theorem palmLaw_eq_withDensity (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hβ : 0 ≤ β) (hN : 1 ≤ N) :
    palmLaw a β N = volume.withDensity fun y ↦ ENNReal.ofReal (palmDensity a β N y) := by
  have hZ0 := (palmWeight_univ_pos (a := a) (β := β) ha0 ha1 hβ hN).ne'
  have hZt := (palmWeight_univ_lt_top (a := a) (β := β) ha0 ha1 hβ hN).ne
  have key : palmWeight a β N = volume.withDensity
      ((chamber N).indicator fun y ↦ ENNReal.ofReal (boltzmann a β N y)) := by
    rw [palmWeight_eq, withDensity_indicator measurableSet_chamber]
  rw [palmLaw]
  nth_rw 2 [key]
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, palmDensity]
  by_cases hy : y ∈ chamber N
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, div_eq_mul_inv,
      ENNReal.ofReal_mul (show 0 ≤ boltzmann a β N y from (Real.exp_pos _).le),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZ0 hZt), ENNReal.ofReal_toReal hZt, mul_comm]
  · simp [Set.indicator_of_notMem hy]

end

end Peapods.NegativeRiesz
