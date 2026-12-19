module

public import StatMech.Potts.Exhaustion
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# From exact FK connectivity patterns to the three-state spin hierarchy

Equivalence relations on the marks specify **exact** partitions, including
disconnections between distinct blocks. Only partitions without singleton
blocks require a scaling limit. The volume and mesh limits may be taken in
order, without interchanging them or assuming a joint convergence rate.
-/
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
namespace StatMech.ThreeState

variable {n : ℕ}

abbrev PartitionDensities := ∀ n : ℕ, Setoid (Fin n) → (Fin n → ℂ) → ℝ

def NoSingleton (B : Setoid (Fin n)) : Prop :=
  ∀ i, ∃ j, j ≠ i ∧ B j i

theorem NoSingleton.mono {B C : Setoid (Fin n)} (h : NoSingleton B) (hBC : B ≤ C) :
    NoSingleton C := by
  intro i
  obtain ⟨j, hji, hj⟩ := h i
  exact ⟨j, hji, hBC hj⟩

local instance markSetoidFintype : Fintype (Setoid (Fin n)) :=
  Fintype.ofInjective (fun B : Setoid (Fin n) ↦ fun i j ↦ B i j)
    (fun _ _ h ↦ Setoid.eq_iff_rel_eq.mpr h)

/-- Each marked block has charge zero modulo three. -/
def neutralPartitions (s : Fin n → Bool) : Finset (Setoid (Fin n)) :=
  univ.filter fun B ↦ ∀ i, (∑ j with B j i, clock (s j)) = 0

theorem mem_neutralPartitions {B : Setoid (Fin n)} {s : Fin n → Bool} :
    B ∈ neutralPartitions s ↔ ∀ i, (∑ j with B j i, clock (s j)) = 0 := by
  simp only [neutralPartitions, mem_filter, mem_univ, true_and]

theorem noSingleton_of_neutral {B : Setoid (Fin n)} {s : Fin n → Bool}
    (h : B ∈ neutralPartitions s) : NoSingleton B := by
  intro i
  by_contra! hs
  have hi := mem_neutralPartitions.mp h i
  have he : (univ.filter fun j ↦ B j i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hn ↦ hs j hn hj, fun hj ↦ hj ▸ B.refl' i⟩
  rw [he, sum_singleton] at hi
  revert hi
  cases s i <;> decide

theorem top_mem_neutralPartitions {s : Fin n → Bool} (hs : ∑ i, clock (s i) = 0) :
    ⊤ ∈ neutralPartitions s := by
  rw [mem_neutralPartitions]
  intro i
  simpa using hs

/-- Sum of the weights of the mutually exclusive neutral patterns. -/
def partitionSpin (P : PartitionDensities) : Correlations := fun n s x ↦
  ↑(∑ B ∈ neutralPartitions s, P n B x)

namespace SpinMesh

variable (M : SpinMesh)

def markedPartition (x : Fin n → ℂ) (A : Finset M.E) : Setoid (Fin n) :=
  Setoid.ker (M.net.block A ∘ (M.site ∘ x))

def partitionMass : PartitionDensities := fun n B x ↦
  M.event n fun A ↦ M.markedPartition x A = B

theorem balanced_iff (s : Fin n → Bool) (x : Fin n → ℂ) (A : Finset M.E) :
    M.balanced s x A ↔ M.markedPartition x A ∈ neutralPartitions s := by
  simp only [mem_neutralPartitions, markedPartition, Setoid.ker_def, balanced, Network.Neutral,
    fiberCharge, sum_filter]
  let f := M.net.block A ∘ (M.site ∘ x)
  change (∀ b, (∑ j, if f j = b then clock (s j) else 0) = 0) ↔
    ∀ i, (∑ j, if f j = f i then clock (s j) else 0) = 0
  refine ⟨fun h i ↦ h (f i), ?_⟩
  intro h b
  by_cases hb : ∃ i, f i = b
  · obtain ⟨i, rfl⟩ := hb
    exact h i
  push Not at hb
  simp [hb]

/-- Edwards–Sokal on a finite mesh, even before the sites separate. -/
theorem moment_partitionSpin : M.moment = partitionSpin M.partitionMass := by
  funext n s x
  rw [moment_eq]
  unfold partitionSpin
  apply congrArg Complex.ofReal
  simp only [partitionMass, event, Weight.expect, smul_eq_mul, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, sum_ite_eq, balanced_iff]

end SpinMesh

theorem partitionSpin_covariant (P : PartitionDensities) (s : Fin n → Bool)
    (x y : Fin n → ℂ) (c : ℝ) (h : ∀ B : Setoid (Fin n), NoSingleton B →
      P n B y = c * P n B x) :
    partitionSpin P n s y = ↑c * partitionSpin P n s x := by
  unfold partitionSpin
  rw [← Complex.ofReal_mul, mul_sum]
  exact congrArg Complex.ofReal (sum_congr rfl fun B hB ↦ h B (noSingleton_of_neutral hB))

theorem partitionSpin_two (P : PartitionDensities) (x : Fin 2 → ℂ) :
    partitionSpin P 2 ![true,false] x = ↑(P 2 ⊤ x) := by
  have ht : ⊤ ∈ neutralPartitions ![true,false] := by
    apply top_mem_neutralPartitions
    rw [Fin.sum_univ_two]
    decide
  have he : neutralPartitions ![true,false] = {⊤} := by
    ext B
    rw [mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ ht⟩
    obtain ⟨j, hj, h0⟩ := noSingleton_of_neutral h 0
    have hj' : j = 1 := by
      fin_cases j
      · exact False.elim (hj rfl)
      · rfl
    subst j
    rw [Setoid.eq_top_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact B.refl' _
    · exact B.symm' h0
    · exact h0
    · exact B.refl' _
  rw [partitionSpin, he, sum_singleton]

/-- Convergence at separated continuum locations of the normalized FK
probabilities for each exact partition without singleton blocks. -/
def PartitionLimit (L : ℕ → SpinMesh) (P : PartitionDensities) : Prop :=
  ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    Tendsto (fun k ↦ (L k).partitionMass n B x) atTop (𝓝 (P n B x))

/-- The inner limit may require a mesh threshold depending on both the
configuration and the partition. -/
structure IteratedPartitionLimit (M : ℕ → ℕ → SpinMesh) (Q : ℕ → PartitionDensities)
    (P : PartitionDensities) : Prop where
  volume : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    ∀ᶠ k in atTop, Tendsto (fun r ↦ (M k r).partitionMass n B x) atTop (𝓝 (Q k n B x))
  mesh : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    Tendsto (fun k ↦ Q k n B x) atTop (𝓝 (P n B x))

variable {L : ℕ → SpinMesh} {M : ℕ → ℕ → SpinMesh} {Q : ℕ → PartitionDensities}
  {P : PartitionDensities}

private theorem partitionSpin_tendsto (s : Fin n → Bool) (x : Fin n → ℂ)
    (h : ∀ B ∈ neutralPartitions s, Tendsto (fun k ↦ Q k n B x) atTop (𝓝 (P n B x))) :
    Tendsto (fun k ↦ partitionSpin (Q k) n s x) atTop (𝓝 (partitionSpin P n s x)) :=
  (tendsto_finsetSum (neutralPartitions s) h).ofReal

theorem PartitionLimit.spin (h : PartitionLimit L P) : SpinLimit L (partitionSpin P) := by
  intro n s x hx
  simp only [SpinMesh.moment_partitionSpin]
  exact partitionSpin_tendsto (Q := fun k ↦ (L k).partitionMass) s x
    fun B hB ↦ h B (noSingleton_of_neutral hB) x hx

theorem IteratedPartitionLimit.spin (h : IteratedPartitionLimit M Q P) :
    IteratedSpinLimit M (fun k ↦ partitionSpin (Q k)) (partitionSpin P) where
  volume s x hx := by
    have he : ∀ᶠ k in atTop, ∀ B ∈ neutralPartitions s,
        Tendsto (fun r ↦ (M k r).partitionMass _ B x) atTop (𝓝 (Q k _ B x)) :=
      (eventually_all_finset _).mpr fun B hB ↦ h.volume B (noSingleton_of_neutral hB) x hx
    filter_upwards [he] with k hk
    simp only [SpinMesh.moment_partitionSpin]
    exact partitionSpin_tendsto (Q := fun r ↦ (M k r).partitionMass) s x hk
  mesh s x hx :=
    partitionSpin_tendsto s x fun B hB ↦ h.mesh B (noSingleton_of_neutral hB) x hx

theorem PartitionLimit.nonneg (h : PartitionLimit L P) (B : Setoid (Fin n))
    (hB : NoSingleton B) {x : Fin n → ℂ} (hx : Function.Injective x) : 0 ≤ P n B x :=
  ge_of_tendsto (h B hB x hx) (Eventually.of_forall fun k ↦ (L k).event_nonneg _ _)

theorem IteratedPartitionLimit.nonneg (h : IteratedPartitionLimit M Q P) (B : Setoid (Fin n))
    (hB : NoSingleton B) {x : Fin n → ℂ} (hx : Function.Injective x) : 0 ≤ P n B x := by
  apply ge_of_tendsto (h.mesh B hB x hx)
  filter_upwards [h.volume B hB x hx] with k hk
  exact ge_of_tendsto hk (Eventually.of_forall fun r ↦ (M k r).event_nonneg _ _)

/-- The all-connected density gives a lower bound for every neutral word. -/
theorem partitionSpin_lower (s : Fin n → Bool) (hs : ∑ i, clock (s i) = 0)
    (x : Fin n → ℂ) (hp : ∀ B, NoSingleton B → 0 ≤ P n B x) :
    P n ⊤ x ≤ (partitionSpin P n s x).re := by
  rw [partitionSpin, Complex.ofReal_re]
  exact single_le_sum (fun B hB ↦ hp B (noSingleton_of_neutral hB))
    (top_mem_neutralPartitions hs)

theorem PartitionLimit.spin_pos (h : PartitionLimit L P) (s : Fin n → Bool)
    (hs : ∑ i, clock (s i) = 0) {x : Fin n → ℂ} (hx : Function.Injective x)
    (hp : 0 < P n ⊤ x) : 0 < (partitionSpin P n s x).re :=
  hp.trans_le (partitionSpin_lower s hs x fun B hB ↦ h.nonneg B hB hx)

theorem IteratedPartitionLimit.spin_pos (h : IteratedPartitionLimit M Q P) (s : Fin n → Bool)
    (hs : ∑ i, clock (s i) = 0) {x : Fin n → ℂ} (hx : Function.Injective x)
    (hp : 0 < P n ⊤ x) : 0 < (partitionSpin P n s x).re :=
  hp.trans_le (partitionSpin_lower s hs x fun B hB ↦ h.nonneg B hB hx)

/-! ## Replacing exact patterns by increasing events -/

local instance markSetoidOrder : LocallyFiniteOrder (Setoid (Fin n)) :=
  Fintype.toLocallyFiniteOrder

/-- Möbius inversion on the lattice of partitions of the marks. -/
def exactDensities (P : PartitionDensities) : PartitionDensities := fun n B x ↦
  ∑ C ∈ Ici B, IncidenceAlgebra.mu ℝ B C * P n C x

namespace SpinMesh
variable (T : SpinMesh)

/-- All points of each prescribed block must connect. Distinct prescribed
blocks may also connect to each other. -/
def connects (B : Setoid (Fin n)) (x : Fin n → ℂ) (A : Finset T.E) : Prop :=
  B ≤ T.markedPartition x A

theorem connects_mono (B : Setoid (Fin n)) (x : Fin n → ℂ) : Monotone (T.connects B x) := by
  intro A D h hA i j hij
  exact T.net.linked_mono A h (x := T.site (x i)) (y := T.site (x j)) (hA hij)

def connectionMass : PartitionDensities := fun n B x ↦ T.event n (T.connects B x)

theorem connectionMass_eq (B : Setoid (Fin n)) (x : Fin n → ℂ) :
    T.connectionMass n B x = ∑ C ∈ Ici B, T.partitionMass n C x := by
  simp only [connectionMass, partitionMass, event, Weight.expect, smul_eq_mul, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, sum_ite_eq, mem_Ici, connects]
  congr 2

theorem partitionMass_eq : T.partitionMass = exactDensities T.connectionMass := by
  funext n B x
  exact IncidenceAlgebra.moebius_inversion_top (fun C ↦ T.partitionMass n C x)
    (fun C ↦ T.connectionMass n C x) (fun C ↦ T.connectionMass_eq C x) B

end SpinMesh

theorem exactDensities_top (P : PartitionDensities) (x : Fin n → ℂ) :
    exactDensities P n ⊤ x = P n ⊤ x := by
  simp [exactDensities]

theorem exactDensities_covariant (P : PartitionDensities) (B : Setoid (Fin n))
    (hB : NoSingleton B) (x y : Fin n → ℂ) (c : ℝ) (h : ∀ C : Setoid (Fin n), NoSingleton C →
      P n C y = c * P n C x) :
    exactDensities P n B y = c * exactDensities P n B x := by
  rw [exactDensities, exactDensities, mul_sum]
  apply sum_congr rfl
  intro C hC
  rw [h C (hB.mono (mem_Ici.mp hC)), mul_left_comm]

def ConnectionLimit (L : ℕ → SpinMesh) (P : PartitionDensities) : Prop :=
  ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    Tendsto (fun k ↦ (L k).connectionMass n B x) atTop (𝓝 (P n B x))

structure IteratedConnectionLimit (M : ℕ → ℕ → SpinMesh) (Q : ℕ → PartitionDensities)
    (P : PartitionDensities) : Prop where
  volume : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    ∀ᶠ k in atTop, Tendsto (fun r ↦ (M k r).connectionMass n B x) atTop (𝓝 (Q k n B x))
  mesh : ∀ {n : ℕ} (B : Setoid (Fin n)), NoSingleton B → ∀ x, Function.Injective x →
    Tendsto (fun k ↦ Q k n B x) atTop (𝓝 (P n B x))

private theorem exactDensities_tendsto (B : Setoid (Fin n)) (x : Fin n → ℂ)
    (h : ∀ C ∈ Ici B, Tendsto (fun k ↦ Q k n C x) atTop (𝓝 (P n C x))) :
    Tendsto (fun k ↦ exactDensities (Q k) n B x) atTop (𝓝 (exactDensities P n B x)) :=
  tendsto_finsetSum (Ici B) fun C hC ↦ (h C hC).const_mul (IncidenceAlgebra.mu ℝ B C)

theorem ConnectionLimit.partitions (h : ConnectionLimit L P) :
    PartitionLimit L (exactDensities P) := by
  intro n B hB x hx
  simp only [SpinMesh.partitionMass_eq]
  exact exactDensities_tendsto (Q := fun k ↦ (L k).connectionMass) B x
    fun C hC ↦ h C (hB.mono (mem_Ici.mp hC)) x hx

theorem IteratedConnectionLimit.partitions (h : IteratedConnectionLimit M Q P) :
    IteratedPartitionLimit M (fun k ↦ exactDensities (Q k)) (exactDensities P) where
  volume B hB x hx := by
    have he : ∀ᶠ k in atTop, ∀ C ∈ Ici B,
        Tendsto (fun r ↦ (M k r).connectionMass _ C x) atTop (𝓝 (Q k _ C x)) :=
      (eventually_all_finset _).mpr fun C hC ↦ h.volume C (hB.mono (mem_Ici.mp hC)) x hx
    filter_upwards [he] with k hk
    simp only [SpinMesh.partitionMass_eq]
    exact exactDensities_tendsto (Q := fun r ↦ (M k r).connectionMass) B x hk
  mesh B hB x hx :=
    exactDensities_tendsto B x fun C hC ↦ h.mesh C (hB.mono (mem_Ici.mp hC)) x hx

end StatMech.ThreeState
