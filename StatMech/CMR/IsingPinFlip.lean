module

public import StatMech.CMR.Influence
public import StatMech.CMR.PinInterpolation
import Mathlib.Tactic.Ring

/-!
# Exposing a single Ising spin under sequential forcing

Fix the already exposed spins. Insert the queried plus spin in every configuration with
a minus there. The queried site's external field and interactions with the past give the
same factor for every configuration. They cancel from conditional probabilities. The
remaining slope sums only interactions with unexposed sites, including any future pins.
-/
@[expose] public section
noncomputable section
open Classical Finset Real

namespace StatMech.CMR.SequentialForcing

variable {V E : Type*}

/-- The sites of the observed set `D` have the signs specified by `Z`. -/
def pastAgrees (D Z X : Finset V) : Prop := ∀ j ∈ D, j ∈ X ↔ j ∈ Z

/-- All pins among the remaining queries are plus. -/
def futurePins (A : Finset V) (l : List V) (X : Finset V) : Prop :=
  ∀ j ∈ l, j ∈ A → j ∈ X

variable [DecidableEq V] [Fintype E] (G : Network V E) (K : E → ℝ)

/-- Each non-loop edge from `i` to an unexposed site counts with its own multiplicity. -/
def futureEdges (D : Finset V) (i : V) : Finset E :=
  (influenceEdges G i).filter fun e ↦ otherSite G i e ∉ D

/-- Slope contributed by spins still free before imposing the remaining pins. -/
def futureField (D : Finset V) (i : V) (X : Finset V) : ℝ :=
  ∑ e ∈ futureEdges G D i, K e * plusSpin X (otherSite G i e)

/-- The contribution of known spins, common to both ensembles. -/
def pastField (D Z : Finset V) (i : V) : ℝ :=
  ∑ e ∈ influenceEdges G i with otherSite G i e ∈ D, K e * plusSpin Z (otherSite G i e)

theorem neighborField_split {D Z X : Finset V} (hx : pastAgrees D Z X) (i : V) :
    neighborField G K i X = pastField G K D Z i + futureField G K D i X := by
  unfold neighborField pastField futureField futureEdges
  rw [← sum_filter_add_sum_filter_not (influenceEdges G i) (fun e ↦ otherSite G i e ∈ D)]
  congr 1
  refine sum_congr rfl fun e he ↦ ?_
  simp only [plusSpin_eq, hx _ (mem_filter.mp he).2]

theorem abs_futureField_le (D : Finset V) (i : V) (X : Finset V) :
    |futureField G K D i X| ≤ ∑ e ∈ futureEdges G D i, |K e| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, plusSpin_eq]
  split <;> simp

variable [Fintype V] (h : V → ℝ)

/-- Base measure for boundary value zero, using configurations with the queried spin
represented by minus. The tilt at `-1` restores its original Gibbs weight. -/
def isingTiltBase (D Z : Finset V) (i : V) (X : Finset V) : ℝ :=
  if pastAgrees D Z X ∧ i ∉ X then
    (ising G K h).mass X * exp (futureField G K D i X)
  else 0

theorem isingTiltBase_nonneg (D Z : Finset V) (i : V) (X : Finset V) :
    0 ≤ isingTiltBase G K h D Z i X := by
  unfold isingTiltBase
  split
  · exact (mul_pos (ising_mass_pos G K h X) (exp_pos _)).le
  exact le_rfl

theorem ising_tiltZ_eq_sum (D Z : Finset V) (i : V) (P : Finset V → Prop) (s : ℝ) :
    tiltZ (isingTiltBase G K h D Z i) (futureField G K D i) P s =
      ∑ X : Finset V with (pastAgrees D Z X ∧ i ∉ X) ∧ P X,
        (ising G K h).mass X * exp ((1 + s) * futureField G K D i X) := by
  rw [tiltZ, sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases hp : P X <;> by_cases hx : pastAgrees D Z X ∧ i ∉ X <;>
    simp [isingTiltBase, hp, hx, mul_assoc, ← exp_add, add_mul]

omit [Fintype V] in
private theorem pastAgrees_insert {D : Finset V} {i : V} (hi : i ∉ D) (Z X : Finset V) :
    pastAgrees D Z (insert i X) ↔ pastAgrees D Z X := by
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
  simp [hji]

/-- The constant factor in the flip comes entirely from the field and the past. -/
theorem ising_tiltZ_plus {D : Finset V} {i : V} (hi : i ∉ D) (Z : Finset V)
    (P : Finset V → Prop) (hp : ∀ X, P (insert i X) ↔ P X) :
    exp (2 * (h i + pastField G K D Z i)) *
        tiltZ (isingTiltBase G K h D Z i) (futureField G K D i) P 1 =
      ∑ X, if (pastAgrees D Z X ∧ i ∈ X) ∧ P X then (ising G K h).mass X else 0 := by
  rw [ising_tiltZ_eq_sum, mul_sum, ← sum_filter]
  refine sum_nbij' (insert i) (fun X ↦ X.erase i) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_univ, true_and]
  · rintro X ⟨⟨hx, _⟩, hP⟩
    exact ⟨⟨(pastAgrees_insert hi Z X).mpr hx, mem_insert_self _ _⟩, (hp X).mpr hP⟩
  · rintro X ⟨⟨hx, hX⟩, hP⟩
    refine ⟨⟨(pastAgrees_insert hi Z _).mp ?_, notMem_erase _ _⟩, (hp _).mp ?_⟩
    · rwa [insert_erase hX]
    rwa [insert_erase hX]
  · exact fun X hx ↦ erase_insert hx.1.2
  · exact fun X hx ↦ insert_erase hx.1.2
  · rintro X ⟨⟨hx, hX⟩, _⟩
    rw [ising_mass_insert, erase_eq_of_notMem hX, neighborField_split G K hx,
      mul_left_comm, ← exp_add]
    congr 2
    ring

theorem ising_tiltZ_minus (D Z : Finset V) (i : V) (P : Finset V → Prop) :
    tiltZ (isingTiltBase G K h D Z i) (futureField G K D i) P (-1) =
      ∑ X, if (pastAgrees D Z X ∧ i ∉ X) ∧ P X then (ising G K h).mass X else 0 := by
  simp [ising_tiltZ_eq_sum, sum_filter]

/-- The difference of the two mean future fields at the same interpolating value. -/
def futureResponse (D Z : Finset V) (i : V) (A : Finset V) (l : List V) (s : ℝ) : ℝ :=
  let w := isingTiltBase G K h D Z i
  let g := futureField G K D i
  tiltMean w g (futurePins A l) s - tiltMean w g (fun _ ↦ True) s

omit [DecidableEq V] in
private theorem conditionalPins_mass (μ : Weight (Finset V)) (A : Finset V) (l : List V)
    (H : Finset V → Prop) [DecidablePred H] :
    conditionalPins μ A l H =
      (∑ X, if H X ∧ futurePins A l X then μ.mass X else 0) /
        (∑ X, if H X then μ.mass X else 0) := by
  rw [conditionalPins_eq_mass]
  unfold futurePins
  congr 1 <;> refine sum_congr rfl fun X _ ↦ ?_ <;> split_ifs <;> rfl

/-- For an unpinned query, one intermediate mean response realizes the exact ratio.
The past can be any assignment on any set of sites other than the current site. -/
theorem exists_conditionalPins_eq_exp {D A : Finset V} {i : V} (hi : i ∉ D) (ha : i ∉ A)
    (Z : Finset V) (l : List V) :
    ∃ s ∈ Set.Ioo (-1 : ℝ) 1,
      conditionalPins (ising G K h) A l (fun X ↦ pastAgrees D Z X ∧ i ∈ X) =
        exp (2 * futureResponse G K h D Z i A l s) *
          conditionalPins (ising G K h) A l (fun X ↦ pastAgrees D Z X ∧ i ∉ X) := by
  have hp (X : Finset V) : futurePins A l (insert i X) ↔ futurePins A l X := by
    refine forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun hj ↦ ?_
    have hji : j ≠ i := fun he ↦ ha (he ▸ hj)
    simp [hji]
  have h₁ := ising_tiltZ_plus G K h hi Z (fun _ ↦ True) (fun _ ↦ Iff.rfl)
  have h₂ := ising_tiltZ_minus G K h D Z i (fun _ ↦ True)
  simp only [and_true] at h₁ h₂
  obtain ⟨s, hs, he⟩ := exists_tiltRatio_eq (isingTiltBase_nonneg G K h D Z i)
    (futureField G K D i) (futurePins A l)
  refine ⟨s, hs, ?_⟩
  rw [conditionalPins_mass, conditionalPins_mass]
  rw [← mul_div_mul_left _ _ (exp_pos (2 * (h i + pastField G K D Z i))).ne',
    ising_tiltZ_plus G K h hi Z (futurePins A l) hp, h₁,
    ising_tiltZ_minus G K h D Z i (futurePins A l), h₂] at he
  exact he

/-- Only the actual suffix at a query matters. Earlier pinned spins must already be plus. -/
def FutureFieldBound (A : Finset V) (B : V → ℝ) (L : List V) : Prop :=
  ∀ (p : List V) (i : V) (l : List V), L = p ++ i :: l → i ∉ A →
    ∀ Z : Finset V, (∀ j ∈ p.toFinset, j ∈ A → j ∈ Z) →
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, futureResponse G K h p.toFinset Z i A l s ≤ B i

omit [Fintype V] in
private theorem pastAgrees_step {D Z W : Finset V} (hw : pastAgrees D Z W) (i : V) :
    pastAgrees (insert i D) W = fun X ↦ pastAgrees D Z X ∧ (i ∈ X ↔ i ∈ W) := by
  ext X
  constructor
  · intro hx
    exact ⟨fun j hj ↦ (hx j (mem_insert_of_mem hj)).trans (hw j hj),
      hx i (mem_insert_self _ _)⟩
  rintro ⟨hx, hi⟩ j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact hi
  exact (hx j hj).trans (hw j hj).symm

/-- Pass the interpolating field estimate down all branches consistent with earlier pins.
No positivity or ferromagnetism hypothesis on the couplings is needed for this direction. -/
theorem ising_pinRatioBound_of_prefix (A : Finset V) (B : V → ℝ) {L : List V} (hl : L.Nodup)
    (hb : FutureFieldBound G K h A B L) (p l : List V) (Z : Finset V) (he : L = p ++ l)
    (hz : ∀ j ∈ p.toFinset, j ∈ A → j ∈ Z) :
    PinRatioBound (ising G K h) A B l (pastAgrees p.toFinset Z) := by
  induction l generalizing p Z with
  | nil => trivial
  | cons i l ih =>
    have hpl : (p ++ i :: l).Nodup := he ▸ hl
    have hi : i ∉ p.toFinset := fun hmem ↦
      List.disjoint_left.mp hpl.disjoint (List.mem_toFinset.mp hmem) (by simp)
    have hnext (W : Finset V) (hw : pastAgrees p.toFinset Z W) (hpin : i ∈ A → i ∈ W) :
        PinRatioBound (ising G K h) A B l
          (fun X ↦ pastAgrees p.toFinset Z X ∧ (i ∈ X ↔ i ∈ W)) := by
      have hset : (p ++ [i]).toFinset = insert i p.toFinset := by ext; simp
      rw [← pastAgrees_step hw, ← hset]
      refine ih (p ++ [i]) W (by simpa using he) ?_
      rw [hset]
      intro j hj ha
      rcases mem_insert.mp hj with rfl | hj
      · exact hpin ha
      exact (hw j hj).mpr (hz j hj ha)
    refine ⟨?_, fun ha ↦ ⟨?_, fun _ _ ↦ ?_⟩⟩
    · have hw := (pastAgrees_insert hi Z Z).mpr (fun _ _ ↦ Iff.rfl)
      simpa using hnext (insert i Z) hw (fun _ ↦ mem_insert_self _ _)
    · have hw : pastAgrees p.toFinset Z (Z.erase i) := by
        intro j hj
        have hji : j ≠ i := fun he' ↦ hi (he' ▸ hj)
        simp [hji]
      simpa using hnext (Z.erase i) hw (fun hi' ↦ (ha hi').elim)
    obtain ⟨s, hs, hr⟩ := exists_conditionalPins_eq_exp G K h hi ha Z l
    rw [hr]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb p i l he ha Z hz s ⟨hs.1.le, hs.2.le⟩)
        zero_le_two)) (div_nonneg (Reveal.event_nonneg _ _) (Reveal.event_nonneg _ _))

/-- An upper bound on the response at each unpinned query suffices for the cost theorem. -/
theorem ising_pinRatioBound (A : Finset V) (B : V → ℝ) {l : List V} (hl : l.Nodup)
    (hb : FutureFieldBound G K h A B l) :
    PinRatioBound (ising G K h) A B l (fun _ ↦ True) := by
  have he : (fun _ : Finset V ↦ True) = pastAgrees ∅ ∅ := by ext; simp [pastAgrees]
  rw [he]
  exact ising_pinRatioBound_of_prefix G K h A B hl hb [] l ∅ rfl (by simp)

/-- A sign-independent estimate using only edges to still unexposed sites. -/
theorem futureResponse_le (D Z : Finset V) (i : V) (A : Finset V) (l : List V) (s : ℝ) :
    futureResponse G K h D Z i A l s ≤ 2 * ∑ e ∈ futureEdges G D i, |K e| :=
  tiltMean_sub_le (isingTiltBase_nonneg G K h D Z i) (abs_futureField_le G K D i)
    (sum_nonneg fun _ _ ↦ abs_nonneg _) s

/-- Unconditional coarse estimate. Loops incur no charge, and parallel edges count separately. -/
theorem ising_pinRatioBound_incident (A : Finset V) {l : List V} (hl : l.Nodup) :
    PinRatioBound (ising G K h) A (fun i ↦ 2 * ∑ e ∈ influenceEdges G i, |K e|) l
      (fun _ ↦ True) := by
  apply ising_pinRatioBound G K h A _ hl
  intro p i t _ _ Z _ s _
  refine (futureResponse_le G K h p.toFinset Z i A t s).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)) zero_le_two

end StatMech.CMR.SequentialForcing
