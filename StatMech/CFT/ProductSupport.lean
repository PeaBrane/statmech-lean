module

public import StatMech.CFT.EndpointTransfer
public import StatMech.CFT.NeutralCharge
import Mathlib.Data.List.Sort
import Mathlib.Tactic.LinearCombination

/-!
# Charge-resolved primary products in the three-state spin space

The chiral triangle tests and charge conservation give upper bounds. To prove
nonvanishing we use the reflected metric, two-spin generation and a four-point
change of channel. In particular a mixed four-point function with two energies,
a parafermion and a spin forces the entire energy triple family.

The final theorem obtains the chiral upper bound itself using only the
level-one to level-three nulls, charge conservation and four-point sewing.

The support is for three incoming primary lines in a fixed charge basis.
Reversing an output leg requires charge conjugation.
-/
@[expose] public section
noncomputable section

namespace StatMech.ThreeState.ProductSupport
open Kac

/-- Four invertibles, four energies, two spins and two parafermions, in that order.
The low bit of a neutral index flips the right mover, the next flips the left. -/
abbrev Label := Fin 12

def invertible (g : Fin 4) : Label := ⟨g.val, by omega⟩
def energy (g : Fin 4) : Label := ⟨4 + g.val, by omega⟩
def spin (a : Bool) : Label := if a then 8 else 9
def para (a : Bool) : Label := if a then 10 else 11

def left (x : Label) : Fin 6 := ⟨x.val / 2, by omega⟩

def right (x : Label) : Fin 6 :=
  if x.val < 8 then ⟨2 * (x.val / 4) + x.val % 2, by omega⟩ else left x

def charge (x : Label) : ℤ := if x.val < 8 then 0 else if x.val % 2 = 0 then 1 else -1

def dual (x : Label) : Label :=
  if x.val < 8 then x else ⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩

@[simp] theorem dual_dual (x : Label) : dual (dual x) = x := by revert x; decide

theorem dual_data (x : Label) :
    left (dual x) = left x ∧ right (dual x) = right x ∧ charge (dual x) = -charge x := by
  revert x
  decide

/-- No two primary lines share both weights and charge. -/
theorem label_ext {x y : Label} :
    left x = left y → right x = right y → charge x = charge y → x = y := by
  revert x y
  decide

theorem spectrum (i j : Fin 6) :
    ((∃ x, left x = i ∧ right x = j ∧ charge x = 0) ↔ NeutralLabel i j) ∧
    (∀ a, (∃ x, left x = i ∧ right x = j ∧ charge x = charge (spin a)) ↔ ChargedLabel i j) := by
  revert i j
  decide

theorem multiplicity (i j : Fin 6) :
    (Finset.univ.filter fun x ↦ left x = i ∧ right x = j).card = d4Multiplicity i j := by
  revert i j
  decide

/-- The actual charge of the spin, as opposed to that of an equal pair. -/
theorem spin_character (a : Bool) :
    spinRotation (10 * charge (spin a)) = Generation.spinColor a := by
  cases a <;> rfl

def character (x : Label) := spinRotation (10 * charge x)

theorem charge_rule_iff (x y z : Label) :
    character x * character y * character z = 1 ↔ (charge x + charge y + charge z) % 3 = 0 := by
  unfold character
  rw [← spinRotation_add, ← spinRotation_add,
    ← (show spinRotation 0 = 1 by simp [spinRotation]), spinRotation_eq_iff]
  omega

theorem thermal_weights :
    (weight (emb (left 4)), weight (emb (right 4))) = (2 / 5, 2 / 5) ∧
    (weight (emb (left 7)), weight (emb (right 7))) = (7 / 5, 7 / 5) := by
  have he : left 4 = 2 ∧ right 4 = 2 ∧ left 7 = 3 ∧ right 7 = 3 := by decide
  norm_num [he.1, he.2.1, he.2.2.1, he.2.2.2, weight_emb, scaledWeight]

/-- Probe a neutral leg with a mixed pair. For an incoming charged leg use
two spins of its own charge, so their output has the opposite charge. -/
def probe (x : Label) : Bool × Bool :=
  if charge x = 0 then (false, true) else (decide (charge x = 1), decide (charge x = 1))

/-- In §12 the neutral outgoing probe is ordered plus, minus. The two charged
inputs have charge opposite to the output. -/
def ordered (z : Label) : Bool × Bool :=
  if charge z = 0 then (true, false) else probe (dual z)

theorem probe_nonzero {O : Orbit} (x : Label) {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] (D : Generation.PairDictionary O (left x) (right x) M) :
    (charge (spin (probe x).1) + charge (spin (probe x).2) + charge x) % 3 = 0 ∧
      D.vector (probe x) ≠ 0 := by
  have total : ∀ y, (charge (spin (probe y).1) + charge (spin (probe y).2) + charge y) % 3 = 0 :=
    by decide
  refine ⟨total x, ?_⟩
  unfold probe
  split
  · exact D.neutral.mpr ((spectrum _ _).1.mp ⟨x, rfl, rfl, by assumption⟩)
  · apply (D.charged _).mpr
    exact (show ∀ y, charge y ≠ 0 → ChargedLabel (left y) (right y) by decide) x (by assumption)

/-- Minimal-model admissibility with either Kac representative on the third leg. -/
def chiral (i j k : Fin 6) : Prop :=
  (triangle (row i) (row j) (row k) 10 ∧ triangle (col i) (col j) (col k) 12) ∨
  (triangle (row i) (row j) (5 - row k) 10 ∧ triangle (col i) (col j) (6 - col k) 12)

instance (i j k : Fin 6) : Decidable (chiral i j k) := by unfold chiral; infer_instance

theorem chiral_spin (i k : Fin 6) : chiral i 4 k ↔ Generation.SpinEdge i k :=
  (graph_iff i k).symm

/-- Upper bound from the two chiral fusion tests and total color. -/
def incoming (x y z : Label) : Prop :=
  (charge x + charge y + charge z) % 3 = 0 ∧
  chiral (left x) (left y) (left z) ∧ chiral (right x) (right y) (right z)

instance (x y z : Label) : Decidable (incoming x y z) := by unfold incoming; infer_instance

def allowed (x y z : Label) : Prop := incoming x y (dual z)

instance (x y z : Label) : Decidable (allowed x y z) := by unfold allowed; infer_instance

/-- The two changes of channel use the same four external fields. The hypothesis
only concerns transport of coefficient vectors and their factorization at each cut. -/
theorem recut_of_linear {T : Label → Label → Label → Prop} {x y z w : Label}
    (F : (Label → ℂ) →ₗ[ℂ] (Label → ℂ)) (v : Label → ℂ)
    (first : ∀ i, v i ≠ 0 ↔ T x y i ∧ T z w (dual i))
    (second : ∀ j, F v j ≠ 0 ↔ T x z j ∧ T y w (dual j))
    {j : Label} (h₁ : T x z j) (h₂ : T y w (dual j)) :
    ∃ i, T x y i ∧ T z w (dual i) := by
  by_contra h
  have hv : v = 0 := by
    funext i
    by_contra hn
    exact h ⟨i, (first i).mp hn⟩
  exact (second j).mpr ⟨h₁, h₂⟩ (by rw [hv, map_zero]; rfl)

/-- Consequences of genus-zero sewing on a charge basis. The spin probe for
each line may have either ordering. No thermal coupling is assumed. -/
structure Sphere (T : Label → Label → Label → Prop) : Prop where
  upper : ∀ {x y z}, T x y z → incoming x y z
  swap : ∀ {x y z}, T x y z → T y x z
  rotate : ∀ {x y z}, T x y z → T y z x
  vacuum : ∀ x, T x (dual x) 0
  probes : ∀ z, ∃ a b, T (spin a) (spin b) z
  recut : ∀ {x y z w i}, T x y i → T z w (dual i) → ∃ j, T x z j ∧ T y w (dual j)

abbrev Triple := Label × Label × Label

open Classical in
def triples (T : Label → Label → Label → Prop) : Finset Triple :=
  Finset.univ.filter fun t ↦ T t.1 t.2.1 t.2.2

def forgetOrder (t : Triple) : Multiset Label := {t.1} + {t.2.1} + {t.2.2}

def unordered (T : Label → Label → Label → Prop) : Finset (Multiset Label) :=
  (triples T).image forgetOrder

open Classical in
def singlePairs (T : Label → Label → Label → Prop) : Finset (Label × Label) :=
  Finset.univ.filter fun p ↦ ∃! z, T p.1 p.2 (dual z)

private def sortedTriples : Finset Triple :=
  Finset.univ.filter fun t ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ incoming t.1 t.2.1 t.2.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem sorted_count : sortedTriples.card = 46 := by decide +kernel

private theorem sorted_inj : Set.InjOn forgetOrder sortedTriples := by
  rintro ⟨a,b,c⟩ h₁ ⟨x,y,z⟩ h₂ he
  simp only [Finset.mem_coe, sortedTriples, Finset.mem_filter, Finset.mem_univ,
    true_and] at h₁ h₂
  have hp : List.Perm [a,b,c] [x,y,z] := Multiset.coe_eq_coe.mp he
  have eq := hp.eq_of_pairwise' (r := (· ≤ · : Label → Label → Prop))
    (by simp [h₁.1, h₁.2.1, h₁.1.trans h₁.2.1])
    (by simp [h₂.1, h₂.2.1, h₂.1.trans h₂.2.1])
  simpa using eq

namespace Sphere
variable {T : Label → Label → Label → Prop} (h : Sphere T)

private def Single (x y z : Label) : Prop := ∀ w, incoming x y w → w = z
private def Energy (x : Label) : Prop := 4 ≤ x ∧ x < 8
private def Direct (x y z : Label) : Prop :=
  Single x y z ∨ ∃ a b, x = spin a ∧ y = spin b

private instance (x y z : Label) : Decidable (Single x y z) := by unfold Single; infer_instance
private instance (x : Label) : Decidable (Energy x) := by unfold Energy; infer_instance
private instance (x y z : Label) : Decidable (Direct x y z) := by unfold Direct; infer_instance

set_option maxHeartbeats 1600000 in
private theorem reductions (x y z : Label) (hu : incoming x y z) :
    Direct x y z ∨ Direct y z x ∨ Direct z x y ∨ Energy x ∧ Energy y ∧ Energy z := by
  revert x y z
  decide +kernel

include h

/-- The vacuum coefficient of the reflected cut prevents an empty product. -/
theorem nonempty (x y : Label) : ∃ z, T x y z := by
  obtain ⟨z, hz, _⟩ := h.recut (h.vacuum x) (h.vacuum y)
  exact ⟨z, hz⟩

private theorem single {x y z : Label} (hs : Single x y z) : T x y z := by
  obtain ⟨w, hw⟩ := h.nonempty x y
  exact hs w (h.upper hw) ▸ hw

/-- Total charge fixes the unordered pair of spin probes of a given line. -/
theorem spin_pair (a b : Bool) (z : Label) (hu : incoming (spin a) (spin b) z) :
    T (spin a) (spin b) z := by
  have unique : ∀ a b c d z, incoming (spin a) (spin b) z → incoming (spin c) (spin d) z →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide
  obtain ⟨c, d, ht⟩ := h.probes z
  rcases unique a b c d z hu (h.upper ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ht
  · exact h.swap ht

private theorem direct {x y z : Label} (hu : incoming x y z) (hd : Direct x y z) :
    T x y z := by
  rcases hd with hs | ⟨a, b, rfl, rfl⟩
  · exact h.single hs
  · exact h.spin_pair a b z hu

set_option maxHeartbeats 1200000 in
private theorem energy_triple {x y z : Label} (hu : incoming x y z)
    (hx : Energy x) (hy : Energy y) (hz : Energy z) : T x y z := by
  have ep : ∀ a, Energy a → Single a 10 9 := by decide
  have ss : ∀ a, Energy a → incoming (spin false) (spin true) a := by decide
  have unique : ∀ a b c, Energy a → Energy b → Energy c → incoming a b c →
      ∀ i, incoming a b i → incoming 10 9 (dual i) → i = c := by decide +kernel
  -- The cut (Eₓ P⁺)(Eᵧ S⁻) uses S⁺ paired with S⁻. Recutting leaves just
  -- one common channel of (Eₓ Eᵧ) and (P⁺ S⁻), since the latter excludes invertibles.
  have h₁ : T x 10 9 := h.single (ep x hx)
  have h₂ : T y 9 (dual 9) := h.rotate (h.rotate (h.spin_pair false true y (ss y hy)))
  obtain ⟨i, hi, hj⟩ := h.recut h₁ h₂
  exact unique x y z hx hy hz hu i (h.upper hi) (h.upper hj) ▸ hi

/-- Exact nonvanishing of all charge-resolved sphere three-point couplings. -/
theorem exactSupport (x y z : Label) : T x y z ↔ incoming x y z := by
  refine ⟨h.upper, fun hu ↦ ?_⟩
  have rot : ∀ a b c, incoming a b c → incoming b c a := by decide +kernel
  rcases reductions x y z hu with hd | hd | hd | ⟨hx, hy, hz⟩
  · exact h.direct hu hd
  · exact h.rotate (h.rotate (h.direct (rot _ _ _ hu) hd))
  · exact h.rotate (h.direct (rot _ _ _ (rot _ _ _ hu)) hd)
  · exact h.energy_triple hu hx hy hz

theorem output (x y z : Label) : T x y (dual z) ↔ allowed x y z := h.exactSupport _ _ _

/-- Neutral products. Addition in the two independent order-two groups is XOR. -/
theorem neutral_table (g l : Fin 4) (z : Label) :
    (T (invertible g) (invertible l) (dual z) ↔ z = invertible (g ^^^ l)) ∧
    (T (invertible g) (energy l) (dual z) ↔ z = energy (g ^^^ l)) ∧
    (T (energy g) (energy l) (dual z) ↔
      z = invertible (g ^^^ l) ∨ z = energy (g ^^^ l ^^^ 3)) := by
  simp only [h.output]
  revert g l z
  decide +kernel

/-- The action of the neutral sectors on the two charged doublets. -/
theorem mixed_table (g : Fin 4) (a : Bool) (z : Label) :
    (T (invertible g) (spin a) (dual z) ↔ z = spin a) ∧
    (T (invertible g) (para a) (dual z) ↔ z = para a) ∧
    (T (energy g) (para a) (dual z) ↔ z = spin a) ∧
    (T (energy g) (spin a) (dual z) ↔ z = spin a ∨ z = para a) := by
  simp only [h.output]
  revert g a z
  decide +kernel

/-- Equal charges add to the opposite charge. Opposite charges give neutral outputs. -/
theorem charged_table (a : Bool) (z : Label) :
    (T (spin a) (spin a) (dual z) ↔ z = spin (!a) ∨ z = para (!a)) ∧
    (T (spin a) (spin (!a)) (dual z) ↔ ∃ g, z = invertible g ∨ z = energy g) ∧
    (T (para a) (para a) (dual z) ↔ z = para (!a)) ∧
    (T (para a) (para (!a)) (dual z) ↔ ∃ g, z = invertible g) ∧
    (T (para a) (spin a) (dual z) ↔ z = spin (!a)) ∧
    (T (para a) (spin (!a)) (dual z) ↔ ∃ g, z = energy g) := by
  simp only [h.output]
  revert a z
  decide +kernel

/-- The thermal scalar squared has exactly the vacuum and the (7/5, 7/5) channel. -/
theorem thermal (z : Label) : T 4 4 (dual z) ↔ z = 0 ∨ z = 7 := by
  rw [h.exactSupport]
  revert z
  decide

private theorem sorted_image : unordered T = sortedTriples.image forgetOrder := by
  classical
  have put {x y z : Label} (ht : T x y z) (hxy : x ≤ y) (hyz : y ≤ z) :
      forgetOrder (x,y,z) ∈ sortedTriples.image forgetOrder :=
    Finset.mem_image.mpr ⟨(x,y,z), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hxy, hyz, h.upper ht⟩, rfl⟩
  apply Finset.Subset.antisymm
  · apply Finset.image_subset_iff.mpr
    rintro ⟨x,y,z⟩ ht
    have t : T x y z := (Finset.mem_filter.mp ht).2
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact put t hxy hyz
      rcases le_total x z with hxz | hzx
      · convert put (h.rotate (h.swap t)) hxz hzy using 1; simp only [forgetOrder]; ac_rfl
      · convert put (h.rotate (h.rotate t)) hzx hxy using 1; simp only [forgetOrder]; ac_rfl
    · rcases le_total x z with hxz | hzx
      · convert put (h.swap t) hyx hxz using 1; simp only [forgetOrder]; ac_rfl
      rcases le_total y z with hyz | hzy
      · convert put (h.rotate t) hyz hzx using 1; simp only [forgetOrder]; ac_rfl
      · convert put (h.swap (h.rotate t)) hzy hyx using 1; simp only [forgetOrder]; ac_rfl
  · apply Finset.image_subset_image
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h.exactSupport _ _ _).mpr (Finset.mem_filter.mp ht).2.2.2⟩

/-- The actual set of unordered incoming triples, allowing repetitions. -/
theorem unordered_count : (unordered T).card = 46 := by
  rw [h.sorted_image, Finset.card_image_of_injOn sorted_inj, sorted_count]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem ordered_count : (triples T).card = 210 := by
  have eq : triples T = Finset.univ.filter (fun t : Triple ↦ incoming t.1 t.2.1 t.2.2) := by
    ext t
    simp [triples, h.exactSupport]
  rw [eq]
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem single_pair_count : (singlePairs T).card = 102 := by
  have eq : singlePairs T = Finset.univ.filter (fun p : Label × Label ↦
      ∃ z, allowed p.1 p.2 z ∧ ∀ w, allowed p.1 p.2 w → w = z) := by
    ext p
    simp [singlePairs, ExistsUnique, h.output]
  rw [eq]
  decide +kernel

end Sphere

/-! ## Replacing the fusion upper bound by Ward tests through level three -/

/-- One ordered chiral matrix element, with the first leg at zero, the second
at one and the third at infinity. Only the ket needs a unitary module. -/
def Ward (i j k : Fin 6) : Prop :=
  ∃ (A B : Type) (_ : NormedAddCommGroup A) (_ : InnerProductSpace ℂ A)
    (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
    (R : Virasoro A (4/5)) (S : Virasoro B (4/5))
    (v : A) (u : B) (M : B →ₗ[ℂ] A →ₗ[ℂ] ℂ) (D : B → A → ℂ),
    R.IsUnitary ∧ R.HighestWeight (scaledWeight i / (15 : ℂ)) v ∧
    S.HighestWeight (scaledWeight k / (15 : ℂ)) u ∧ M u v ≠ 0 ∧
    SignedWard R S (scaledWeight j / (15 : ℂ)) M D

private def short (x y z : ℤ) : Prop :=
  let d := x + y - z
  (x = 0 → d = 0) ∧
  (x = 6 → d * (d + 15) - 18 * (d + y) = 0) ∧
  (x = 21 ∨ x = 10 → d * (d + 15) * (d + 30) -
    2 * (x + 15) * (d + y + 15) * d + x * (x + 15) * (d + 2 * y) = 0)

private instance (x y z : ℤ) : Decidable (short x y z) := by
  unfold short
  dsimp only
  infer_instance

private theorem Ward.short_test {i j k : Fin 6} (h : Ward i j k) :
    short (scaledWeight i) (scaledWeight j) (scaledWeight k) := by
  obtain ⟨A,B,_,_,_,_,R,S,v,u,M,D,hr,hv,hu,hn,hw⟩ := h
  generalize scaledWeight i = x at *
  generalize scaledWeight j = y at *
  generalize scaledWeight k = z at *
  have e (n l : ℕ) (hp : 0 < n) :
      M u (R.mode (-(n : ℤ)) ((R.mode (-1) ^ l) v)) =
      ((x : ℂ)/15 + l + n * ((y : ℂ)/15) - (z : ℂ)/15) * M u ((R.mode (-1) ^ l) v) := by
    have ht := hw.transfer (Virasoro.translation_energy hv.energy l) hu.energy (-(n : ℤ))
    rw [neg_neg, hu.positive _ (Int.natCast_pos.mpr hp), map_zero, LinearMap.zero_apply,
      Int.cast_neg, Int.cast_natCast] at ht
    linear_combination -ht
  have e₁ := e 1 0 (by decide)
  have e₂ := e 2 0 (by decide)
  have e₃ := e 3 0 (by decide)
  have e₁₁ := e 1 1 (by decide)
  have e₂₁ := e 2 1 (by decide)
  have e₁₁₁ := e 1 2 (by decide)
  norm_num [pow_two, mul_apply_eq_comp] at e₁ e₂ e₃ e₁₁ e₂₁ e₁₁₁
  have cancel (d : ℤ) (hd : (d : ℂ) * M u v = 0) : d = 0 := by
    exact_mod_cast (mul_eq_zero.mp hd).resolve_right hn
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · subst x
    norm_num at hv e₁
    rw [Virasoro.vacuum_null hr hv, map_zero] at e₁
    apply cancel
    push_cast
    linear_combination -15 * e₁
  · subst x
    have hv' : R.HighestWeight (2 / 5) v := by convert hv using 1; norm_num
    have he := congrArg (M u) (Virasoro.thermal_null_monic hr hv')
    rw [map_sub, map_smul, smul_eq_mul, map_zero, e₁₁, e₁, e₂] at he
    apply cancel
    push_cast
    norm_num at he
    linear_combination 225 * he
  · have he := congrArg (M u) (Virasoro.levelThree_null hr hv (by
      rcases hx with rfl | rfl <;> norm_num))
    rw [Virasoro.levelThreeVector, map_add, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, map_zero, e₁₁₁, e₁₁, e₂₁, e₁, e₃] at he
    apply cancel
    push_cast
    linear_combination 3375 * he


private def tests (i j k : Fin 6) : Prop :=
  short (scaledWeight i) (scaledWeight j) (scaledWeight k) ∧
  short (scaledWeight j) (scaledWeight k) (scaledWeight i) ∧
  short (scaledWeight k) (scaledWeight i) (scaledWeight j)

private instance (i j k : Fin 6) : Decidable (tests i j k) := by unfold tests; infer_instance

private def candidate (x y z : Label) : Prop :=
  (charge x + charge y + charge z) % 3 = 0 ∧ tests (left x) (left y) (left z) ∧
  tests (right x) (right y) (right z)

private instance (x y z : Label) : Decidable (candidate x y z) := by
  unfold candidate
  infer_instance

/-- A nonzero coupling with third leg z has a four-point extension
with any fourth field a, by pairing a with the dual of z and then recutting. -/
private def extendible (x y z a : Label) : Prop :=
  ∃ b, candidate (dual z) a b ∧ ∃ i, candidate x a i ∧ candidate y b (dual i)

private instance (x y z a : Label) : Decidable (extendible x y z a) := by
  unfold extendible
  infer_instance

set_option maxHeartbeats 2400000 in
private theorem eliminate (x y z : Label) :
    candidate x y z → ¬ incoming x y z → ¬ extendible x y z 4 ∨ ¬ extendible x y z 10 := by
  revert x y z
  decide +kernel

/-- The level-one, two and three endpoint nulls together with recutting
against the thermal field and a parafermion suffice for the chiral upper
bound. No higher null or assumption of the minimal-model fusion rule is used. -/
theorem Sphere.ofWard {T : Label → Label → Label → Prop}
    (ward : ∀ {x y z}, T x y z → Ward (left x) (left y) (left z) ∧
      Ward (right x) (right y) (right z))
    (color : ∀ {x y z}, T x y z → (charge x + charge y + charge z) % 3 = 0)
    (swap : ∀ {x y z}, T x y z → T y x z)
    (rotate : ∀ {x y z}, T x y z → T y z x)
    (vacuum : ∀ x, T x (dual x) 0)
    (probes : ∀ z, ∃ a b, T (spin a) (spin b) z)
    (recut : ∀ {x y z w i}, T x y i → T z w (dual i) → ∃ j, T x z j ∧ T y w (dual j)) :
    Sphere T := by
  refine ⟨?_, swap, rotate, vacuum, probes, recut⟩
  have necessary {x y z} (ht : T x y z) : candidate x y z := by
    have ha := ward ht
    have hb := ward (rotate ht)
    have hc := ward (rotate (rotate ht))
    exact ⟨color ht, ⟨ha.1.short_test, hb.1.short_test, hc.1.short_test⟩,
      ha.2.short_test, hb.2.short_test, hc.2.short_test⟩
  intro x y z ht
  have ext (a) : extendible x y z a := by
    obtain ⟨b, hb, _⟩ := recut (vacuum (dual z)) (vacuum a)
    obtain ⟨i, hi, hj⟩ := recut ht (rotate hb)
    exact ⟨b, necessary hb, i, necessary hi, necessary hj⟩
  by_contra h
  exact (eliminate x y z (necessary ht) h).elim (· (ext 4)) (· (ext 10))

end StatMech.ThreeState.ProductSupport
