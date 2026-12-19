module

public import StatMech.Finite.Bernoulli
public import StatMech.Finite.Product
public import StatMech.Finite.Bonds
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! One attempt per target. A conditional opening bound off the target's star
couples the occupied site cluster into the physical bond cluster. All masses
may be unnormalized, including the zero mass of an impossible transcript. -/
@[expose] public section
noncomputable section
open Finset
namespace StatMech.Network

variable {V E : Type*} (G : Network V E)

def OffStar (v : V) (f : Finset E → ℝ) : Prop :=
  ∀ A B, (∀ a, G.src a ≠ v → G.dst a ≠ v → (a ∈ A ↔ a ∈ B)) → f A = f B

variable [Fintype E] [DecidableEq E] (p : V → Set.Icc (0 : ℝ) 1)

/-- Test the conditional opening probability against every nonnegative
observable away from the target. Self-loops are never used in exploration. -/
def FloorAt (w : Finset E → ℝ) (v : V) : Prop :=
  ∀ e, G.src e ≠ G.dst e → (G.src e = v ∨ G.dst e = v) →
    ∀ f : Finset E → ℝ, (∀ A, 0 ≤ f A) → G.OffStar v f →
      (p v).val * (∑ A, w A * f A) ≤ ∑ A, if e ∈ A then w A * f A else 0

def OffStarFloor (w : Finset E → ℝ) : Prop := ∀ v, G.FloorAt p w v

def siteEdges (X : V → Bool) : Finset E :=
  univ.filter fun e => X (G.src e) = true ∧ X (G.dst e) = true

variable [Fintype V] [DecidableEq V] (o : V) (w : Finset E → ℝ)

/-- The complete list of open and closed observations off the star of v. -/
def offStarTrace (v : V) (A : Finset E) : Finset E :=
  A.filter fun e => G.src e ≠ v ∧ G.dst e ≠ v

omit [Fintype V] in
/-- The weighted test formulation amounts to checking ordinary conditional
probabilities on positive-mass complete off-star histories. -/
theorem floorAt_iff_trace (hw : ∀ A, 0 ≤ w A) (v : V) :
    G.FloorAt p w v ↔
      ∀ e, G.src e ≠ G.dst e → (G.src e = v ∨ G.dst e = v) →
        ∀ B : Finset E, 0 < ∑ A with G.offStarTrace v A = B, w A →
          (p v).val ≤ (∑ A with G.offStarTrace v A = B, if e ∈ A then w A else 0) /
            ∑ A with G.offStarTrace v A = B, w A := by
  constructor
  · intro h e he hv B hb
    let f (A : Finset E) : ℝ := if G.offStarTrace v A = B then 1 else 0
    have ho : G.OffStar v f := by
      intro A A' ha
      have ht : G.offStarTrace v A = G.offStarTrace v A' := by
        ext a
        simp only [offStarTrace, mem_filter]
        by_cases hs : G.src a = v
        · simp [hs]
        by_cases hd : G.dst a = v
        · simp [hd]
        exact and_congr_left' (ha a hs hd)
      simp [f, ht]
    have hn (A) : 0 ≤ f A := by unfold f; split <;> simp
    apply (le_div_iff₀ hb).mpr
    rw [sum_filter, sum_filter]
    have h' := h e he hv f hn ho
    simp only [f, mul_ite, mul_one, mul_zero] at h'
    refine h'.trans_eq (sum_congr rfl fun A _ => ?_)
    by_cases ha : e ∈ A <;> simp [ha]
  · intro h e he hv f hf ho
    rw [← sum_fiberwise univ (G.offStarTrace v) (fun A => w A * f A),
      ← sum_fiberwise univ (G.offStarTrace v) (fun A => if e ∈ A then w A * f A else 0),
      mul_sum]
    apply sum_le_sum
    intro B _
    let S := univ.filter fun A => G.offStarTrace v A = B
    have hb : (p v).val * (∑ A ∈ S, w A) ≤ ∑ A ∈ S, if e ∈ A then w A else 0 := by
      rcases (sum_nonneg (s := S) (fun A _ => hw A)).eq_or_lt with hz | hp
      · rw [← hz, mul_zero]
        exact sum_nonneg fun A _ => by split; exact hw A; exact le_rfl
      exact (le_div_iff₀ hp).mp (h e he hv B hp)
    have hc (A) (ha : A ∈ S) : f A = f B := by
      apply ho
      intro a hs hd
      rw [← (mem_filter.mp ha).2]
      simp [offStarTrace, hs, hd]
    have hmul := mul_le_mul_of_nonneg_right hb (hf B)
    rw [mul_assoc, sum_mul, sum_mul] at hmul
    refine Eq.trans_le (congrArg ((p v).val * ·)
      (sum_congr rfl fun A ha => congrArg (w A * ·) (hc A ha))) (hmul.trans_eq ?_)
    apply sum_congr rfl
    intro A ha
    rw [hc A ha]
    split <;> simp

omit [Fintype V] [DecidableEq V] in
theorem floorAt_zero (hw : ∀ A, 0 ≤ w A) {v : V} (hv : (p v).val = 0) :
    G.FloorAt p w v := by
  intro e _ _ f hf _
  rw [hv, zero_mul]
  apply sum_nonneg
  intro A _
  split
  · exact mul_nonneg (hw A) (hf A)
  exact le_rfl

/-- Product site law with the root occupied deterministically. -/
def rootedSites : Weight (V → Bool) :=
  Weight.product fun v => Weight.bernoulli (if v = o then ⟨1, zero_le_one, le_rfl⟩ else p v)

/-- The witnessing physical paths stay inside the occupied site cluster. -/
structure ClusterCoupling (μ : Weight (V → Bool)) where
  mass : Finset E → (V → Bool) → ℝ
  nonneg : ∀ A X, 0 ≤ mass A X
  physical : ∀ A, ∑ X, mass A X = w A
  sites : ∀ X, ∑ A, mass A X = (∑ A, w A) * μ.prob X
  contained : ∀ A X, mass A X ≠ 0 → ∀ x, G.Linked (G.siteEdges X) o x →
    G.Linked (A ∩ G.siteEdges X) o x

abbrev OneAttemptCoupling := G.ClusterCoupling o w (rootedSites p o)

namespace OneAttempt

private def conditional (U R : Finset V) (i : V) : Set.Icc (0 : ℝ) 1 :=
  if i ∈ U then p i else if i ∈ R then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

private def completion (U R : Finset V) : Weight (V → Bool) :=
  Weight.product fun i => Weight.bernoulli (conditional p U R i)

private theorem bernoulli_prob (r : Set.Icc (0 : ℝ) 1) (b : Bool) :
    (Weight.bernoulli r).prob b = if b then r.val else 1 - r.val := by
  simp [Weight.prob, Weight.total, Weight.bernoulli]

private theorem completion_split (U R : Finset V) (v : V) (hv : v ∈ U) (hr : v ∉ R)
    (X : V → Bool) :
    (p v).val * (completion p (U.erase v) (insert v R)).prob X +
    (1 - (p v).val) * (completion p (U.erase v) R).prob X =
      (completion p U R).prob X := by
  let d (S T : Finset V) (i : V) :=
    (Weight.bernoulli (conditional p S T i)).prob (X i)
  have hs (S T : Finset V) : (completion p S T).prob X =
      d S T v * ∏ i ∈ univ.erase v, d S T i := by
    rw [completion, Weight.product_prob]
    exact (mul_prod_erase _ (d S T) (mem_univ v)).symm
  have hpos : ∏ i ∈ univ.erase v, d (U.erase v) (insert v R) i =
      ∏ i ∈ univ.erase v, d U R i :=
    prod_congr rfl fun i hi => by simp [d, conditional, (mem_erase.mp hi).1]
  have hneg : ∏ i ∈ univ.erase v, d (U.erase v) R i =
      ∏ i ∈ univ.erase v, d U R i :=
    prod_congr rfl fun i hi => by simp [d, conditional, (mem_erase.mp hi).1]
  rw [hs, hs, hs, hpos, hneg, ← mul_assoc, ← mul_assoc, ← add_mul]
  congr 1
  cases h : X v <;> simp [d, conditional, bernoulli_prob, hv, hr, h]

private theorem completion_fixed {U R : Finset V} {X : V → Bool}
    (hx : (completion p U R).prob X ≠ 0) {i : V} (hi : i ∉ U) :
    X i = true ↔ i ∈ R := by
  rw [completion, Weight.product_prob] at hx
  by_contra h
  apply hx
  apply prod_eq_zero (mem_univ i)
  by_cases hr : i ∈ R <;> simp_all [conditional, bernoulli_prob]

omit [Fintype V] [DecidableEq V] in
/-- Reweighting by the likelihood of a transcript leaves all floors for
targets whose stars it did not query intact. -/
private theorem restrict_floor {v : V} (h : G.FloorAt p w v) (g : Finset E → ℝ)
    (hg : ∀ A, 0 ≤ g A) (ho : G.OffStar v g) :
    G.FloorAt p (fun A => w A * g A) v := by
  intro e he hv f hf hf'
  simp only [mul_assoc]
  exact h e he hv (fun A => g A * f A) (fun A => mul_nonneg (hg A) (hf A))
    (fun A B hab => congrArg₂ (· * ·) (ho A B hab) (hf' A B hab))

omit [Fintype V] [DecidableEq V] in
private theorem thinning (hw : ∀ A, 0 ≤ w A) {v : V} (h : G.FloorAt p w v)
    {e : E} (he : G.src e ≠ G.dst e) (hv : G.src e = v ∨ G.dst e = v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (∑ A, w A * (if e ∈ A then t else 0)) = (p v).val * ∑ A, w A := by
  have hle := h e he hv (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simp only [mul_one] at hle
  let d := ∑ A, if e ∈ A then w A else 0
  let a := (p v).val * ∑ A, w A
  have ha : 0 ≤ a := mul_nonneg (p v).property.1 (sum_nonneg fun A _ => hw A)
  change a ≤ d at hle
  have ht : a / d ≤ 1 ∧ d * (a / d) = a := by
    rcases (ha.trans hle).eq_or_lt with hh|hh
    · rw [← hh, show a = 0 from le_antisymm (hle.trans hh.ge) ha]
      simp
    exact ⟨(div_le_one hh).mpr hle, mul_div_cancel₀ _ hh.ne'⟩
  refine ⟨a / d, div_nonneg ha (ha.trans hle), ht.1, ?_⟩
  change _ = a
  refine Eq.trans ?_ ht.2
  unfold d
  rw [sum_mul]
  apply sum_congr rfl
  intro A _
  split <;> simp

private def Across (R : Finset V) (e : E) (v : V) : Prop :=
  (G.src e ∈ R ∧ G.dst e = v) ∨ (G.dst e ∈ R ∧ G.src e = v)

/-- All reached vertices have physical paths using only edges inside R.
The universal quantifier on B lets the reached set grow by one vertex. -/
private def Reached (R : Finset V) : Prop :=
  ∀ A, w A ≠ 0 → ∀ B : Finset E,
    (∀ a ∈ A, G.src a ∈ R → G.dst a ∈ R → a ∈ B) → ∀ x ∈ R, G.Linked B o x

omit [Fintype E] [Fintype V] in
private theorem extend {R : Finset V} {e : E} {v : V} (h : Reached G o w R)
    (ha : Across G R e v) (t : ℝ) :
    Reached G o (fun A => w A * (if e ∈ A then t else 0)) (insert v R) := by
  intro A hA B hB x hx
  have hw : w A ≠ 0 := left_ne_zero_of_mul hA
  have he : e ∈ A := by
    by_contra hn
    simp [hn] at hA
  have old : ∀ y ∈ R, G.Linked B o y := h A hw B fun a h' hs hd =>
    hB a h' (mem_insert_of_mem hs) (mem_insert_of_mem hd)
  rcases mem_insert.mp hx with rfl|hx
  · rcases ha with ⟨hu, rfl⟩|⟨hu, rfl⟩
    · exact Eq.trans (old _ hu) (G.edge_linked B
        (hB e he (mem_insert_of_mem hu) (mem_insert_self _ _)))
    · exact Eq.trans (old _ hu) (G.edge_linked B
        (hB e he (mem_insert_self _ _) (mem_insert_of_mem hu))).symm
  · exact old x hx

private theorem finish {U R : Finset V} (hw : ∀ A, 0 ≤ w A)
    (ho : o ∈ R) (hR : Reached G o w R) (hstop : ¬ ∃ v ∈ U, ∃ e, Across G R e v) :
    Nonempty (G.ClusterCoupling o w (completion p U R)) := by
  let μ := completion p U R
  refine ⟨⟨fun A X => w A * μ.prob X, fun A X => mul_nonneg (hw A) (μ.prob_nonneg X),
    fun A => by rw [← mul_sum, Weight.sum_prob, mul_one], fun X => by rw [sum_mul], ?_⟩⟩
  intro A X hAX x hx
  have occ {i : V} (hi : i ∉ U) : X i = true ↔ i ∈ R :=
    completion_fixed p (right_ne_zero_of_mul hAX) hi
  have hc : G.Compatible (G.siteEdges X) (fun y => y ∈ R) := by
    intro e he
    obtain ⟨hs, hd⟩ := (mem_filter.mp he).2
    apply propext
    constructor
    · intro hu
      exact (occ (fun hd' => hstop ⟨_, hd', e, .inl ⟨hu, rfl⟩⟩)).mp hd
    · intro hu
      exact (occ (fun hs' => hstop ⟨_, hs', e, .inr ⟨hu, rfl⟩⟩)).mp hs
  have hxR : x ∈ R := Eq.mp (G.eq_of_compatible _ hc hx) ho
  apply hR A (left_ne_zero_of_mul hAX) _ _ x hxR
  intro e he hs hd
  refine mem_inter.mpr ⟨he, mem_filter.mpr ⟨mem_univ e, ?_, ?_⟩⟩
  · exact (occ (fun hs' => hstop ⟨_, hs', e, .inr ⟨hd, rfl⟩⟩)).mpr hs
  · exact (occ (fun hd' => hstop ⟨_, hd', e, .inl ⟨hs, rfl⟩⟩)).mpr hd

private theorem combine {U R : Finset V} {v : V} (hv : v ∈ U) (hr : v ∉ R)
    (g : Finset E → ℝ) (ht : (∑ A, w A * g A) = (p v).val * ∑ A, w A)
    (yes : G.ClusterCoupling o (fun A => w A * g A)
      (completion p (U.erase v) (insert v R)))
    (no : G.ClusterCoupling o (fun A => w A * (1 - g A))
      (completion p (U.erase v) R)) :
    Nonempty (G.ClusterCoupling o w (completion p U R)) := by
  refine ⟨⟨fun A X => yes.mass A X + no.mass A X,
    fun A X => add_nonneg (yes.nonneg A X) (no.nonneg A X), ?_, ?_, ?_⟩⟩
  · intro A
    rw [sum_add_distrib, yes.physical, no.physical]
    ring
  · intro X
    have ht' : (∑ A, w A * (1 - g A)) = (1 - (p v).val) * ∑ A, w A := by
      simp only [mul_sub, mul_one, sum_sub_distrib, ht, sub_mul, one_mul]
    rw [sum_add_distrib, yes.sites, no.sites, ht, ht', ← completion_split p U R v hv hr X]
    ring
  · intro A X h
    by_cases hy : yes.mass A X = 0
    · exact no.contained A X (by simpa [hy] using h)
    exact yes.contained A X hy

private theorem explore (U R : Finset V) (hw : ∀ A, 0 ≤ w A)
    (hf : ∀ v ∈ U, G.FloorAt p w v) (ho : o ∈ R) (hd : ∀ v ∈ U, v ∉ R)
    (hR : Reached G o w R) :
    Nonempty (G.ClusterCoupling o w (completion p U R)) := by
  classical
  induction U using Finset.strongInductionOn generalizing w R with
  | _ U ih =>
    by_cases h : ∃ v ∈ U, ∃ e, Across G R e v
    swap
    · exact finish G p o w hw ho hR h
    obtain ⟨v, hv, e, ha⟩ := h
    have hr := hd v hv
    have he : G.src e ≠ G.dst e := by
      intro he
      rcases ha with ⟨hu, h'⟩|⟨hu, h'⟩
      · exact hr ((he.trans h') ▸ hu)
      · exact hr ((he.symm.trans h') ▸ hu)
    have hv' : G.src e = v ∨ G.dst e = v :=
      ha.elim (fun h' => .inr h'.2) (fun h' => .inl h'.2)
    obtain ⟨t, ht0, ht1, ht⟩ := thinning G p w hw (hf v hv) he hv'
    let g (A : Finset E) : ℝ := if e ∈ A then t else 0
    have hg (A) : 0 ≤ g A := by
      unfold g
      split
      · exact ht0
      exact le_rfl
    have hg' (A) : 0 ≤ 1 - g A := by
      apply sub_nonneg.mpr
      unfold g
      split
      · exact ht1
      exact zero_le_one
    -- Both endpoints have now been tried. Neither likelihood sees an
    -- edge incident to any of the remaining fresh vertices.
    have outside (x) (hx : x ∈ U.erase v) : G.OffStar x g := by
      obtain ⟨hxv, hxU⟩ := mem_erase.mp hx
      have hxR := hd x hxU
      intro A B hab
      have same : e ∈ A ↔ e ∈ B := by
        rcases ha with ⟨hu, h'⟩|⟨hu, h'⟩
        · exact hab e (fun he' => hxR (he' ▸ hu)) (h' ▸ hxv.symm)
        · exact hab e (h' ▸ hxv.symm) (fun he' => hxR (he' ▸ hu))
      simp only [g, same]
    have hyes := ih (U.erase v) (erase_ssubset hv) (fun A => w A * g A) (insert v R)
      (fun A => mul_nonneg (hw A) (hg A))
      (fun x hx => restrict_floor G p w (hf x (mem_erase.mp hx).2) g hg (outside x hx))
      (mem_insert_of_mem ho)
      (fun x hx => fun hx' => (mem_insert.mp hx').elim (mem_erase.mp hx).1
        (hd x (mem_erase.mp hx).2)) (extend G o w hR ha t)
    have hno := ih (U.erase v) (erase_ssubset hv) (fun A => w A * (1 - g A)) R
      (fun A => mul_nonneg (hw A) (hg' A))
      (fun x hx => restrict_floor G p w (hf x (mem_erase.mp hx).2) (fun A => 1 - g A)
        hg' (fun A B hab => congrArg (1 - ·) (outside x hx A B hab)))
      ho (fun x hx => hd x (mem_erase.mp hx).2)
      (fun A hA => hR A (left_ne_zero_of_mul hA))
    exact combine G p o w hv hr g ht hyes.some hno.some

end OneAttempt

open OneAttempt in
/-- The occupied sites stay inside the prescribed positive-parameter region,
with the deterministic root added. -/
theorem rootedSites_support {X : V → Bool} (h : (rootedSites p o).prob X ≠ 0) :
    X o = true ∧ ∀ v, X v = true → v = o ∨ 0 < (p v).val := by
  rw [rootedSites, Weight.product_prob] at h
  constructor
  · by_contra hn
    apply h
    apply prod_eq_zero (mem_univ o)
    simp [bernoulli_prob, hn]
  · intro v hv
    by_cases hvo : v = o
    · exact .inl hvo
    right
    rcases (p v).property.1.eq_or_lt with hz|hp
    · exfalso
      apply h
      apply prod_eq_zero (mem_univ v)
      simp [bernoulli_prob, hvo, hv, ← hz]
    exact hp

open OneAttempt in
/-- Finite one-attempt exploration. The root is already occupied, so the
floor is only required at other vertices. -/
theorem oneAttempt_of_ne (hw : ∀ A, 0 ≤ w A)
    (hf : ∀ v, v ≠ o → G.FloorAt p w v) : Nonempty (G.OneAttemptCoupling p o w) := by
  have h : completion p (univ.erase o) {o} = rootedSites p o := by
    unfold completion rootedSites
    congr 1
    funext i
    by_cases hi : i = o <;> simp [conditional, hi]
  unfold OneAttemptCoupling
  rw [← h]
  refine explore G p o w _ _ hw (fun v hv => hf v (mem_erase.mp hv).1)
    (mem_singleton_self o) (fun v hv => ?_) ?_
  · exact fun h' => (mem_erase.mp hv).1 (mem_singleton.mp h')
  · intro A _ B _ x hx
    rw [mem_singleton.mp hx]
    rfl

/-- Set the parameter to zero off a prescribed exploration region.
No opening bound is needed at the excluded sites. -/
theorem oneAttempt_of_pos (hw : ∀ A, 0 ≤ w A)
    (hf : ∀ v, v ≠ o → 0 < (p v).val → G.FloorAt p w v) :
    Nonempty (G.OneAttemptCoupling p o w) := by
  apply G.oneAttempt_of_ne p o w hw
  intro v hv
  rcases (p v).property.1.eq_or_lt with hz|hp
  · exact G.floorAt_zero p w hw hz.symm
  exact hf v hv hp

/-- An independent, rooted site field dominated in root connectivity by
the given physical law. No independence of the physical edges is required. -/
theorem oneAttempt (hw : ∀ A, 0 ≤ w A) (hf : G.OffStarFloor p w) :
    Nonempty (G.OneAttemptCoupling p o w) :=
  G.oneAttempt_of_ne p o w hw (fun v _ => hf v)

variable {G o w}

theorem ClusterCoupling.linked {μ : Weight (V → Bool)} (c : G.ClusterCoupling o w μ)
    {A X} (h : c.mass A X ≠ 0) {x} (hx : G.Linked (G.siteEdges X) o x) :
    G.Linked A o x :=
  G.linked_mono _ inter_subset_left (c.contained A X h x hx)

/-- Test a coupling against an increasing function of the root cluster.
The physical law need not be normalized. -/
theorem ClusterCoupling.compare {μ : Weight (V → Bool)} (c : G.ClusterCoupling o w μ)
    (f : Set V → ℝ) (hf : Monotone f) :
    (∑ A, w A) * μ.expect (fun X => f {x | G.Linked (G.siteEdges X) o x}) ≤
      ∑ A, w A * f {x | G.Linked A o x} := by
  rw [Weight.expect_prob, mul_sum]
  simp only [← mul_assoc, ← c.sites, sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro A _
  rw [← c.physical A, sum_mul]
  apply sum_le_sum
  intro X _
  by_cases hc : c.mass A X = 0
  · simp [hc]
  exact mul_le_mul_of_nonneg_left
    (hf (fun _ hx => c.linked hc hx)) (c.nonneg A X)

variable (G o w)

theorem oneAttempt_compare (hw : ∀ A, 0 ≤ w A) (hf : G.OffStarFloor p w)
    (f : Set V → ℝ) (hm : Monotone f) :
    (∑ A, w A) * (rootedSites p o).expect (fun X => f {x | G.Linked (G.siteEdges X) o x}) ≤
      ∑ A, w A * f {x | G.Linked A o x} :=
  (G.oneAttempt p o w hw hf).some.compare f hm

end StatMech.Network
