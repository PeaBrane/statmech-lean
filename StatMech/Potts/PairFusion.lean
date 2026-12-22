module

public import StatMech.Potts.PairFusion.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exchanging inner and distant sets of linked sites

Take two sets of sites near the origin and two sets far away. The product of the
probabilities that each inner set is linked to its distant set is almost unchanged when
the two distant sets are exchanged. The error tends to zero with the number of dyadic
shells between the scales, uniformly in the scale and in the box.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Network Reveal

namespace PairFusion

variable {m r n N : ℕ} {u v R a η δ : ℝ} {S S' T T' : Set (Vertex m)} {A : Finset (Edge m)}
  {X X' : Finset (Edge m) → Prop}

theorem failure_covers (B : Band m v) (hu : u ≤ v)
    (ht : ∀ t ∈ T, t ∉ disc (4*v) m) (hX : Monotone X)
    (cx : B.Comparison a (joinedBands u v m) X)
    (cy : B.Comparison a (joinedBands u v m) ((cross u v).atBox m))
    {N U : Finset (Edge m)} (hn : ∀ e ∉ N, e ∈ beyond (4*v) m) :
    (reference B hX ((cross u v).mono m) cx cy).Covers
      (fun A ↦ (target u T A ∧ Answers N U A) ∧ X A) (fun A ↦ target u T A ∧ Answers N U A) := by
  have hv := B.pos
  have hJ (A : Finset (Edge m)) : Answers N U (A ∩ beyond (4*v) m) ↔ Answers N U A := by
    refine forall_congr' fun e ↦ forall_congr' fun he ↦ ?_
    simp [hn e he]
  refine ⟨_, (outerTarget_part v T).with_far B.nested (Answers N U), ?_, ?_⟩
  · rintro A ⟨⟨h, ha⟩, hx⟩
    exact ⟨⟨target_outer (by linarith)
      (fun t hn h ↦ ht t hn (lt_of_lt_of_le h (show 2*v ≤ 4*v by linarith))) h,
      (hJ A).mpr ha⟩, hx⟩
  rintro A ⟨ho, ha⟩ hg
  exact ⟨target_of_joined hu ht hg.2 hg.1 ho, (hJ A).mp ha⟩

theorem root_covers (B : Band m v) (hu : u ≤ v) (hT : T.Nonempty)
    (ht : ∀ t ∈ T, t ∉ disc (4*v) m) (hX : Monotone X)
    (hXY : ∀ A, X A → (cross u v).atBox m A)
    (cx : B.Comparison a (joinedBands u v m) X)
    (cy : B.Comparison a (joinedBands u v m) ((cross u v).atBox m)) :
    (reference B ((cross u v).mono m) hX cy cx).Covers
      (target u T) (fun A ↦ target u T A ∧ X A) := by
  have hv := B.pos
  have near {w : ℝ} (hw : w ≤ 4*v) : ∀ t ∈ T, t ∉ disc w m :=
    fun t hn h ↦ ht t hn (lt_of_lt_of_le h hw)
  refine ⟨_, outerTarget_part v T, ?_, ?_⟩
  · exact fun A h ↦ ⟨target_outer (by linarith) (near (by linarith)) h,
      target_cross hu hT (near (by linarith)) h⟩
  exact fun A ho hg ↦ ⟨target_of_joined hu ht hg.2 (hXY A hg.1) ho, hg.1⟩

theorem target_pos (hu : 0 < u) (T : Set (Vertex m)) :
    0 < event (squareFK m) (target u T) := by
  refine (Band.open_pos (univ : Finset (Edge m))).trans_le (PairDecoupling.event_le fun A ha ↦ ?_)
  refine target_mono u T ha ⟨armOrigin m, ?_, fun t _ ↦ connected _ _⟩
  simpa [disc, armOrigin, SpinExhaustion.squarePoint] using hu

/-- The conditional probabilities of one inner test, given two different distant
targets, agree up to a small relative error. -/
theorem response_close (B : Band m v) (hu : 0 < u) (huv : u ≤ v) (hR : 4*v ≤ R)
    (hr : 2 * (r : ℝ)^2 ≤ R^2) (hT : T.Nonempty) (hT' : T'.Nonempty)
    (ht : ∀ t ∈ T, t ∉ disc R m) (ht' : ∀ t ∈ T', t ∉ disc R m) (ha : 0 ≤ a)
    (hX : Monotone X) (hl : ∀ C : (net m).WiredCut, disc v m ⊆ C.inside → C.LocalTest X)
    (hXY : ∀ A, X A → (cross u v).atBox m A)
    (cx : B.Comparison a (joinedBands u v m) X)
    (cy : B.Comparison a (joinedBands u v m) ((cross u v).atBox m))
    (hf : (squareFlood (4*v) r m).failureProbability (squareFK m) ≤ η) :
    |event (squareFK m) (fun A ↦ target u T A ∧ X A) / event (squareFK m) (target u T) -
        event (squareFK m) (fun A ↦ target u T' A ∧ X A) / event (squareFK m) (target u T')| ≤
      η * a^2 *
        (event (squareFK m) (fun A ↦ target u T' A ∧ X A) / event (squareFK m) (target u T')) := by
  let x := event B.low (fun A ↦ X A ∧ joinedBands u v m A)
  let y := event B.low (fun A ↦ (cross u v).atBox m A ∧ joinedBands u v m A)
  have hx : 0 < x := cx.1
  have hy : 0 < y := cy.1
  have hb : 0 ≤ a * x / y := by positivity
  have hd : 0 ≤ a * y / x := by positivity
  have far {T : Set (Vertex m)} (h : ∀ t ∈ T, t ∉ disc R m) : ∀ t ∈ T, t ∉ disc (4*v) m :=
    fun t hn h' ↦ h t hn (lt_of_lt_of_le h' hR)
  have holley : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have hw : @Holley (Edge m) (fun _ _ ↦ Classical.propDecidable _) _
      (squareFK m) (squareFK m) := by convert! holley using 1
  have hp := target_pos hu T
  have hp' := target_pos hu T'
  have l := leaves huv B.pos hR hr hT ht hl (reference B hX ((cross u v).mono m) cx cy) hb
    (failure_covers B huv (far ht) hX cx cy)
  have l' := leaves huv B.pos hR hr hT' ht' hl (reference B hX ((cross u v).mono m) cx cy) hb
    (failure_covers B huv (far ht') hX cx cy)
  have hc := Reveal.Tree.arm_response_bound hw hw (target_mono u T) (target_mono u T') hp hp' l l'
  rw [condition_event, condition_event, sub_zero] at hc
  have hroot := (root_covers B huv hT' (far ht') hX hXY cx cy).root_response holley hd hp'
  have hn := event_nonneg (squareFK m) (fun A ↦ ¬ (squareFlood (4*v) r m).success A)
  refine hc.trans ?_
  calc
    _ ≤ η * (a * x / y) := mul_le_mul_of_nonneg_right hf hb
    _ ≤ η * (a * x / y) * (a * y / x * (event (squareFK m) (fun A ↦ target u T' A ∧ X A) /
        event (squareFK m) (target u T'))) :=
      le_mul_of_one_le_right (mul_nonneg (hn.trans hf) hb) hroot
    _ = _ := by field_simp

/-- Exchange the distant targets of two inner tests. -/
private theorem exchange_bound {p p' q q' h h' ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 < h)
    (hh' : 0 < h') (hx : |p / h - p' / h'| ≤ ε * (p' / h'))
    (hy : |q / h - q' / h'| ≤ ε * (q' / h')) :
    (1 - ε) * (p * q') ≤ (1 + ε) * (p' * q) := by
  have h₁ : p / h ≤ (1 + ε) * (p' / h') := by linarith [(abs_le.mp hx).2]
  have h₂ : (1 - ε) * (q' / h') ≤ q / h := by linarith [(abs_le.mp hy).1]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (div_nonneg hp hh.le)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (div_nonneg hq hh.le)
  have h₅ := mul_le_mul_of_nonneg_right (h₃.trans h₄) (mul_pos hh hh').le
  have e₁ : p / h * ((1 - ε) * (q' / h')) * (h * h') = (1 - ε) * (p * q') := by field_simp
  have e₂ : (1 + ε) * (p' / h') * (q / h) * (h * h') = (1 + ε) * (p' * q) := by field_simp
  rwa [e₁, e₂] at h₅

/-- All sites of the first set are linked to all sites of the second. -/
def links (S T : Set (Vertex m)) (A : Finset (Edge m)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, (net m).Linked A s t

theorem links_split (hS : S.Nonempty) (hs : S ⊆ disc u m) (hT : T.Nonempty)
    (ht : ∀ t ∈ T, t ∉ disc v m) (h : links S T A) : target u T A ∧ exits v S A := by
  obtain ⟨s, hn⟩ := hS
  obtain ⟨t, hn'⟩ := hT
  exact ⟨⟨s, hs hn, h s hn⟩, fun s hn ↦ ⟨t, ht t hn', h s hn t hn'⟩⟩

private theorem latticeLaw (m : ℕ) : LatticeLaw (squareFK m) := by
  have h : Holley (squareFK m) (squareFK m) :=
    (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
  have hf : @Holley (Edge m) (fun _ _ ↦ Classical.propDecidable _) _
      (squareFK m) (squareFK m) := by convert! h using 1
  exact hf

/-- A circuit between the two radii joins the exits to the target. -/
theorem split_links (hu : 0 < u) (huv : u ≤ v) (hr : 2 * (r : ℝ)^2 ≤ v^2)
    (hs : S ⊆ disc u m) (ht : ∀ t ∈ T, t ∉ disc v m) :
    event (squareFK m) (squareFlood u r m).success *
        event (squareFK m) (fun A ↦ target u T A ∧ exits v S A) ≤
      event (squareFK m) (links S T) := by
  have hm : Monotone (fun A ↦ target u T A ∧ exits v S A) :=
    fun _ _ h ha ↦ ⟨target_mono u T h ha.1, exits_mono v S h ha.2⟩
  refine (sub_nonneg.mp ((latticeLaw m).cov_nonneg (success_mono _ _ _) hm)).trans ?_
  refine PairDecoupling.event_le fun A ⟨hc, ⟨x, hx, hl⟩, he⟩ s hn t hn' ↦ ?_
  obtain ⟨C, hi, ho, hw⟩ := squareFlood_cut hu (hu.trans_le huv) hr hc
  obtain ⟨y, hy, hsy⟩ := he s hn
  have h₁ := hw.crossing_anchor (hi (hs hn)) (fun h ↦ hy (ho h)) hsy
  have h₂ := hw.crossing_anchor (hi hx) (fun h ↦ ht t hn' (ho h)) (hl t hn')
  exact Eq.trans h₁ (Eq.trans (Eq.symm h₂) (hl t hn'))

end PairFusion

open PairFusion

/-- The relative cost of comparing the wired and free local laws. -/
def ringCost (δ : ℝ) : ℝ := δ⁻¹ / δ^3

/-- With `j` dyadic shells below and above the local band, exchanging the distant sets
costs an error of order `(1 - δ)^j`. All four sets may contain any number of sites. -/
theorem FreeRings.links_exchange {δ : ℝ} {N n j m : ℕ} (h : FreeRings δ N m) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hn : N ≤ n) (h12 : 12 ≤ n) (hm : 4^(j+2) * n ≤ m)
    {S S' T T' : Set (Vertex m)} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hT : T.Nonempty) (hT' : T'.Nonempty) (hs : S ⊆ disc n m) (hs' : S' ⊆ disc n m)
    (ht : ∀ t ∈ T, t ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m)
    (ht' : ∀ t ∈ T', t ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) :
    (1 - (1-δ)^j * ringCost δ^2) * (1 - (1-δ)^j)^2 *
        (event (squareFK m) (links S T) * event (squareFK m) (links S' T')) ≤
      (1 + (1-δ)^j * ringCost δ^2) *
        (event (squareFK m) (links S T') * event (squareFK m) (links S' T)) := by
  let l := 2 * (2^j * n)
  have hj : 1 ≤ 2^j := Nat.one_le_two_pow
  have hnl : 2 * n ≤ l := by simp only [l]; nlinarith
  have hR : 2 * (2^j * (4 * l)) = 4^(j+2) * n := by
    simp only [l, pow_succ, show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    ring
  have hlm : 2^j * (4*l) ≤ m := by omega
  have hl4 : 4*l ≤ 2^j * (4*l) := Nat.le_mul_of_pos_left _ (by omega)
  have hu : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have huv : (n : ℝ) ≤ l := by exact_mod_cast (show n ≤ l by omega)
  have hv : 0 < (l : ℝ) := hu.trans_le huv
  have hsq (t : ℕ) : 2 * (t : ℝ)^2 ≤ ((2 * t : ℕ) : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg (t : ℝ)]
  have hvR : 4 * (l : ℝ) ≤ ((4^(j+2) * n : ℕ) : ℝ) := by
    rw [← hR]
    exact_mod_cast (show 4*l ≤ 2 * (2^j * (4*l)) by omega)
  let B := Band.of_pos m hv
  have f₁ := h.failure (k := j) (u := (n : ℝ)) (n := n) le_rfl hn (by omega)
  have f₂ := h.failure (k := j) (u := 4 * (l : ℝ)) (n := 4*l) (by push_cast; exact le_rfl)
    (by omega) hlm
  rw [Tree.failureProbability_eq] at f₁
  have near {T : Set (Vertex m)} (ht : ∀ t ∈ T, t ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) :
      ∀ t ∈ T, t ∉ disc (l : ℝ) m :=
    fun t hn h ↦ ht t hn (lt_of_lt_of_le h (show (l : ℝ) ≤ _ by linarith))
  have hc {X : Finset (Edge m) → Prop} (hX : Monotone X)
      (hl : ∀ C : (net m).WiredCut, disc l m ⊆ C.inside → C.LocalTest X) (h1 : X univ) :
      B.Comparison (ringCost δ) (joinedBands n l m) X :=
    laws_compare h B hd hu (by exact_mod_cast (show n ≤ l/2 by omega)) (by omega)
      (by omega) (by omega) hX hl h1
  have cross_univ : (cross (n : ℝ) l).atBox m univ := by
    obtain ⟨t, hn⟩ := hT
    exact target_cross huv ⟨t, hn⟩ (near ht) ⟨armOrigin m, by
      simpa [disc, armOrigin, SpinExhaustion.squarePoint] using hu, fun t _ ↦ connected _ _⟩
  have cy := hc ((cross _ _).mono m) (fun C ↦ cross_local C huv) cross_univ
  have ha : 0 ≤ ringCost δ := by unfold ringCost; positivity
  have close {S : Set (Vertex m)} (hS : S.Nonempty) (hs : S ⊆ disc n m) :=
    response_close (X := exits (l : ℝ) S) B hu huv hvR (hR ▸ hsq _) hT hT' ht ht' ha
      (exits_mono _ S) (exits_local S) (fun _ ↦ exits_cross huv hS hs)
      (hc (exits_mono _ S) (exits_local S) (by
        obtain ⟨t, hn⟩ := hT
        exact fun s _ ↦ ⟨t, near ht t hn, connected _ _⟩)) cy f₂
  let q (S T : Set (Vertex m)) :=
    event (squareFK m) (fun A ↦ target n T A ∧ exits (l : ℝ) S A)
  let p (S T : Set (Vertex m)) := event (squareFK m) (links S T)
  have hq (S T : Set (Vertex m)) : 0 ≤ q S T := event_nonneg _ _
  have hp (S T : Set (Vertex m)) : 0 ≤ p S T := event_nonneg _ _
  have hx : (1 - (1-δ)^j * ringCost δ^2) * (q S T * q S' T') ≤
      (1 + (1-δ)^j * ringCost δ^2) * (q S T' * q S' T) :=
    exchange_bound (hq _ _) (hq _ _) (target_pos hu T) (target_pos hu T')
      (close hS hs) (close hS' hs')
  have low {S T : Set (Vertex m)} (hs : S ⊆ disc n m)
      (ht : ∀ t ∈ T, t ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) :
      (1 - (1-δ)^j) * q S T ≤ p S T :=
    (mul_le_mul_of_nonneg_right (by linarith) (hq S T)).trans
      (split_links hu huv (hsq _) hs (near ht))
  have high {S T : Set (Vertex m)} (hS : S.Nonempty) (hs : S ⊆ disc n m) (hT : T.Nonempty)
      (ht : ∀ t ∈ T, t ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) : p S T ≤ q S T :=
    PairDecoupling.event_le fun _ ↦ links_split hS hs hT (near ht)
  have hη : 0 ≤ (1-δ)^j := pow_nonneg (sub_nonneg.mpr hd1) _
  have hη' : 0 ≤ 1 - (1-δ)^j := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hd1) (by linarith))
  have hε : 0 ≤ (1-δ)^j * ringCost δ^2 := by positivity
  change _ * (p S T * p S' T') ≤ _ * (p S T' * p S' T)
  rcases le_total 0 (1 - (1-δ)^j * ringCost δ^2) with hs₀ | hs₀
  · calc
      _ ≤ (1 - (1-δ)^j * ringCost δ^2) * (1 - (1-δ)^j)^2 * (q S T * q S' T') :=
        mul_le_mul_of_nonneg_left (mul_le_mul (high hS hs hT ht) (high hS' hs' hT' ht')
          (hp _ _) (hq _ _)) (mul_nonneg hs₀ (sq_nonneg _))
      _ = (1 - (1-δ)^j)^2 * ((1 - (1-δ)^j * ringCost δ^2) * (q S T * q S' T')) := by ring
      _ ≤ (1 - (1-δ)^j)^2 * ((1 + (1-δ)^j * ringCost δ^2) * (q S T' * q S' T)) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = (1 + (1-δ)^j * ringCost δ^2) *
          (((1 - (1-δ)^j) * q S T') * ((1 - (1-δ)^j) * q S' T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (low hs ht') (low hs' ht)
          (mul_nonneg hη' (hq _ _)) (hp _ _)) (by linarith)
  refine (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs₀ (sq_nonneg _))
    (mul_nonneg (hp _ _) (hp _ _))).trans ?_
  exact mul_nonneg (by linarith) (mul_nonneg (hp _ _) (hp _ _))

/-- The charged matching of two close sites with two distant sites links all four on a
circuit between the pairs. -/
theorem FreeRings.matching_le {δ : ℝ} {N n j m : ℕ} (h : FreeRings δ N m)
    (hn : N ≤ n) (hpos : 0 < n) (hm : 2 * (2^j * n) ≤ m) {x y z w : Vertex m}
    (hx : x ∈ disc n m) (hy : y ∈ disc n m)
    (hz : z ∉ disc ((2 * (2^j * n) : ℕ) : ℝ) m) (hw : w ∉ disc ((2 * (2^j * n) : ℕ) : ℝ) m) :
    (1 - (1-δ)^j) * event (squareFK m) (fun A ↦
        ((net m).Linked A x z ∧ (net m).Linked A y w) ∨
          ((net m).Linked A x w ∧ (net m).Linked A y z)) ≤
      event (squareFK m) (links {x, y} {z, w}) := by
  let M (A : Finset (Edge m)) := ((net m).Linked A x z ∧ (net m).Linked A y w) ∨
    ((net m).Linked A x w ∧ (net m).Linked A y z)
  have hM : Monotone M := by
    intro A B hab
    have h {a b : Vertex m} := (net m).linked_mono (x := a) (y := b) A hab
    exact Or.imp (And.imp h h) (And.imp h h)
  have hu : 0 < (n : ℝ) := by exact_mod_cast hpos
  have f := h.failure (k := j) (u := (n : ℝ)) (n := n) le_rfl hn (by omega)
  rw [Tree.failureProbability_eq] at f
  refine (mul_le_mul_of_nonneg_right (show 1 - (1-δ)^j ≤
    event (squareFK m) (squareFlood (n : ℝ) (2^j * n) m).success by linarith)
    (event_nonneg _ M)).trans ?_
  refine (sub_nonneg.mp ((latticeLaw m).cov_nonneg (success_mono _ _ _) hM)).trans ?_
  refine PairDecoupling.event_le fun A ⟨hc, ha⟩ ↦ ?_
  have hsq : 2 * ((2^j * n : ℕ) : ℝ)^2 ≤ ((2 * (2^j * n) : ℕ) : ℝ)^2 := by
    rw [Nat.cast_mul 2]
    push_cast
    nlinarith [sq_nonneg ((2 : ℝ)^j * n)]
  obtain ⟨C, hi, ho, hC⟩ := squareFlood_cut hu (by positivity) hsq hc
  have hz' : z ∉ C.inside := fun h ↦ hz (ho h)
  have hw' : w ∉ C.inside := fun h ↦ hw (ho h)
  have link : (net m).Linked A x C.anchor ∧ (net m).Linked A y C.anchor ∧
      (net m).Linked A z C.anchor ∧ (net m).Linked A w C.anchor := by
    rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have a₁ := hC.crossing_anchor (hi hx) hz' h₁
      have a₂ := hC.crossing_anchor (hi hy) hw' h₂
      exact ⟨a₁, a₂, Eq.trans (Eq.symm h₁) a₁, Eq.trans (Eq.symm h₂) a₂⟩
    have a₁ := hC.crossing_anchor (hi hx) hw' h₁
    have a₂ := hC.crossing_anchor (hi hy) hz' h₂
    exact ⟨a₁, a₂, Eq.trans (Eq.symm h₂) a₂, Eq.trans (Eq.symm h₁) a₁⟩
  obtain ⟨lx, ly, lz, lw⟩ := link
  rintro s (rfl | rfl) t (rfl | rfl)
  · exact Eq.trans lx (Eq.symm lz)
  · exact Eq.trans lx (Eq.symm lw)
  · exact Eq.trans ly (Eq.symm lz)
  exact Eq.trans ly (Eq.symm lw)

/-- Lower and upper factors in the exchange of distant spins. Both tend to one. -/
def ringLower (δ : ℝ) (j : ℕ) : ℝ := (1 - (1-δ)^j * ringCost δ^2) * (1 - (1-δ)^j)^3

def ringUpper (δ : ℝ) (j : ℕ) : ℝ := 1 + (1-δ)^j * ringCost δ^2

/-- The product of the neutral four-spin and two-spin events agrees with the product of
two three-spin events up to factors close to one. The sites `a`, `b`, `e` are close to
the origin and `c`, `d`, `f` are distant. -/
theorem FreeRings.pair_exchange {δ : ℝ} {N n j m : ℕ} (h : FreeRings δ N m) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hj : (1-δ)^j * ringCost δ^2 ≤ 1) (hn : N ≤ n) (h12 : 12 ≤ n)
    (hm : 4^(j+2) * n ≤ m) {a b c d e f : Vertex m}
    (ha : a ∈ disc n m) (hb : b ∈ disc n m) (he : e ∈ disc n m)
    (hc : c ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) (hd' : d ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m)
    (hf : f ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) :
    let four := event (squareFK m) (fun A ↦
        ((net m).Linked A a c ∧ (net m).Linked A b d) ∨
          ((net m).Linked A a d ∧ (net m).Linked A b c)) *
      event (squareFK m) (fun A ↦ (net m).Linked A e f)
    let three := event (squareFK m) (fun A ↦ (net m).Linked A a f ∧ (net m).Linked A b f) *
      event (squareFK m) (fun A ↦ (net m).Linked A e c ∧ (net m).Linked A e d)
    ringLower δ j * four ≤ ringUpper δ j * three ∧
      ringLower δ j * three ≤ ringUpper δ j * four := by
  have pairIn : ({a, b} : Set (Vertex m)) ⊆ disc n m := by
    rintro _ (rfl | rfl) <;> assumption
  have oneIn : ({e} : Set (Vertex m)) ⊆ disc n m := by rintro _ rfl; exact he
  have pairOut : ∀ v ∈ ({c, d} : Set (Vertex m)), v ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m := by
    rintro _ (rfl | rfl) <;> assumption
  have oneOut : ∀ v ∈ ({f} : Set (Vertex m)), v ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m := by
    rintro _ rfl; exact hf
  have na : ({a, b} : Set (Vertex m)).Nonempty := ⟨a, Or.inl rfl⟩
  have nc : ({c, d} : Set (Vertex m)).Nonempty := ⟨c, Or.inl rfl⟩
  have ne : ({e} : Set (Vertex m)).Nonempty := ⟨e, rfl⟩
  have nf : ({f} : Set (Vertex m)).Nonempty := ⟨f, rfl⟩
  have ex₁ := h.links_exchange (j := j) hd hd1 hn h12 hm na ne nc nf pairIn oneIn pairOut oneOut
  have ex₂ := h.links_exchange (j := j) hd hd1 hn h12 hm na ne nf nc pairIn oneIn oneOut pairOut
  have shrink : 2 * (2^j * n) ≤ 4^(j+2) * n := by
    have h := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) j)
    rw [show 4^(j+2) * n = 16 * (4^j * n) by ring]
    omega
  have hcast : ((2 * (2^j * n) : ℕ) : ℝ) ≤ ((4^(j+2) * n : ℕ) : ℝ) := by exact_mod_cast shrink
  have wide {v : Vertex m} (hv : v ∉ disc ((4^(j+2) * n : ℕ) : ℝ) m) :
      v ∉ disc ((2 * (2^j * n) : ℕ) : ℝ) m :=
    fun h ↦ hv (lt_of_lt_of_le h hcast)
  have l₁ := h.matching_le (j := j) hn (by omega) (shrink.trans hm) ha hb (wide hc) (wide hd')
  have l₂ : event (squareFK m) (links {a, b} {c, d}) ≤ event (squareFK m) (fun A ↦
      ((net m).Linked A a c ∧ (net m).Linked A b d) ∨
        ((net m).Linked A a d ∧ (net m).Linked A b c)) :=
    PairDecoupling.event_le fun A h ↦
      Or.inl ⟨h _ (Or.inl rfl) _ (Or.inl rfl), h _ (Or.inr rfl) _ (Or.inr rfl)⟩
  have e₂ : links {e} {f} = fun A ↦ (net m).Linked A e f := by
    funext A; simp [links]
  have e₃ : links {a, b} {f} = fun A ↦ (net m).Linked A a f ∧ (net m).Linked A b f := by
    funext A; simp [links]
  have e₄ : links {e} {c, d} = fun A ↦ (net m).Linked A e c ∧ (net m).Linked A e d := by
    funext A; simp [links]
  rw [e₂, e₃, e₄] at ex₁ ex₂
  have hη : 0 ≤ (1-δ)^j := pow_nonneg (sub_nonneg.mpr hd1) _
  have hs := mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg (1 - (1-δ)^j))
  have hε : 0 ≤ (1-δ)^j * ringCost δ^2 := by positivity
  dsimp only
  constructor
  · have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l₁
      (event_nonneg (squareFK m) (fun A ↦ (net m).Linked A e f))) hs
    exact (le_of_eq (by unfold ringLower; ring)).trans (h.trans ex₁)
  refine le_trans ?_ (ex₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right l₂ (event_nonneg _ _)) (by linarith)))
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (event_nonneg _ _) (event_nonneg _ _))
  exact (le_of_eq (by unfold ringLower; ring)).trans
    (mul_le_of_le_one_right hs (sub_le_self 1 hη))

end StatMech.ThreeState.SquareBox.Increasing
