module

public import StatMech.Potts.DyadicFlood
import StatMech.Potts.FloodCylinders

/-!
# A close pair decouples from distant sites

If the exterior of a cut wires its interface, the connection of two sites inside
depends only on the interior bonds, and that of two sites outside only on the
exterior bonds. A wired record joined with an exterior connection is therefore
again a wired record. Two nested circuits then bound the probability of a matching
between a close pair and two distant sites by the product of the two pair probabilities.
The factor lost is the product of the two circuit probabilities.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace StatMech.Network.WiredCut
open Reveal

variable {V E : Type*} {G : Network V E} {C D : G.WiredCut} {A B : Finset E} {x y : V}
  {H K : Finset E → Prop}

private theorem anchor_block (A : Finset E) {z : V}
    (hz : G.Linked (B \ C.edges) z C.anchor) :
    G.block (C.splice A B) z = G.block (C.splice A B) C.anchor :=
  G.linked_mono _ subset_union_right hz

/-- Reroute every exterior excursion of a path through the new wiring. -/
private theorem linked_inside (hw : C.Wired B) (hx : x ∈ C.inside) (hy : y ∈ C.inside)
    (h : G.Linked A x y) : G.Linked (C.splice A B) x y := by
  let f := G.block (C.splice A B)
  have hc : G.Compatible A (fun z ↦ if z ∈ C.inside then f z else f C.anchor) := by
    intro e he
    by_cases hi : e ∈ C.edges
    · have match_at (z : V) (hz : z ∉ C.inside → G.Linked (B \ C.edges) z C.anchor) :
          (if z ∈ C.inside then f z else f C.anchor) = f z :=
        ite_eq_left_iff.mpr fun hn ↦ (anchor_block A (hz hn)).symm
      simpa only [match_at _ (hw e hi).1, match_at _ (hw e hi).2] using
        show f (G.src e) = f (G.dst e) from
          G.edge_linked (C.splice A B) (mem_union_left _ (mem_inter.mpr ⟨he, hi⟩))
    simp only [ite_eq_right (C.exterior e hi).1, ite_eq_right (C.exterior e hi).2]
  have hf := G.eq_of_compatible A hc h
  rwa [ite_eq_left hx, ite_eq_left hy] at hf

/-- Every interior excursion of a path starts and ends on the wired interface. -/
private theorem linked_outside (hw : C.Wired B) (hx : x ∉ C.inside) (hy : y ∉ C.inside)
    (h : G.Linked B x y) : G.Linked (C.splice A B) x y := by
  let f := G.block (C.splice A B)
  have hc : G.Compatible B (fun z ↦ if z ∈ C.inside then f C.anchor else f z) := by
    intro e he
    by_cases hi : e ∈ C.edges
    · have match_at (z : V) (hz : z ∉ C.inside → G.Linked (B \ C.edges) z C.anchor) :
          (if z ∈ C.inside then f C.anchor else f z) = f C.anchor :=
        ite_eq_left_iff.mpr fun hn ↦ anchor_block A (hz hn)
      simp only [match_at _ (hw e hi).1, match_at _ (hw e hi).2]
    simpa only [ite_eq_right (C.exterior e hi).1, ite_eq_right (C.exterior e hi).2] using
      show f (G.src e) = f (G.dst e) from
        G.edge_linked (C.splice A B) (mem_union_right _ (mem_sdiff.mpr ⟨he, hi⟩))
  have hf := G.eq_of_compatible B hc h
  rwa [ite_eq_right hx, ite_eq_right hy] at hf

theorem linked_splice_inside (ha : C.Wired A) (hb : C.Wired B) (hx : x ∈ C.inside)
    (hy : y ∈ C.inside) : G.Linked (C.splice A B) x y ↔ G.Linked A x y := by
  refine ⟨fun h ↦ ?_, linked_inside hb hx hy⟩
  have hs := linked_inside (B := C.splice A A) ((C.wired_splice A A).mpr ha) hx hy h
  rwa [splice_splice, splice_self] at hs

theorem linked_splice_outside (hb : C.Wired B) (hx : x ∉ C.inside) (hy : y ∉ C.inside) :
    G.Linked (C.splice A B) x y ↔ G.Linked B x y := by
  refine ⟨fun h ↦ ?_, linked_outside hb hx hy⟩
  have hs := linked_outside (A := C.splice B B) ((C.wired_splice A B).mpr hb) hx hy h
  rwa [splice_splice, splice_self] at hs

/-- An exterior connection can be added to a wired record. -/
theorem WiredRecord.and_linked (h : C.WiredRecord H) (hx : x ∉ C.inside) (hy : y ∉ C.inside) :
    C.WiredRecord (fun A ↦ H A ∧ G.Linked A x y) := by
  rintro A ⟨ha, hl⟩
  obtain ⟨hw, hs⟩ := h A ha
  exact ⟨hw, fun B ↦ ⟨hs B, linked_outside hw hx hy hl⟩⟩

variable [Fintype V] [Fintype E] {v : E → ℝ} {hv : ∀ e, 0 ≤ v e} {q : ℝ} {hq : 0 < q}

private theorem condition_congr {μ : Weight (Finset E)} {P Q : Finset E → Prop}
    (hH : 0 < event μ H) (h : ∀ A, H A → (P A ↔ Q A)) :
    event (condition μ H hH) P = event (condition μ H hH) Q := by
  rw [condition_event, condition_event]
  refine congrArg (fun R ↦ event μ R / event μ H) (funext fun A ↦ propext ?_)
  exact and_congr_right (h A)

/-- The probability of an interior connection is the same for all wired records. -/
theorem WiredRecord.linked_eq (h : C.WiredRecord H) (k : C.WiredRecord K)
    (hx : x ∈ C.inside) (hy : y ∈ C.inside)
    (hH : 0 < event (G.fk v hv q hq) H) (hK : 0 < event (G.fk v hv q hq) K) :
    event (condition (G.fk v hv q hq) H hH) (fun A ↦ G.Linked A x y) =
      event (condition (G.fk v hv q hq) K hK) (fun A ↦ G.Linked A x y) := by
  -- Open all exterior bonds to obtain a local test.
  let P (A : Finset E) := G.Linked (C.splice A univ) x y
  have hp : C.LocalTest P := by
    intro A
    have hs : C.splice (A ∩ C.edges) univ = C.splice A univ := by
      ext e
      simp [splice]
    simp only [P, hs]
  have agree {L : Finset E → Prop} (l : C.WiredRecord L) (A : Finset E) (ha : L A) :
      G.Linked A x y ↔ P A := by
    have hw := (l A ha).1
    exact (linked_splice_inside hw
      (wired_of_exterior_subset hw fun e _ _ ↦ mem_univ e) hx hy).symm
  rw [condition_congr hH (agree h), condition_congr hK (agree k)]
  exact wired_record_response_eq hp h k hH hK

/-- A cut with fewer interior bonds gives a larger probability to an interior connection.
Compare the two laws with all exterior bonds open. -/
theorem WiredRecord.linked_le (h : C.WiredRecord H) (k : D.WiredRecord K)
    (hv : ∀ e, 0 < v e) (hq : 1 ≤ q) (hs : D.edges ⊆ C.edges)
    (hx : x ∈ C.inside) (hy : y ∈ C.inside) (hx' : x ∈ D.inside) (hy' : y ∈ D.inside)
    (hH : 0 < event (G.fk v (fun e ↦ (hv e).le) q (zero_lt_one.trans_le hq)) H)
    (hK : 0 < event (G.fk v (fun e ↦ (hv e).le) q (zero_lt_one.trans_le hq)) K) :
    event (condition _ H hH) (fun A ↦ G.Linked A x y) ≤
      event (condition _ K hK) (fun A ↦ G.Linked A x y) := by
  let μ := G.fk v (fun e ↦ (hv e).le) q (zero_lt_one.trans_le hq)
  have pos (F : Finset E) : 0 < event μ (openEdges F) := by
    rw [event_sum]
    refine sum_pos' (fun A _ ↦ ?_) ⟨F, mem_univ _, ?_⟩
    · split
      · exact Weight.prob_nonneg _ _
      exact le_rfl
    rw [ite_eq_left (show openEdges F F from Finset.Subset.refl _), Weight.prob]
    exact mul_pos (inv_pos.mpr μ.total_pos)
      (mul_pos (prod_pos fun e _ ↦ hv e) (pow_pos (zero_lt_one.trans_le hq) _))
  have wired {F : G.WiredCut} {L : Finset E → Prop} (l : F.WiredRecord L)
      (hl : 0 < event μ L) : F.WiredRecord (openEdges (univ \ F.edges)) := by
    have he : ∃ A, L A := by
      by_contra! hn
      simp [event_sum, hn] at hl
    obtain ⟨A, ha⟩ := he
    exact allOpen_record (l A ha).1
  rw [h.linked_eq (wired h hH) hx hy hH (pos _), k.linked_eq (wired k hK) hx' hy' hK (pos _)]
  have ho : OrderedHistories (openEdges (univ \ C.edges)) (openEdges (univ \ D.edges)) := by
    intro A B ha hb
    refine ⟨fun e he ↦ mem_inter.mpr ⟨ha he, hb ?_⟩, fun e he ↦ mem_union_right _ (hb he)⟩
    exact sdiff_subset_sdiff (Finset.Subset.refl _) hs he
  have hl : Holley μ μ := G.fkMass_fkg (fun e ↦ (hv e).le) hq
  exact (hl.under ho (pos _) (pos _)).event_le fun A _ hab ↦ G.linked_mono A hab

end StatMech.Network.WiredCut

namespace StatMech.Reveal

variable {E : Type*} [Fintype E] {μ : Weight (Finset E)} {P Q H : Finset E → Prop} {b c : ℝ}

theorem PairDecoupling.event_le (h : ∀ A, P A → Q A) : event μ P ≤ event μ Q := by
  apply μ.expect_mono
  intro A
  by_cases ha : P A
  · simp [ha, h A ha]
  simp only [ite_eq_right ha]
  split <;> norm_num

namespace Tree

private theorem success_le_from (T : Tree E) (hc : 0 ≤ c)
    (h : ∀ K, T.GoodFrom H K → b * joint μ K P ≤ c * joint μ K Q) :
    b * joint μ H (fun A ↦ P A ∧ T.success A) ≤ c * joint μ H Q := by
  induction T generalizing H with
  | stop flag =>
    cases flag
    · have hz : joint μ H (fun A ↦ P A ∧ (stop false).success A) = 0 := by
        simp [joint, event_sum, success]
      rw [hz, mul_zero]
      exact mul_nonneg hc (event_nonneg μ _)
    simpa only [success, and_true] using h H ⟨rfl, rfl⟩
  | test e l r il ir =>
    have hs : joint μ H (fun A ↦ P A ∧ (test e l r).success A) =
        joint μ (fun A ↦ H A ∧ e ∉ A) (fun A ↦ P A ∧ l.success A) +
        joint μ (fun A ↦ H A ∧ e ∈ A) (fun A ↦ P A ∧ r.success A) := by
      unfold joint
      rw [event_sum, event_sum, event_sum, ← sum_add_distrib]
      refine sum_congr rfl fun A _ ↦ ?_
      by_cases he : e ∈ A <;> simp [success, he]
    rw [hs, mul_add, split_joint μ H Q e, mul_add]
    exact add_le_add (il fun K hk ↦ h K (.inl hk)) (ir fun K hk ↦ h K (.inr hk))

/-- Sum an upper bound over the successful leaves of a finite decision tree. -/
theorem success_le (T : Tree E) (hc : 0 ≤ c)
    (h : ∀ H, T.Good H → b * joint μ H P ≤ c * joint μ H Q) :
    b * event μ (fun A ↦ P A ∧ T.success A) ≤ c * event μ Q := by
  simpa only [joint, true_and] using T.success_le_from (H := fun _ ↦ True) hc h

end Tree
end StatMech.Reveal

namespace StatMech.ThreeState.SquareBox.Increasing
open DualFlood Network Reveal

variable {m r s : ℕ} {u v R S : ℝ} {x y z w : Vertex m}

/-- Each successful record of the square exploration wires its own cut. -/
theorem squareFlood_record (hv : 0 < v) (hR : 0 < R) (hr : 2 * (r : ℝ)^2 ≤ R^2)
    {H : Finset (Edge m) → Prop} (hg : (squareFlood v r m).Good H) :
    ∃ C : (net m).WiredCut, disc v m ⊆ C.inside ∧ C.inside ⊆ disc R m ∧
      Disjoint C.edges (beyond R m) ∧ C.WiredRecord H := by
  obtain ⟨L, hd, hh⟩ := good_splice (dualNet m) (exteriorSeeds r m)
    (protectedFaces v m) (G := net m) hg
  have geom := squareFlood_geometry hv hR hr L hd
  refine ⟨floodCut (faceAt m (0, 0)) (reach (dualNet m) (exteriorSeeds r m) L),
    geom.1, geom.2.1, geom.2.2.2.2, ?_⟩
  intro A ha
  obtain ⟨hm, hx⟩ := hh _ geom.2.2.1 A ha
  exact ⟨WiredCut.wired_of_exterior_subset geom.2.2.2.1 (fun _ h _ ↦ hm h), hx⟩

/-- Some perfect matching of the four sites is realized by open connections. -/
def Matched (x y z w : Vertex m) (A : Finset (Edge m)) : Prop :=
  ((net m).Linked A x y ∧ (net m).Linked A z w) ∨
    ((net m).Linked A x z ∧ (net m).Linked A y w) ∨
    ((net m).Linked A x w ∧ (net m).Linked A y z)

theorem matched_mono (x y z w : Vertex m) : Monotone (Matched x y z w) := by
  intro A B hab
  have h {a b : Vertex m} := (net m).linked_mono (x := a) (y := b) A hab
  exact Or.imp (And.imp h h) (Or.imp (And.imp h h) (And.imp h h))

/-- A wired cut between the two pairs turns every matching into the one with no crossing. -/
theorem Matched.separated {A : Finset (Edge m)} {C : (net m).WiredCut} (hw : C.Wired A)
    (hx : x ∈ C.inside) (hy : y ∈ C.inside) (hz : z ∉ C.inside) (ht : w ∉ C.inside)
    (h : Matched x y z w A) : (net m).Linked A x y ∧ (net m).Linked A z w := by
  have link {a b c d : Vertex m} (ha : a ∈ C.inside) (hb : b ∈ C.inside) (hc : c ∉ C.inside)
      (hd : d ∉ C.inside) (hac : (net m).Linked A a c) (hbd : (net m).Linked A b d) :
      (net m).Linked A a b ∧ (net m).Linked A c d := by
    have h₁ := hw.crossing_anchor ha hc hac
    have h₂ := hw.crossing_anchor hb hd hbd
    exact ⟨Eq.trans h₁ (Eq.symm h₂),
      Eq.trans (Eq.symm hac) (Eq.trans h₁ (Eq.trans (Eq.symm h₂) hbd))⟩
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact link hx hy hz ht h₁ h₂
  exact (link hx hy ht hz h₁ h₂).imp_right Eq.symm

/-- One successful record of the outer exploration, summed over the inner exploration.
The outer record can include the exterior connection. -/
private theorem record_le (hu : 0 < u) (hR : 0 < R) (hr : 2 * (r : ℝ)^2 ≤ R^2)
    (hx : x ∈ disc u m) (hy : y ∈ disc u m) {C : (net m).WiredCut} (hC : disc R m ⊆ C.inside)
    (hz : z ∉ C.inside) (hw : w ∉ C.inside) (huR : u ≤ R)
    {H : Finset (Edge m) → Prop} (h : C.WiredRecord H) :
    event (squareFK m) (squareFlood u r m).success *
        joint (squareFK m) H (fun A ↦ (net m).Linked A x y ∧ (net m).Linked A z w) ≤
      event (squareFK m) (fun A ↦ (net m).Linked A x y) *
        joint (squareFK m) H (fun A ↦ (net m).Linked A z w) := by
  let K := fun A ↦ H A ∧ (net m).Linked A z w
  have hk : C.WiredRecord K := h.and_linked hz hw
  have he : joint (squareFK m) H (fun A ↦ (net m).Linked A x y ∧ (net m).Linked A z w) =
      event (squareFK m) (fun A ↦ K A ∧ (net m).Linked A x y) :=
    congrArg (event (squareFK m)) (funext fun A ↦ propext (by simp only [K]; tauto))
  rw [he]
  change _ ≤ _ * event (squareFK m) K
  rcases (event_nonneg (squareFK m) K).eq_or_lt with hn | hK
  · rw [show event (squareFK m) (fun A ↦ K A ∧ (net m).Linked A x y) = 0 from
      joint_zero _ hn.symm _, ← hn, mul_zero, mul_zero]
  have hin {t : Vertex m} (ht : t ∈ disc u m) : t ∈ C.inside := hC (lt_of_lt_of_le ht huR)
  have hsum := (squareFlood u r m).stopped_event (μ := squareFK m)
    (P := fun A ↦ (net m).Linked A x y)
    (c := event (condition (squareFK m) K hK) (fun A ↦ (net m).Linked A x y)) ?_
  · rw [condition_event, div_mul_eq_mul_div, div_le_iff₀ hK] at hsum
    rwa [mul_comm]
  intro L good hL
  obtain ⟨D, hD, _, hd, hl⟩ := squareFlood_record hu hR hr good
  refine hk.linked_le hl (fun _ ↦ Real.sqrt_pos.mpr (by norm_num)) (by norm_num) ?_
    (hin hx) (hin hy) (hD hx) (hD hy) hK hL
  intro e he
  by_contra hn
  refine Finset.disjoint_left.mp hd he (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
  · exact fun hs ↦ (C.exterior e hn).1 (hC hs)
  exact fun ht ↦ (C.exterior e hn).2 (hC ht)

/-- Two nested circuits between a close pair and two distant sites cost only their
own probabilities. The inner circuit compares interiors. The outer one separates. -/
theorem matched_le (hu : 0 < u) (huR : u ≤ R) (hr : 2 * (r : ℝ)^2 ≤ R^2)
    (hS : 0 < S) (hs : 2 * (s : ℝ)^2 ≤ S^2)
    (hx : x ∈ disc u m) (hy : y ∈ disc u m) (hz : z ∉ disc S m) (hw : w ∉ disc S m) :
    event (squareFK m) (squareFlood u r m).success *
        (event (squareFK m) (squareFlood R s m).success *
          event (squareFK m) (Matched x y z w)) ≤
      event (squareFK m) (fun A ↦ (net m).Linked A x y) *
        event (squareFK m) (fun A ↦ (net m).Linked A z w) := by
  have hR := hu.trans_le huR
  have hin {t : Vertex m} (ht : t ∈ disc u m) : t ∈ disc R m := lt_of_lt_of_le ht huR
  have hl : LatticeLaw (squareFK m) := by
    have h : Holley (squareFK m) (squareFK m) :=
      (net m).fkMass_fkg (fun _ ↦ Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)
    have hf : @Holley (Edge m) (fun _ _ ↦ Classical.propDecidable _) _
        (squareFK m) (squareFK m) := by convert! h using 1
    exact hf
  have hsplit : event (squareFK m) (squareFlood R s m).success *
      event (squareFK m) (Matched x y z w) ≤
        event (squareFK m) (fun A ↦ ((net m).Linked A x y ∧ (net m).Linked A z w) ∧
          (squareFlood R s m).success A) := by
    rw [mul_comm]
    refine (sub_nonneg.mp (hl.cov_nonneg (matched_mono x y z w) (success_mono _ _ _))).trans ?_
    refine PairDecoupling.event_le fun A ⟨ha, hc⟩ ↦ ⟨?_, hc⟩
    obtain ⟨C, hi, ho, hC⟩ := squareFlood_cut hR hS hs hc
    exact ha.separated hC (hi (hin hx)) (hi (hin hy)) (fun h ↦ hz (ho h)) (fun h ↦ hw (ho h))
  refine (mul_le_mul_of_nonneg_left hsplit (event_nonneg _ _)).trans ?_
  apply (squareFlood R s m).success_le (event_nonneg _ _)
  intro H good
  obtain ⟨C, hi, ho, _, hC⟩ := squareFlood_record hR hS hs good
  exact record_le hu hR hr hx hy hi (fun h ↦ hz (ho h)) (fun h ↦ hw (ho h)) huR hC

/-- With `j` dyadic shells for each circuit the loss tends to zero as `j` grows,
uniformly in the scale and in the box. -/
theorem FreeRings.matched_le {δ : ℝ} {N n j : ℕ} (h : FreeRings δ N m) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hn : N ≤ n) (hpos : 0 < n) (hm : 4^(j+1) * n ≤ m)
    (hx : x ∈ disc n m) (hy : y ∈ disc n m)
    (hz : z ∉ disc ((4^(j+1) * n : ℕ) : ℝ) m) (hw : w ∉ disc ((4^(j+1) * n : ℕ) : ℝ) m) :
    (1 - (1 - δ)^j)^2 * event (squareFK m) (Matched x y z w) ≤
      event (squareFK m) (fun A ↦ (net m).Linked A x y) *
        event (squareFK m) (fun A ↦ (net m).Linked A z w) := by
  let k := 2 * (2^j * n)
  have hk : 2 * (2^j * k) = 4^(j+1) * n := by
    simp only [k, pow_succ, show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    ring
  have hj : 1 ≤ 2^j := Nat.one_le_two_pow
  have hnk : n ≤ k := by simp only [k]; nlinarith
  have hkm : 2^j * k ≤ m := by omega
  have hsq (t : ℕ) : 2 * (t : ℝ)^2 ≤ ((2 * t : ℕ) : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg (t : ℝ)]
  have h₁ := h.failure (k := j) le_rfl hn (by simp only [k] at hnk hkm ⊢; nlinarith)
  have h₂ := h.failure (k := j) le_rfl (hn.trans hnk) hkm
  rw [Tree.failureProbability_eq] at h₁ h₂
  have h₀ : 0 ≤ 1 - (1 - δ)^j :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hd1) (by linarith))
  have hb := Increasing.matched_le (R := (k : ℝ)) (S := ((4^(j+1) * n : ℕ) : ℝ))
    (r := 2^j * n) (s := 2^j * k) (by exact_mod_cast hpos) (by exact_mod_cast hnk)
    (hsq _) (by positivity) (hk ▸ hsq _) hx hy hz hw
  refine le_trans ?_ hb
  rw [sq, mul_assoc]
  have hM := event_nonneg (squareFK m) (Matched x y z w)
  exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hM)
    (mul_nonneg h₀ hM) (event_nonneg _ _)

end StatMech.ThreeState.SquareBox.Increasing
