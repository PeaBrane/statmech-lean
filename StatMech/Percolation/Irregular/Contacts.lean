module

public import StatMech.Percolation.Irregular.Pairs
public import StatMech.Percolation.CriticalDensity.ScaleChoice
public import StatMech.Percolation.PowersOfTwo.Separate

/-!
# Contacts between large clusters

A point `y` of an interval is near other large clusters if its cluster is large and many points at a
distance between `a` and `b` to the right of `y` lie in other large clusters (`Near`). There are few
such points, because there are few pairs in different large clusters (`sum_prob_near_le`). An open
edge at such a point is no more likely than the edge itself and such a point next to it
(`near_insert`). So the mean total length of the short open edges at these points is small
(`mean_contact_le`).

Suppose that the short edges of a cluster cover a set of places. At a place where the points a
little to the right belong to other large clusters, the edge ends at such a point (`cover_le`).

These are the contacts in the proof of Proposition 3.1 of Y. R. Pei, *Continuity for one-dimensional
percolation with irregular couplings heavier than the inverse square*,
<https://doi.org/10.5281/zenodo.25610510>. The paper asks for one other cluster with many points.
Here the points may lie in several clusters.
-/

@[expose] public section
noncomputable section
open Classical NNReal Finset
open StatMech.Network (openBonds)
open StatMech.Excess.ScaleChoice (crossing)
namespace StatMech.Excess
namespace Travel
open Hidden (prob prob_mono prob_nonneg prob_le_div rates_nonneg)
open Chain (Apart middle mem_middle sum_apart_le)

variable {N D M m n : ℕ} {K : ℕ → ℝ≥0} {A : Finset (IntervalEdge N)}

/-! ### Points near other large clusters -/

/-- The points at distance at least `a` and less than `b` to the right of `y` that lie in another
cluster with at least `M` points. -/
def other (A : Finset (IntervalEdge N)) (M a b : ℕ) (y : Fin N) : Finset (Fin N) :=
  {z | (y : ℕ) + a ≤ z ∧ (z : ℕ) < y + b ∧ M ≤ size (interval N) A z ∧ ¬(interval N).Linked A y z}

theorem mem_other {a b : ℕ} {y z : Fin N} : z ∈ other A M a b y ↔ (y : ℕ) + a ≤ z ∧
    (z : ℕ) < y + b ∧ M ≤ size (interval N) A z ∧ ¬(interval N).Linked A y z := by
  simp [other]

/-- The cluster of `y` is large, and so are the clusters of `m` points near it. -/
def Near (A : Finset (IntervalEdge N)) (M a b m : ℕ) (y : Fin N) : Prop :=
  M ≤ size (interval N) A y ∧ m ≤ #(other A M a b y)

theorem size_insert_le (e : IntervalEdge N) : size (interval N) (insert e A) e.1.1 ≤
    size (interval N) A e.1.1 + size (interval N) A e.1.2 := by
  refine (card_le_card fun y hy ↦ ?_).trans (card_union_le _ _)
  have h := (mem_filter.mp hy).2
  rw [(interval N).linked_insert] at h
  rw [mem_union, mem_filter, mem_filter]
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
  exacts [.inl ⟨mem_univ _, h⟩, .inr ⟨mem_univ _, h⟩, .inl ⟨mem_univ _, h⟩]

/-- If the left end of a short edge is near large clusters after the edge has been opened, then one
of its ends was near large clusters before. -/
theorem near_insert {e : IntervalEdge N} (he : separation e ≤ D)
    (h : Near (insert e A) (2 * M) (3 * D) (5 * D) m e.1.1) :
    Near A M (2 * D) (8 * D) m e.1.1 ∨ Near A M (2 * D) (8 * D) m e.1.2 := by
  obtain ⟨h₁, h₂⟩ := h
  have hlt : (e.1.1 : ℕ) < e.1.2 := e.2
  unfold separation at he
  have hl : (interval N).Linked (insert e A) e.1.1 e.1.2 :=
    (interval N).edge_linked _ (mem_insert_self e A)
  have hsub := subset_insert e A
  have hz (z : Fin N) (hz : z ∈ other (insert e A) (2 * M) (3 * D) (5 * D) e.1.1) :
      ¬(interval N).Linked A e.1.1 z ∧ ¬(interval N).Linked A e.1.2 z ∧
        M ≤ size (interval N) A z := by
    obtain ⟨-, -, h₃, h₄⟩ := mem_other.mp hz
    have h₅ : ¬(interval N).Linked A e.1.1 z := fun h ↦ h₄ ((interval N).linked_mono _ hsub h)
    have h₆ : ¬(interval N).Linked A e.1.2 z := fun h ↦
      h₄ (hl.trans ((interval N).linked_mono _ hsub h))
    refine ⟨h₅, h₆, ?_⟩
    rw [size_insert_of_not_touch _ A e z (fun h ↦ h₅ h.symm) fun h ↦ h₆ h.symm] at h₃
    omega
  have h₃ := size_insert_le (A := A) e
  rcases Nat.lt_or_ge (size (interval N) A e.1.1) M with h₄ | h₄
  · refine .inr ⟨by omega, h₂.trans (card_le_card fun z h ↦ ?_)⟩
    obtain ⟨h₅, h₆, h₇⟩ := hz z h
    obtain ⟨h₈, h₉, -⟩ := mem_other.mp h
    exact mem_other.mpr ⟨by omega, by omega, h₇, h₆⟩
  · refine .inl ⟨h₄, h₂.trans (card_le_card fun z h ↦ ?_)⟩
    obtain ⟨h₅, h₆, h₇⟩ := hz z h
    obtain ⟨h₈, h₉, -⟩ := mem_other.mp h
    exact mem_other.mpr ⟨by omega, by omega, h₇, h₅⟩

theorem card_near_le (_ : 0 < D) (A : Finset (IntervalEdge N)) :
    #{y | Near A M (2 * D) (8 * D) m y} * m ≤
      #{e ∈ middle N (2 * D) | Apart (interval N) M A e} := by
  set S : Finset (IntervalEdge N) := {e ∈ middle N (2 * D) | Apart (interval N) M A e}
  rw [card_eq_sum_card_fiberwise (f := fun e : IntervalEdge N ↦ e.1.1) (s := S) (t := univ)
    fun _ _ ↦ mem_coe.mpr (mem_univ _), ← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun y _ ↦ ?_
  split_ifs with h
  swap
  · exact Nat.zero_le _
  obtain ⟨h₁, h₂⟩ := h
  refine h₂.trans ((card_le_card fun z hz ↦ ?_).trans (card_image_le (f := fun e ↦ e.1.2)))
  obtain ⟨h₃, h₄, h₅, h₆⟩ := mem_other.mp hz
  have hlt : y < z := Fin.lt_def.mpr (by omega)
  refine mem_image.mpr ⟨⟨(y, z), hlt⟩, mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_middle.mpr ?_, h₆, h₁, h₅⟩, rfl⟩, rfl⟩
  simp only [separation]
  omega

/-- **Few points are near other large clusters.** -/
theorem sum_prob_near_le (hD : 0 < D) (hM : 0 < M) (hm : 0 < m) (hDM : 4 * D ≤ M)
    (hK : ∀ d, 2 * D ≤ d → 4 / 3 / (d : ℝ) ^ 2 ≤ K d) :
    ∑ y : Fin N, prob (rate K N) (fun ω ↦ Near (openBonds ω) M (2 * D) (8 * D) m y) ≤
      800 * (N * D) * √(2 * D / M) / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h₁ := sum_apart_le (K := K) (N := N) (L := 2 * D) (n := 2 * D) (β := 1) (M := M) (by omega)
    le_rfl one_pos (by rw [NNReal.coe_one]; exact_mod_cast (by omega : 1 ≤ 2 * D)) hM
    (by simpa using hK) (by
      rw [NNReal.coe_one, one_mul]
      exact_mod_cast (by omega : 2 * (2 * D) ≤ M))
  rw [le_div_iff₀ hm']
  refine le_trans ?_ (h₁.trans_eq ?_)
  · simp only [prob]
    rw [← bitMean_sum, ← bitMean_sum, mul_comm, ← bitMean_const_mul]
    refine bitMean_le (rates_nonneg _) fun ω ↦ ?_
    rw [sum_boole, sum_boole, mul_comm]
    exact_mod_cast card_near_le hD (openBonds ω)
  · push_cast
    rw [one_mul]
    ring

/-! ### Short open edges at these points -/

/-- An open edge is no more likely than the edge itself and the event after its opening. -/
theorem prob_open_and_le {E : Type*} [Fintype E] [DecidableEq E] (u : E → ℝ≥0) (e : E)
    (P : Finset E → Prop) :
    prob u (fun ω ↦ ω e = true ∧ P (openBonds ω)) ≤
      u e * prob u (fun ω ↦ P (insert e (openBonds ω))) := by
  have h : prob u (fun ω ↦ ω e = true ∧ P (openBonds ω)) =
      openProb (u e) * prob u (fun ω ↦ P (insert e (openBonds ω))) := by
    rw [prob, Separate.bitMean_split u e, prob, ← bitMean_const_mul]
    congr 1
    funext ω
    simp only [Function.update_self, openBonds_update, true_and, Bool.false_eq_true, false_and,
      ite_false, mul_zero, add_zero]
    congr!
  rw [h]
  exact mul_le_mul_of_nonneg_right (Chain.openProb_le _) (prob_nonneg _ _)

/-- The short edges at a point on one side of it. -/
theorem sum_short_le (hK : Summable K) {s : Finset (IntervalEdge N)}
    (hs : ∀ e ∈ s, separation e ≤ D) (hinj : Set.InjOn separation (s : Set (IntervalEdge N))) :
    ∑ e ∈ s, (separation e : ℝ) * K (separation e) ≤ crossing K D := by
  have hpos (e : IntervalEdge N) : 0 < separation e := by
    have : (e.1.1 : ℕ) < e.1.2 := e.2
    unfold separation
    omega
  have hinj' : Set.InjOn (fun e ↦ separation e - 1) (s : Set (IntervalEdge N)) :=
    fun e he e' he' h ↦ hinj he he' (by have := hpos e; have := hpos e'; simp only at h; omega)
  have h := (summable_min hK D).sum_le_tsum (s.image fun e ↦ separation e - 1)
    fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  rw [sum_image hinj'] at h
  refine le_trans (sum_le_sum fun e he ↦ le_of_eq ?_) h
  have h₁ := hpos e
  rw [Nat.sub_add_cancel h₁, min_eq_left (hs e he)]

/-- The short edges whose left end is near other large clusters. -/
def contacts (A : Finset (IntervalEdge N)) (M D m : ℕ) : Finset (IntervalEdge N) :=
  {e ∈ A | separation e ≤ D ∧ Near A (2 * M) (3 * D) (5 * D) m e.1.1}

theorem mem_contacts {e : IntervalEdge N} : e ∈ contacts A M D m ↔
    e ∈ A ∧ separation e ≤ D ∧ Near A (2 * M) (3 * D) (5 * D) m e.1.1 := by simp [contacts]

/-- **Few contacts.** The mean total length of the short open edges at the points that are near
other large clusters. -/
theorem mean_contact_le (hK : Summable K) (hD : 0 < D) (hM : 0 < M) (hm : 0 < m) (hDM : 4 * D ≤ M)
    (hK₂ : ∀ d, 2 * D ≤ d → 4 / 3 / (d : ℝ) ^ 2 ≤ K d) :
    bitMean (fun e ↦ rate K N e) (fun ω ↦ ∑ e ∈ contacts (openBonds ω) M D m, (separation e : ℝ)) ≤
      2 * crossing K D * (800 * (N * D) * √(2 * D / M) / m) := by
  let W (y : Fin N) : ℝ :=
    prob (rate K N) fun ω ↦ Near (openBonds ω) M (2 * D) (8 * D) m y
  have hW (y : Fin N) : 0 ≤ W y := prob_nonneg _ _
  let s : Finset (IntervalEdge N) := {e | separation e ≤ D}
  have hs {e : IntervalEdge N} : e ∈ s ↔ separation e ≤ D := by simp [s]
  have h₁ (ω : IntervalEdge N → Bool) : ∑ e ∈ contacts (openBonds ω) M D m, (separation e : ℝ) =
      ∑ e ∈ s, (separation e : ℝ) * if ω e = true ∧
        Near (openBonds ω) (2 * M) (3 * D) (5 * D) m e.1.1 then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext e
    rw [mem_contacts, mem_filter, hs, Hidden.mem_openBonds]
    tauto
  have h₂ (e : IntervalEdge N) (he : e ∈ s) : prob (rate K N) (fun ω ↦ ω e = true ∧
      Near (openBonds ω) (2 * M) (3 * D) (5 * D) m e.1.1) ≤
        K (separation e) * (W e.1.1 + W e.1.2) := by
    refine (prob_open_and_le _ e fun A ↦ Near A (2 * M) (3 * D) (5 * D) m e.1.1).trans
      (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    have h₃ (ω : IntervalEdge N → Bool)
        (h : Near (insert e (openBonds ω)) (2 * M) (3 * D) (5 * D) m e.1.1) :
        Near (openBonds ω) M (2 * D) (8 * D) m e.1.1 ∨
          Near (openBonds ω) M (2 * D) (8 * D) m e.1.2 := near_insert (hs.mp he) h
    exact (prob_mono h₃).trans (Hidden.prob_or_le _ _ _)
  have hfib (f : IntervalEdge N → Fin N)
      (hf : ∀ e e', f e = f e' → separation e = separation e' → e = e') :
      ∑ e ∈ s, (separation e : ℝ) * K (separation e) * W (f e) ≤ crossing K D * ∑ y, W y := by
    have h₃ : ∑ e ∈ s, (separation e : ℝ) * K (separation e) * W (f e) =
        ∑ y, ∑ e ∈ s with f e = y, (separation e : ℝ) * K (separation e) * W (f e) :=
      (sum_fiberwise s f _).symm
    rw [h₃, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    have h₄ : ∑ e ∈ s with f e = y, (separation e : ℝ) * K (separation e) * W (f e) =
        (∑ e ∈ s with f e = y, (separation e : ℝ) * K (separation e)) * W y := by
      rw [sum_mul]
      exact sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
    rw [h₄]
    refine mul_le_mul_of_nonneg_right (sum_short_le hK (fun e he ↦ hs.mp (mem_filter.mp he).1)
      fun e he e' he' h ↦ hf e e' ?_ h) (hW y)
    exact (mem_filter.mp (mem_coe.mp he)).2.trans (mem_filter.mp (mem_coe.mp he')).2.symm
  have hf₁ (e e' : IntervalEdge N) (h : e.1.1 = e'.1.1) (h' : separation e = separation e') :
      e = e' := by
    have h₃ : (e.1.1 : ℕ) < e.1.2 := e.2
    have h₄ : (e'.1.1 : ℕ) < e'.1.2 := e'.2
    have h₅ := congrArg Fin.val h
    unfold separation at h'
    exact Subtype.ext (Prod.ext h (Fin.ext (by omega)))
  have hf₂ (e e' : IntervalEdge N) (h : e.1.2 = e'.1.2) (h' : separation e = separation e') :
      e = e' := by
    have h₃ : (e.1.1 : ℕ) < e.1.2 := e.2
    have h₄ : (e'.1.1 : ℕ) < e'.1.2 := e'.2
    have h₅ := congrArg Fin.val h
    unfold separation at h'
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) h)
  have hΦ : 0 ≤ crossing K D := tsum_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  simp only [h₁]
  rw [bitMean_sum]
  calc _ ≤ ∑ e ∈ s, ((separation e : ℝ) * K (separation e) * W e.1.1 +
        (separation e : ℝ) * K (separation e) * W e.1.2) := sum_le_sum fun e he ↦ by
        rw [bitMean_const_mul, Hidden.bitMean_ite]
        refine (mul_le_mul_of_nonneg_left (h₂ e he) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ crossing K D * ∑ y, W y + crossing K D * ∑ y, W y := by
        rw [sum_add_distrib]
        exact add_le_add (hfib _ hf₁) (hfib _ hf₂)
    _ = 2 * crossing K D * ∑ y, W y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_prob_near_le hD hM hm hDM hK₂) (by positivity)

/-- The points in small clusters that have contacts of a large total length. -/
theorem sum_prob_contact_le {r : ℝ} (hr : 0 < r) (n : ℕ) : ∑ x : Fin N, prob (rate K N) (fun ω ↦
    size (interval N) (openBonds ω) x < n ∧ r ≤ ∑ e ∈ contacts (openBonds ω) M D m with
      (interval N).Linked (openBonds ω) x e.1.1, (separation e : ℝ)) ≤
    n / r * bitMean (fun e ↦ rate K N e)
      (fun ω ↦ ∑ e ∈ contacts (openBonds ω) M D m, (separation e : ℝ)) := by
  let f (x : Fin N) (ω : IntervalEdge N → Bool) : ℝ :=
    if size (interval N) (openBonds ω) x < n then ∑ e ∈ contacts (openBonds ω) M D m with
      (interval N).Linked (openBonds ω) x e.1.1, (separation e : ℝ) else 0
  have hf (x : Fin N) (ω : IntervalEdge N → Bool) : 0 ≤ f x ω := by
    simp only [f]
    split_ifs
    · exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · exact le_rfl
  refine (sum_le_sum fun x _ ↦ prob_le_div (hf x) hr fun ω h ↦ ?_).trans ?_
  · simp only [f]
    rw [ite_eq_left h.1]
    exact h.2
  rw [← sum_div, ← bitMean_sum, div_mul_eq_mul_div, ← bitMean_const_mul]
  refine div_le_div_of_nonneg_right (bitMean_le (rates_nonneg _) fun ω ↦ ?_) hr.le
  set B := openBonds ω
  have h₁ (x : Fin N) : f x ω = ∑ e ∈ contacts B M D m, if size (interval N) B x < n ∧
      (interval N).Linked B x e.1.1 then (separation e : ℝ) else 0 := by
    simp only [f]
    split_ifs with h
    · rw [sum_filter]
      simp only [B, h, true_and]
    · simp only [B, h, false_and, ite_false, sum_const_zero]
  simp only [h₁]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  rcases (univ.filter fun x ↦ size (interval N) B x < n ∧
    (interval N).Linked B x e.1.1).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  · obtain ⟨-, h₂, h₃⟩ := mem_filter.mp hx
    rw [size_eq_of_linked _ h₃] at h₂
    refine (card_le_card fun y hy ↦ ?_).trans h₂.le
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.2.symm⟩

/-! ### Clusters that cover many places with short edges -/

/-- Few of the points a little to the right of `t` lie in large clusters. -/
def Dusty (A : Finset (IntervalEdge N)) (M D m t : ℕ) : Prop :=
  #{z : Fin N | t + 3 * D ≤ (z : ℕ) ∧ (z : ℕ) < t + 4 * D ∧ 2 * M ≤ size (interval N) A z} < 2 * m

/-- **Places covered by the short edges of a cluster.** Such a place is dusty, or many points a
little to the right of it lie in the cluster, or it is covered by an edge at a contact. -/
theorem cover_le {x : Fin N} (hx : 2 * M ≤ size (interval N) A x) {I : Finset ℕ}
    (hI : ∀ t ∈ I, ∃ e ∈ A, (interval N).Linked A x e.1.1 ∧ separation e ≤ D ∧
      (e.1.1 : ℕ) ≤ t ∧ t < e.1.2) :
    m * #I ≤ m * #{t ∈ I | Dusty A M D m t} + D * size (interval N) A x +
      m * ∑ e ∈ contacts A M D m with (interval N).Linked A x e.1.1, separation e := by
  set G := interval N
  let own (t : ℕ) : Finset (Fin N) := {z | (t + 3 * D ≤ (z : ℕ) ∧ (z : ℕ) < t + 4 * D) ∧
    G.Linked A x z}
  let I₁ : Finset ℕ := {t ∈ I | Dusty A M D m t}
  let I₂ : Finset ℕ := {t ∈ I | m ≤ #(own t)}
  let I₃ : Finset ℕ := (contacts A M D m).filter (fun e ↦ G.Linked A x e.1.1) |>.biUnion
    fun e ↦ Ico (e.1.1 : ℕ) e.1.2
  have hsub : I ⊆ I₁ ∪ I₂ ∪ I₃ := fun t ht ↦ by
    by_contra hno
    simp only [I₁, I₂, mem_union, mem_filter, not_or, not_and, not_le] at hno
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hno
    have h₁ := h₁ ht
    have h₂ := h₂ ht
    unfold Dusty at h₁
    obtain ⟨e, he, hl, hs, h₄, h₅⟩ := hI t ht
    unfold separation at hs
    refine h₃ (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_contacts.mpr ⟨he, hs, ?_, ?_⟩, hl⟩,
      mem_Ico.mpr ⟨h₄, h₅⟩⟩)
    · rwa [← size_eq_of_linked _ hl]
    · set big : Finset (Fin N) := {z | t + 3 * D ≤ (z : ℕ) ∧ (z : ℕ) < t + 4 * D ∧
        2 * M ≤ size G A z}
      have h₆ : big \ own t ⊆ other A (2 * M) (3 * D) (5 * D) e.1.1 := fun z hz ↦ by
        obtain ⟨h₇, h₈⟩ := mem_sdiff.mp hz
        obtain ⟨-, h₉, h₁₀, h₁₁⟩ := mem_filter.mp h₇
        refine mem_other.mpr ⟨by omega, by omega, h₁₁, fun h ↦ h₈ ?_⟩
        exact mem_filter.mpr ⟨mem_univ _, ⟨h₉, h₁₀⟩, hl.trans h⟩
      have h₇ := card_le_card h₆
      have h₈ := le_card_sdiff (own t) big
      omega
  have h₂ : m * #I₂ ≤ D * size G A x := by
    calc m * #I₂ = ∑ _t ∈ I₂, m := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ I₂, #(own t) := sum_le_sum fun t ht ↦ (mem_filter.mp ht).2
      _ = ∑ t ∈ I₂, ∑ z with G.Linked A x z,
            if t + 3 * D ≤ (z : ℕ) ∧ (z : ℕ) < t + 4 * D then 1 else 0 := by
          refine sum_congr rfl fun t _ ↦ ?_
          rw [← card_filter, filter_filter]
          congr 1
          ext z
          simp only [own, mem_filter, mem_univ, true_and]
          tauto
      _ = ∑ z with G.Linked A x z, ∑ t ∈ I₂,
            if t + 3 * D ≤ (z : ℕ) ∧ (z : ℕ) < t + 4 * D then 1 else 0 := sum_comm
      _ ≤ ∑ z with G.Linked A x z, D := sum_le_sum fun z _ ↦ by
          rw [← card_filter]
          refine (card_le_card (t := Ico ((z : ℕ) + 1 - 4 * D) (z + 1 - 3 * D))
            fun t ht ↦ ?_).trans ?_
          · have := (mem_filter.mp ht).2
            exact mem_Ico.mpr ⟨by omega, by omega⟩
          · rw [Nat.card_Ico]
            omega
      _ = D * size G A x := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have h₃ : #I₃ ≤ ∑ e ∈ contacts A M D m with G.Linked A x e.1.1, separation e :=
    card_biUnion_le.trans (sum_le_sum fun e _ ↦ (Nat.card_Ico _ _).le)
  have h₄ := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add_left (card_union_le _ _) _))
  calc m * #I ≤ m * (#I₁ + #I₂ + #I₃) := Nat.mul_le_mul_left m h₄
    _ = m * #I₁ + m * #I₂ + m * #I₃ := by ring
    _ ≤ _ := add_le_add (add_le_add le_rfl h₂) (Nat.mul_le_mul_left m h₃)

end Travel
end StatMech.Excess
