module

public import StatMech.FK.Tiles.LeafMean
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Bounding the large strands by patch crossings

A winding strand meets every coordinate line in at least one direction. Thus a cover of two
lines by macroscopic patches suffices for winding, in addition to the patches on the walls and
strings. The number of distinct strands crossing a patch counts each strand only once.

* `Diagram.PassageCover.passages_le` bounds the actual passage count by the sum of patch counts.
* `Diagram.PassageCover.large` gives the moment in `Diagram.LeafInputs.large` from exponential
  tails for the separate patches. The cost depends only on the patch budget and the tail bound.
* `Diagram.PassageCover.large_of_raw` uses tails for disjoint crossings between the two rims,
  conditional on exterior switches. The geometric covers and the single-patch estimates are inputs.
-/

@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable {D : Diagram M} {σ : Tile M → Bool} {S : Finset (Flag M)}

/-! ### Winding and coordinate lines -/

omit [NeZero M] in
private theorem sum_slice_zero (S : Finset (Flag M)) (c : Flag M → Bool) (p : Flag M → Flag M)
    (hp : ∀ f ∈ S, p f ∈ S) (hi : ∀ f, p (p f) = f) (hc : ∀ f ∈ S, c (p f) = !c f)
    (u : Flag M → ZMod M) (hu : ∀ f, u (p f) = u f) (t : ZMod M) :
    (∑ f ∈ S, if u f = t then sign (c f) else 0) = 0 := by
  have h : (∑ f ∈ S, if u f = t then sign (c f) else 0) =
      -(∑ f ∈ S, if u f = t then sign (c f) else 0) := by
    rw [← sum_neg_distrib]
    refine sum_nbij' p p hp hp (fun f _ ↦ hi f) (fun f _ ↦ hi f) fun f hf ↦ ?_
    rw [hu, hc f hf]
    split_ifs <;> cases c f <;> simp [sign]
  linarith

-- Moving just the west (resp. south) flags back one tile makes the slice invariant under
-- crossing a side. The unchanged slice is invariant under the switch inside a tile.
private theorem full_projection (hS : S ∈ D.strands σ) (hw : ∀ f ∈ S, D.wall f = false)
    (c : Flag M → Bool) (hc : ∀ f ∈ S, c (opp f) = !c f ∧ c (pass σ f) = !c f)
    (x : Tile M → ZMod M) (s : Fin 4)
    (hx : ∀ f : Flag M, x (opp f).1 - (if (opp f).2 = s then 1 else 0) =
      x f.1 - (if f.2 = s then 1 else 0))
    (h : ∑ f ∈ S with x f.1 = 0 ∧ f.2 = s, sign (c f) ≠ 0) :
    ∀ t, ∃ f ∈ S, x f.1 = t := by
  let u : Flag M → ZMod M := fun f ↦ x f.1 - if f.2 = s then 1 else 0
  let F := fun (t : ZMod M) (f : Flag M) ↦ if x f.1 = t ∧ f.2 = s then sign (c f) else 0
  have step (t : ZMod M) : ∑ f ∈ S, F t f = ∑ f ∈ S, F (t + 1) f := by
    have h₁ := sum_slice_zero S c opp (fun f hf ↦ opp_mem hS hf (hw f hf)) opp_opp
      (fun f hf ↦ (hc f hf).1) u hx t
    have h₂ := sum_slice_zero S c (pass σ) (fun _ hf ↦ pass_mem hS hf) (pass_pass σ)
      (fun f hf ↦ (hc f hf).2) (fun f ↦ x f.1) (fun _ ↦ rfl) t
    calc
      _ = ∑ f ∈ S, (F t f + if u f = t then sign (c f) else 0) := by
        rw [sum_add_distrib, h₁, add_zero]
      _ = ∑ f ∈ S, (F (t + 1) f + if x f.1 = t then sign (c f) else 0) := by
        refine sum_congr rfl fun f _ ↦ ?_
        by_cases hf : f.2 = s <;> simp [F, u, hf, sub_eq_iff_eq_add, add_comm]
      _ = _ := by rw [sum_add_distrib, h₂, add_zero]
  rw [sum_filter] at h
  have hn (n : ℕ) : ∑ f ∈ S, F (n : ZMod M) f ≠ 0 := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using h
    | succ n ih => rwa [Nat.cast_succ, ← step]
  intro t
  have ht := hn t.val
  rw [ZMod.natCast_zmod_val] at ht
  by_contra! he
  exact ht (sum_eq_zero fun f hf ↦ ite_eq_right fun e ↦ he f hf e.1)

/-- A strand detected by the signed flux at a seam meets every line parallel to that seam. -/
theorem Winds.projection (hw : D.Winds σ S) (hS : S ∈ D.strands σ) :
    (∀ t, ∃ f ∈ S, f.1.1 = t) ∨ (∀ t, ∃ f ∈ S, f.1.2 = t) := by
  obtain ⟨h, c, hc, h₁ | h₂⟩ := hw
  · refine .inl (full_projection hS (fun f hf ↦ (h f hf).1) c hc Prod.fst 2 ?_ h₁)
    rintro ⟨v, d⟩
    fin_cases d <;> simp [opp, move, dir]
    ring
  · refine .inr (full_projection hS (fun f hf ↦ (h f hf).1) c hc Prod.snd 3 ?_ h₂)
    rintro ⟨v, d⟩
    fin_cases d <;> simp [opp, move, dir]
    ring

/-! ### The cover -/

/-- A set of tiles with a surrounding buffer. -/
structure PassagePatch (M : ℕ) where
  core : Set (Tile M)
  buffer : Set (Tile M)
  subset : core ⊆ buffer

/-- A strand visits the core and leaves the buffer. -/
def PassagePatch.Crosses (p : PassagePatch M) (S : Finset (Flag M)) : Prop :=
  (∃ f ∈ S, f.1 ∈ p.core) ∧ ∃ g ∈ S, g.1 ∉ p.buffer

/-- Number of distinct strands which cross a patch, irrespective of the walls and strings. -/
def patchCount (D : Diagram M) (p : PassagePatch M) (σ : Tile M → Bool) : ℕ :=
  #{S ∈ D.strands σ | p.Crosses S}

variable {ι : Type*} {r : ℕ} {P : ι → PassagePatch M}

/-- Wall and string patches have buffer diameter below `r`. For each coordinate, cover one
line by cores whose buffers miss some parallel line. Those patches may be on the torus scale. -/
structure PassageCover (D : Diagram M) (r : ℕ) (P : ι → PassagePatch M) : Prop where
  support : ∀ f, D.wall f ∨ D.string f ≠ 0 → ∃ i, f.1 ∈ (P i).core ∧
    ∀ v ∈ (P i).buffer, ∀ w ∈ (P i).buffer, ∃ a b : ℤ, |a| < r ∧ |b| < r ∧ w = move v a b
  vertical : ∃ t, ∀ v : Tile M, v.1 = t → ∃ i, v ∈ (P i).core ∧
    ∃ u, ∀ w ∈ (P i).buffer, w.1 ≠ u
  horizontal : ∃ t, ∀ v : Tile M, v.2 = t → ∃ i, v ∈ (P i).core ∧
    ∃ u, ∀ w ∈ (P i).buffer, w.2 ≠ u

namespace PassageCover

/-- Every passage crosses at least one of the patches, including those detected only by winding. -/
theorem crosses (h : D.PassageCover r P) (hS : S ∈ D.strands σ) (hp : D.Passes r σ S) :
    ∃ i, (P i).Crosses S := by
  rcases hp with ⟨hs, ⟨f, hf, hw⟩ | hw⟩
  · obtain ⟨i, hi, hd⟩ := h.support f hw
    refine ⟨i, ⟨f, hf, hi⟩, ?_⟩
    by_contra! he
    exact hs fun g hg k hk ↦ hd g.1 (he g hg) k.1 (he k hk)
  rcases hw.projection hS with hx | hy
  · obtain ⟨t, ht⟩ := h.vertical
    obtain ⟨f, hf, e⟩ := hx t
    obtain ⟨i, hi, u, hu⟩ := ht f.1 e
    obtain ⟨g, hg, e'⟩ := hx u
    exact ⟨i, ⟨f, hf, hi⟩, g, hg, fun h' ↦ hu g.1 h' e'⟩
  · obtain ⟨t, ht⟩ := h.horizontal
    obtain ⟨f, hf, e⟩ := hy t
    obtain ⟨i, hi, u, hu⟩ := ht f.1 e
    obtain ⟨g, hg, e'⟩ := hy u
    exact ⟨i, ⟨f, hf, hi⟩, g, hg, fun h' ↦ hu g.1 h' e'⟩

variable [Fintype ι]

/-- Counting all incidences can only overcount the passages. -/
theorem passages_le (h : D.PassageCover r P) (σ : Tile M → Bool) :
    D.passages r σ ≤ ∑ i, D.patchCount (P i) σ := by
  let sets := fun i ↦ (D.strands σ).filter (P i).Crosses
  refine le_trans (b := #(univ.biUnion sets)) (card_le_card ?_) card_biUnion_le
  intro S hS
  obtain ⟨hs, hp⟩ := mem_filter.mp hS
  obtain ⟨i, hi⟩ := h.crosses hs hp
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hs, hi⟩⟩

end PassageCover

/-! ### Cropping to the two rims -/

variable {p : PassagePatch M}

/-- Steps on a raw strand, restricted to flags in `S`, from the last visit to the core
until the first exit from the buffer. The initial and final steps cross the two rims. -/
def patchStep (D : Diagram M) (p : PassagePatch M) (σ : Tile M → Bool) (S : Finset (Flag M))
    (f g : Flag M) : Prop :=
  f ∈ S ∧ g ∈ S ∧ f.1 ∈ p.buffer ∧ g.1 ∉ p.core ∧ D.Link σ f g

/-- A set of flags contains a passage from the core to the exterior. -/
def rawCrossing (D : Diagram M) (p : PassagePatch M) (σ : Tile M → Bool) (S : Finset (Flag M)) :
    Prop :=
  ∃ f ∈ S, ∃ g ∈ S, f.1 ∈ p.core ∧ g.1 ∉ p.buffer ∧
    Relation.ReflTransGen (D.patchStep p σ S) f g

/-- The event of at least `k` flag-disjoint crossings. Portions of a single global strand may
be counted several times. There is no use of cap identifications in this event. -/
def rawPassages (D : Diagram M) (p : PassagePatch M) (σ : Tile M → Bool) (k : ℕ) : Prop :=
  ∃ A : Finset (Finset (Flag M)), k ≤ #A ∧ (A : Set (Finset (Flag M))).PairwiseDisjoint id ∧
    ∀ S ∈ A, D.rawCrossing p σ S

omit [NeZero M] in
/-- The raw event depends only on switches in the buffer. -/
theorem rawPassages_congr {τ : Tile M → Bool} (he : ∀ t ∈ p.buffer, σ t = τ t) (k : ℕ) :
    D.rawPassages p σ k ↔ D.rawPassages p τ k := by
  have eq : D.patchStep p σ = D.patchStep p τ := by
    funext S f g
    by_cases hf : f.1 ∈ p.buffer
    · simp [patchStep, Link, he _ hf]
    · simp [patchStep, hf]
  simp only [rawPassages, rawCrossing, eq]

private theorem crop_crossing (hw : ∀ f, D.wall (opp f) = D.wall f)
    (hS : S ∈ D.strands σ) (h : p.Crosses S) : D.rawCrossing p σ S := by
  obtain ⟨⟨f, hf, hi⟩, g, hg, ho⟩ := h
  have he := (strand_eq_iff hw hS).mpr hf
  have walk : Relation.ReflTransGen (D.Link σ) f g := mem_strand.mp (he.symm ▸ hg)
  have part {v} (w : Relation.ReflTransGen (D.Link σ) f v) :
      D.rawCrossing p σ S ∨ (v ∈ S ∧ v.1 ∈ p.buffer ∧
        ∃ u ∈ S, u.1 ∈ p.core ∧ Relation.ReflTransGen (D.patchStep p σ S) u v) := by
    induction w with
    | refl => exact .inr ⟨hf, p.subset hi, f, hf, hi, .refl⟩
    | @tail a b _ hab ih =>
      rcases ih with hdone | ⟨ha, hbuf, u, hu, hcore, hpath⟩
      · exact .inl hdone
      have hb : b ∈ S := by
        rw [← (strand_eq_iff hw hS).mpr ha]
        exact mem_strand.mpr (.single hab)
      by_cases hbc : b.1 ∈ p.core
      · exact .inr ⟨hb, p.subset hbc, b, hb, hbc, .refl⟩
      have hnext : Relation.ReflTransGen (D.patchStep p σ S) u b :=
        hpath.tail ⟨ha, hb, hbuf, hbc, hab⟩
      by_cases hbb : b.1 ∈ p.buffer
      · exact .inr ⟨hb, hbb, u, hu, hcore, hnext⟩
      · exact .inl ⟨u, hu, b, hb, hcore, hbb, hnext⟩
  exact (part walk).resolve_right fun h' ↦ ho h'.2.1

/-- Distinct crossing strands yield disjoint raw passages, even if the strands leave the
buffer more than once. -/
theorem rawPassages_of_patchCount (hw : ∀ f, D.wall (opp f) = D.wall f)
    {k : ℕ} (hk : k ≤ D.patchCount p σ) : D.rawPassages p σ k := by
  refine ⟨(D.strands σ).filter p.Crosses, hk, ?_, fun S hS ↦
    crop_crossing hw (mem_filter.mp hS).1 (mem_filter.mp hS).2⟩
  intro S hS T hT hne
  refine disjoint_left.mpr fun f hf hf' ↦ hne ?_
  exact ((strand_eq_iff hw (mem_filter.mp hS).1).mpr hf).symm.trans
    ((strand_eq_iff hw (mem_filter.mp hT).1).mpr hf')

/-! ### From single-patch tails to the leaf moment -/

variable {lam δ C K : ℝ} {cap : Flag M → Flag M}

private theorem mean_sum {α : Type*} (s : Finset α) (g : α → (Tile M → Bool) → ℝ) :
    D.capMean lam cap (fun σ ↦ ∑ i ∈ s, g i σ) = ∑ i ∈ s, D.capMean lam cap (g i) := by
  simp only [capMean, mul_sum, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

/-- An extra `log 2` in the exponential tail makes the moment cost at most twice its prefactor.
This estimate uses no independence. -/
theorem capMean_exp_le_of_tail (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hC : 0 ≤ C)
    (X : (Tile M → Bool) → ℕ) (a : ℝ)
    (ht : ∀ k : ℕ, D.capMean lam cap (fun σ ↦ if k ≤ X σ then 1 else 0) ≤
      C * exp (-((a + log 2) * k))) :
    D.capMean lam cap (fun σ ↦ exp (a * X σ)) ≤ 2 * C := by
  let n := univ.sup X + 1
  let g := fun (k : ℕ) (σ : Tile M → Bool) ↦ exp (a * k) * if k ≤ X σ then 1 else 0
  have h (σ) : exp (a * X σ) ≤ ∑ k ∈ range n, g k σ := by
    have hmem : X σ ∈ range n := mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ σ)))
    have hn : ∀ k ∈ range n, 0 ≤ g k σ := fun k _ ↦ by unfold g; split_ifs <;> positivity
    simpa only [g, le_refl, ite_true, mul_one] using single_le_sum hn hmem
  refine (capMean_mono h₀ h₁ cap h).trans ?_
  rw [mean_sum (range n) g]
  calc
    _ ≤ ∑ k ∈ range n, C * (2⁻¹ : ℝ) ^ k := by
      refine sum_le_sum fun k _ ↦ ?_
      have e : D.capMean lam cap (g k) =
          exp (a * k) * D.capMean lam cap (fun σ ↦ if k ≤ X σ then 1 else 0) := by
        simp only [capMean, g, ← mul_div_assoc, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
      rw [e]
      refine (mul_le_mul_of_nonneg_left (ht k) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← exp_add, show (2⁻¹ : ℝ) = exp (-log 2) by
        rw [exp_neg, exp_log two_pos], ← exp_nat_mul]
      ring_nf
    _ ≤ 2 * C := by
      have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      norm_num [Nat.Ico_zero_eq_range] at hgeom
      simp only [one_div] at hgeom
      rw [← mul_sum, mul_comm 2 C]
      exact mul_le_mul_of_nonneg_left hgeom hC

namespace PassageCover

variable [Fintype ι] {N : ℕ}

/-- The per-patch exponential rate required by the maximum bound with at most `N` patches. -/
def rate (lam δ : ℝ) (N : ℕ) : ℝ := log (2 / sin lam) * (4 / δ) * N

/-- The maximum patch count controls all passages, with no dependence on the joint law of
the patches. The counts `X` may include repeated crossings of the same strand. -/
theorem moment_le (h : D.PassageCover r P) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hδ : 0 < δ) (hN : Fintype.card ι ≤ N) (hC : 0 ≤ C)
    (X : ι → (Tile M → Bool) → ℕ) (hX : ∀ i σ, D.patchCount (P i) σ ≤ X i σ)
    (hm : ∀ i, D.capMean lam cap (fun σ ↦ exp (rate lam δ N * X i σ)) ≤ C) :
    D.capMean lam cap (fun σ ↦ (2 / sin lam) ^ (4 / δ * D.passages r σ)) ≤ N * C := by
  have hsin := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hone : 1 ≤ 2 / sin lam := by rw [le_div_iff₀ hsin]; linarith [sin_le_one lam]
  obtain ⟨t, ht⟩ := h.vertical
  obtain ⟨j, _⟩ := ht (t, 0) rfl
  let g := fun i σ ↦ exp (rate lam δ N * X i σ)
  have hb (σ) : (2 / sin lam) ^ (4 / δ * D.passages r σ) ≤ ∑ i, g i σ := by
    obtain ⟨i, hi, hmax⟩ := exists_max_image univ (fun i ↦ X i σ) ⟨j, mem_univ j⟩
    have hp : D.passages r σ ≤ N * X i σ := by
      refine (h.passages_le σ).trans ?_
      calc
        _ ≤ ∑ _ : ι, X i σ := sum_le_sum fun k hk ↦ (hX k σ).trans (hmax k hk)
        _ = Fintype.card ι * X i σ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hN
    refine le_trans ?_ (single_le_sum (f := fun k ↦ g k σ) (fun _ _ ↦ (exp_pos _).le) hi)
    unfold g rate
    rw [rpow_def_of_pos (zero_lt_one.trans_le hone), exp_le_exp, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hp) (by positivity)) (log_nonneg hone)
  refine (capMean_mono h₀ h₁ cap hb).trans ?_
  rw [mean_sum univ g]
  refine (sum_le_sum fun i _ ↦ hm i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC

/-- **The large-strand bound (I2).** Uniform tails at one rate on at most `N` patches give
the required exponent for `LeafInputs.large`. The same `K` works for every scale and torus
size having these bounds. -/
theorem large (h : D.PassageCover r P) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hδ : 0 < δ) (hN : Fintype.card ι ≤ N) (hC : 0 ≤ C)
    (ht : ∀ i (k : ℕ), D.capMean lam cap (fun σ ↦ if k ≤ D.patchCount (P i) σ then 1 else 0) ≤
      C * exp (-((rate lam δ N + log 2) * k)))
    (hK : log (1 + N * (2 * C)) ≤ K) :
    D.capMean lam cap (fun σ ↦ (2 / sin lam) ^ (4 / δ * D.passages r σ)) ≤ exp K := by
  refine (h.moment_le h₀ h₁ hδ hN (mul_nonneg two_pos.le hC)
    (fun i ↦ D.patchCount (P i)) (fun _ _ ↦ le_rfl)
    (fun i ↦ capMean_exp_le_of_tail h₀ h₁ hC _ _ (ht i))).trans ?_
  have := exp_le_exp.mpr hK
  rw [exp_log (by positivity)] at this
  exact (le_add_of_nonneg_left zero_le_one).trans this

/-- **The large-strand bound from conditional raw passage tails.** For each patch and each
exterior assignment, the unnormalised mass of the event of `k` disjoint passages is at most
the tail bound times the exterior mass. Empty conditioning events require no division. -/
theorem large_of_raw (h : D.PassageCover r P) (hw : ∀ f, D.wall (opp f) = D.wall f)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hδ : 0 < δ) (hN : Fintype.card ι ≤ N)
    (hC : 0 ≤ C) {α : Type*} [Fintype α] (exterior : ι → (Tile M → Bool) → α)
    (ht : ∀ i k η, (∑ σ ∈ univ.filter (fun σ ↦ exterior i σ = η) with D.rawPassages (P i) σ k,
      D.capWeight lam cap σ) ≤ C * exp (-((rate lam δ N + log 2) * k)) *
        ∑ σ with exterior i σ = η, D.capWeight lam cap σ)
    (hK : log (1 + N * (2 * C)) ≤ K) :
    D.capMean lam cap (fun σ ↦ (2 / sin lam) ^ (4 / δ * D.passages r σ)) ≤ exp K := by
  refine h.large h₀ h₁ hδ hN hC (fun i k ↦ ?_) hK
  have hmass : 0 ≤ ∑ σ, D.capWeight lam cap σ := sum_nonneg fun σ _ ↦
    capWeight_nonneg h₀ h₁ cap σ
  unfold capMean
  rcases hmass.eq_or_lt with hz | hz
  · rw [← hz, div_zero]
    positivity
  apply (div_le_iff₀ hz).mpr
  rw [← sum_fiberwise univ (exterior i), ← sum_fiberwise univ (exterior i) (D.capWeight lam cap),
    mul_sum]
  refine sum_le_sum fun η _ ↦ le_trans ?_ (ht i k η)
  conv_rhs => rw [sum_filter]
  refine sum_le_sum fun σ _ ↦ ?_
  by_cases hk : k ≤ D.patchCount (P i) σ
  · simp [hk, rawPassages_of_patchCount hw hk]
  · simp only [ite_eq_right hk, mul_zero]
    split_ifs
    · exact capWeight_nonneg h₀ h₁ cap σ
    · exact le_rfl

end PassageCover
end Diagram
end StatMech.Tiles
