module

public import StatMech.FK.Tiles.Vacuum
public import StatMech.FK.Tiles.PassageCover
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi

/-!
# Winding loops in the empty torus partition

Summing all arrow orientations gives fugacity two on essential loops, whereas the capped
partition uses the same fugacity on every loop. The distinction matters even without insertions.
We work on an even square torus without any projection on the spin sector.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M n : ℕ} [NeZero M] {σ : Tile M → Bool} {f : Flag M}
  {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool}

/-! ### The turning of a periodic lift -/

private theorem cyclic_sum {G : Type*} [AddCommGroup G] (g : ℕ → G) (hg : g n = g 0) :
    ∑ i ∈ range n, g (i + 1) = ∑ i ∈ range n, g i := by
  have h := (sum_range_succ' g n).symm.trans (sum_range_succ g n)
  rw [hg] at h
  exact add_right_cancel h

-- Slide both ends of a secant one step along the curve. At length one this records
-- the turn of the chord. At length one period the secant is a constant vector.
private theorem periodic_secants {Q : ℕ → ℤ × ℤ} (hn : 2 ≤ n)
    (hp : ∀ i, Q (i + n) - Q i = Q n - Q 0)
    (hs : ∀ k, nsq (Q (k + 1) - Q k) = 2)
    (hd : ∀ i j, i < j → j ≤ i + n → 2 ≤ nsq (Q j - Q i)) :
    ∑ i ∈ range n, ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) = 0 := by
  let R (i : ℕ) := row Q i (i + n)
  have hR (i : ℕ) : ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) = R i - R (i + 1) := by
    have h := row_add (Q := Q) (i := i) (j := i + n) (by omega) (fun k _ ↦ hs k)
      (hd i) (fun j h₁ h₂ ↦ hd (i + 1) j h₁ (by omega))
    have hd' := hd (i + 1) (i + n) (by omega) (by omega)
    have h₁ := dot_pos (hd i (i + n) (by omega) le_rfl) hd' (by
      rw [show Q (i + n) - Q (i + 1) - (Q (i + n) - Q i) = -(Q (i + 1) - Q i) by abel]
      simp only [nsq, dot, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]; exact hs i)
    have h₂ := dot_pos hd' (hd (i + 1) (i + n + 1) (by omega) (by omega)) (by
      rw [sub_sub_sub_cancel_right]; exact hs _)
    have ha := ang_add h₁ h₂
    rw [show i + n + 1 = i + 1 + n by omega, hp, hp, ang_self] at ha
    unfold R
    rw [show i + 1 + n = i + n + 1 by omega, row_succ (by omega),
      show i + n + 1 = i + 1 + n by omega, hp]
    rw [hp] at h
    linarith
  have hper : R n = R 0 := by
    simp only [R, row, sum_Ico_eq_sum_range, zero_add]
    refine sum_congr (by congr 1; omega) fun i _ ↦ ?_
    have e (k : ℕ) : Q (n + k) - Q n = Q k - Q 0 := by
      rw [add_comm n k, sub_eq_sub_iff_sub_eq_sub, hp]
    rw [add_assoc n 1 i, add_assoc n (1 + i) 1, e, e]
  rw [sum_congr rfl fun i _ ↦ hR i, sum_range_sub' R, hper, sub_self]

omit [NeZero M] in
/-- On an even torus a simple closed strand whose lift has nonzero displacement has
zero turning. Only secants of length at most one period are needed. -/
theorem Lifted.turning_eq_zero {D : Diagram M} {g : Flag M} (h : Lifted σ g f A d b)
    (he : Even M) (hr : D.Runs σ f n) (hn : run σ f n = f) (ha : A n ≠ A 0) :
    turning b n = 0 := by
  have hp (i : ℕ) : run σ f (i + n) = run σ f i := by
    induction i with
    | zero => rw [zero_add, hn, run]
    | succ i ih => rw [show i + 1 + n = i + n + 1 by omega, run, ih, run]
  have hb (i : ℕ) : b (i + n) = b i := by rw [h.right_eq, h.right_eq, hp]
  have hd (i : ℕ) : d (i + n) = d i := by
    have e := congrArg Prod.snd ((h.run_eq (i + n)).trans ((hp i).trans (h.run_eq i).symm))
    simpa [lift] using e
  have hn' : 2 ≤ n := by
    have := hr.pos
    by_contra! hn'
    have e := hd 0
    rw [show 0 + n = 1 by omega, (h.walk 0).2] at e
    exact (show ∀ (x : Bool) (y : Fin 4), ex x y + 2 ≠ y by decide) _ _ e
  let Q (i : ℕ) := mid (A i) (d i)
  have step (i : ℕ) : Q (i + 1) - Q i = chord (b i) (d i) := h.walk.mid_sub i
  have per (i : ℕ) : Q (i + n) - Q i = Q n - Q 0 := by
    induction i with
    | zero => rw [zero_add]
    | succ i ih =>
      rw [show i + 1 + n = i + n + 1 by omega, ← ih, sub_eq_sub_iff_sub_eq_sub, step, step, hd, hb]
  have dist (i j : ℕ) (h₁ : i < j) (h₂ : j ≤ i + n) : 2 ≤ nsq (Q j - Q i) := by
    refine Walk.two_le_nsq fun e ↦ ?_
    by_cases hj : j = i + n
    · have hz := per i
      rw [← hj, show Q i = Q j from e, sub_self, eq_comm, sub_eq_zero] at hz
      have e' := hd 0
      rw [zero_add] at e'
      apply ha
      simp only [Q, mid, e', Prod.mk.injEq] at hz
      exact Prod.ext (by omega) (by omega)
    have hc := Diagram.run_cancel (i := i) (j := j - i) (σ := σ) (f := f)
      (by rw [Nat.add_sub_of_le h₁.le, h.inj he e])
    have := hr.inj (j - i) 0 (by omega) hr.pos hc
    omega
  have s := periodic_secants hn' per (fun k ↦ by
    rw [step]; exact (show ∀ x y, nsq (chord x y) = 2 by decide) _ _) dist
  have eq (i : ℕ) : ang (Q (i + 1) - Q i) (Q (i + 2) - Q (i + 1)) =
      (quarter (b i) + quarter (b (i + 1)) : ℤ) * (π / 4) := by
    rw [step, step (i + 1), (h.walk i).2, ang_chord]
  have hc := cyclic_sum (n := n) (fun i ↦ quarter (b i)) (by simpa using congrArg quarter (hb 0))
  rw [sum_congr rfl fun i _ ↦ eq i, ← sum_mul, ← Int.cast_sum, sum_add_distrib, hc] at s
  have := Int.cast_eq_zero.mp ((mul_eq_zero.mp s).resolve_right (by positivity))
  unfold turning
  omega

namespace Diagram

variable {D : Diagram M} {c : Flag M → Bool} {lam : ℝ}

omit [NeZero M] in
private theorem flag_orientation (he : Even M) (σ : Tile M → Bool) :
    ∃ c, (empty M).Valid σ c := by
  have flip : ∀ x : ZMod 2, decide (x + 1 = 0) = !decide (x = 0) := by decide
  refine ⟨fun f ↦ decide (colour he f = 0), fun g _ ↦ ?_, fun g ↦ ?_⟩
  · change decide (colour he (opp g) = 0) = !decide (colour he g = 0)
    rw [colour_opp, flip]
  · simp only [colour_pass, flip]

-- The oriented intersection with one seam vanishes if the corresponding coordinate
-- of the lifted strand returns to its starting value.
private theorem flux_zero (hM : 1 < M) (he : Even M) (hr : D.Runs σ f n)
    (hn : run σ f n = f)
    (hc : ∀ g ∈ D.strand σ f, c (opp g) = !c g ∧ c (pass σ g) = !c g)
    {x : Tile M → ZMod M} {s : Fin 4} {δ : Fin 4 → ℤ}
    (hδ : ∀ q, δ q = 0 ∨ δ q = 1 ∨ δ q = -1) (h₁ : ∀ q, δ q = 1 ↔ q + 2 = s)
    (h₂ : ∀ q, δ q = -1 ↔ q = s) (hx : ∀ g : Flag M, x (opp g).1 = x g.1 + δ g.2)
    (hz : ∑ j ∈ range n, δ (pass σ (run σ f j)).2 = 0) :
    ∑ g ∈ D.strand σ f with x g.1 = 0 ∧ g.2 = s, sign (c g) = 0 := by
  let e j := ((if δ (pass σ (run σ f j)).2 = 1 ∧ x (run σ f (j + 1)).1 = 0 then 1 else 0) -
    if δ (pass σ (run σ f j)).2 = -1 ∧ x (run σ f j).1 = 0 then 1 else 0 : ℤ)
  have key := sum_steps hM (x := fun j ↦ x (run σ f j).1)
    (δ := fun j ↦ δ (pass σ (run σ f j)).2) (fun j ↦ hx _) (fun j ↦ hδ _) n
  rw [hz, hn, run, sub_self, zero_add] at key
  have he' : ∑ j ∈ range n, e j = 0 :=
    (mul_eq_zero.mp key.symm).resolve_left (by positivity)
  have hpass (j : ℕ) (hj : j < n) : c (pass σ (run σ f j)) = !c (run σ f j) :=
    (hc _ (hr.mem_iff.mpr ⟨j, hj, .inl rfl⟩)).2
  have hrun (j : ℕ) (hj : j ≤ n) : c (run σ f j) = c f := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run, (hc _ (hr.mem_iff.mpr ⟨j, hj, .inr rfl⟩)).1, hpass j hj, Bool.not_not,
        ih (by omega)]
  have hcyc (F : Flag M → ℝ) : ∑ j ∈ range n, F (run σ f j) =
      ∑ j ∈ range n, F (run σ f (j + 1)) :=
    (cyclic_sum (fun j ↦ F (run σ f j)) (by rw [hn, run])).symm
  calc
    _ = sign (c f) * (∑ j ∈ range n, e j : ℤ) := by
      rw [sum_filter, hr.sum_strand he, sum_add_distrib,
        hcyc fun g ↦ if x g.1 = 0 ∧ g.2 = s then sign (c g) else 0, ← sum_add_distrib,
        Int.cast_sum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj := mem_range.mp hj
      have hq : (run σ f (j + 1)).2 = (pass σ (run σ f j)).2 + 2 := rfl
      have ht : (pass σ (run σ f j)).1 = (run σ f j).1 := rfl
      rw [hrun _ hj, hpass j hj, hrun _ hj.le, hq, ht]
      simp only [e, h₁, h₂, and_comm (a := x _ = 0)]
      push_cast
      split_ifs <;> cases c f <;> simp [sign]
    _ = 0 := by rw [he']; simp

/-- The signed seam test for winding detects exactly a nonzero period of the lift. -/
theorem winds_iff_displacement (hM : 1 < M) (he : Even M) (hr : D.Runs σ f n)
    (hn : run σ f n = f) (hS : ∀ g ∈ D.strand σ f, D.wall g = false ∧ D.source g = none)
    (hc : D.Valid σ c) {t : Tile M} (hl : Lifted σ (t, 3) f A d b) :
    D.Winds σ (D.strand σ f) ↔ A n ≠ A 0 := by
  refine ⟨?_, fun ha ↦ by_contra fun hw ↦ ha (lift_closed hM he hr hn hS hc hw hl)⟩
  rintro ⟨-, c', hc', hw⟩ ha
  have hp (j : ℕ) : (pass σ (run σ f j)).2 = ex (b j) (d j) := by rw [hl.pass_eq, lift_abs]
  have hz : ∑ j ∈ range n, dir (pass σ (run σ f j)).2 = 0 := by
    have hstep (j : ℕ) : dir (pass σ (run σ f j)).2 = A (j + 1) - A j := by
      rw [hp, (hl.walk j).1, add_sub_cancel_left]
    rw [sum_congr rfl fun j _ ↦ hstep j, sum_range_sub, ha, sub_self]
  rcases hw with hw | hw
  · apply hw
    exact flux_zero hM he hr hn hc' (x := fun u ↦ u.1) (s := 2) (δ := fun q ↦ (dir q).1)
      (by decide) (by decide) (by decide) (fun _ ↦ rfl)
      (by simpa [Prod.fst_sum] using congrArg Prod.fst hz)
  · apply hw
    exact flux_zero hM he hr hn hc' (x := fun u ↦ u.2) (s := 3) (δ := fun q ↦ (dir q).2)
      (by decide) (by decide) (by decide) (fun _ ↦ rfl)
      (by simpa [Prod.snd_sum] using congrArg Prod.snd hz)

private theorem empty_run (σ : Tile M → Bool) (f : Flag M) :
    ∃ n, (empty M).Runs σ f n ∧ run σ f n = f := by
  obtain ⟨n, h⟩ := exists_runs (D := empty M) (σ := σ) (f := f) (fun _ ↦ rfl)
    (.inr fun _ _ ↦ rfl)
  exact ⟨n, h, (h.ends.resolve_left (fun h' ↦ Bool.false_ne_true h'.1)).2.2⟩

private theorem one_lt_size (he : Even M) : 1 < M := by
  have := NeZero.ne M
  obtain ⟨k, hk⟩ := he
  omega

/-- Summing both orientations of a single empty-torus strand gives two exactly in
the winding case. Contractible strands have the ordinary loop fugacity. -/
theorem part_empty (he : Even M) (hc : (empty M).Valid σ c) {S : Finset (Flag M)}
    (hS : S ∈ (empty M).strands σ) :
    (empty M).part lam σ c S = ((if (empty M).Winds σ S then 2 else 2 * cos lam : ℝ) : ℂ) := by
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  obtain ⟨n, hr, hn⟩ := empty_run σ f
  have h0 : lift (f.1, 3) (0, 0) f.2 = f := by rw [lift_abs]; simp [move]
  obtain ⟨A, d, b, hl, -, -⟩ := exists_lifted σ h0
  have hw := winds_iff_displacement (one_lt_size he) he hr hn (fun _ _ ↦ ⟨rfl, rfl⟩) hc hl
  have ht : turning (fun j ↦ right σ (run σ f j)) n = turning b n :=
    sum_congr rfl fun j _ ↦ by rw [hl.right_eq]
  rw [part_eq he hr (fun _ _ ↦ rfl) hc, ht, hw]
  have hs (g : Flag M) : (empty M).slope lam g = 0 := by simp [slope, empty]
  have ha (g : Flag M) : (empty M).amp lam g = 1 := rfl
  simp only [ha, hs, prod_const_one, sub_self, sum_const_zero, add_zero, one_mul]
  by_cases h : A n = A 0
  · rw [ite_eq_right (not_not.mpr h)]
    rcases (hl.loop he hr hn h).turning_eq with e | e <;>
      rw [e] <;> push_cast <;> ring_nf; simp
  · rw [ite_eq_left h, hl.turning_eq_zero he hr hn h]
    simp

/-! ### All orientations of the empty torus -/

private theorem empty_xor {c' : Flag M → Bool} (hc : (empty M).Valid σ c)
    (hc' : (empty M).Valid σ c') {g : Flag M} (hg : g ∈ (empty M).strand σ f) :
    xor (c' g) (c g) = xor (c' f) (c f) := by
  rw [mem_strand] at hg
  induction hg with
  | refl => rfl
  | @tail x y _ hxy ih =>
    rw [← ih]
    rcases hxy with h | ⟨-, rfl⟩
    · change y = pass σ x at h
      rw [h, hc.2, hc'.2]; simp
    · rw [show c (opp x) = !c x from hc.1 x rfl, show c' (opp x) = !c' x from hc'.1 x rfl]
      simp

-- Keep the equality of orientation sums here, before taking the absolute value.
private theorem empty_sum_eq_prod (hc : (empty M).Valid σ c) :
    (∑ u : Flag M → Bool, if (empty M).Valid σ u then
      ∏ f, (empty M).flagWeight lam σ f (u f) else 0) =
      ∏ S ∈ (empty M).strands σ, (empty M).part lam σ c S := by
  let ι := {S // S ∈ (empty M).strands σ}
  have hrep (S : ι) : ∃ f, f ∈ S.val := by
    obtain ⟨f, -, e⟩ := mem_image.mp S.property
    exact ⟨f, e ▸ mem_strand_self⟩
  choose rep hr using hrep
  let str (f : Flag M) : ι := ⟨(empty M).strand σ f, strand_mem _ _ _⟩
  have hstr (f : Flag M) (S : ι) : str f = S ↔ f ∈ S.val := by
    rw [← strand_eq_iff (fun _ ↦ rfl) S.property, Subtype.ext_iff]
  have hp (f : Flag M) : str (pass σ f) = str f :=
    (hstr _ _).mpr (pass_mem (strand_mem _ _ _) mem_strand_self)
  have ho (f : Flag M) : str (opp f) = str f :=
    (hstr _ _).mpr (opp_mem (strand_mem _ _ _) mem_strand_self rfl)
  have hch (S : Finset (Flag M)) : (empty M).choices S = univ :=
    ite_eq_left (fun _ _ ↦ rfl)
  rw [← prod_coe_sort ((empty M).strands σ)]
  simp only [part, hch]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← sum_filter]
  symm
  refine sum_nbij' (fun p f ↦ xor (c f) (p (str f)))
    (fun u S ↦ xor (u (rep S)) (c (rep S))) ?_ (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _, fun f _ ↦ ?_, fun f ↦ ?_⟩
    · change xor (c (opp f)) (p (str (opp f))) = !xor (c f) (p (str f))
      rw [ho, show c (opp f) = !c f from hc.1 f rfl]; simp
    · simp only [hp, hc.2]; simp
  · intro p _
    funext S
    simp only [(hstr _ S).mpr (hr S)]
    cases c (rep S) <;> cases p S <;> rfl
  · intro u hu
    funext f
    simp only [empty_xor hc (mem_filter.mp hu).2 (hr (str f))]
    cases c f <;> cases u f <;> rfl
  · intro p _
    rw [← prod_fiberwise univ str]
    refine prod_congr rfl fun S _ ↦ ?_
    have e : univ.filter (fun f ↦ str f = S) = S.val := by
      ext f; simp [hstr]
    rw [e]
    exact prod_congr rfl fun f hf ↦ by simp only [(hstr f S).mpr hf]

/-- Number of winding loops of the empty torus, detected by the two signed seam counts. -/
def windingCount (σ : Tile M → Bool) : ℕ := #{S ∈ (empty M).strands σ | (empty M).Winds σ S}

/-- With no walls or strings, taking the diameter threshold zero counts precisely
the winding loops. -/
theorem windingCount_eq_passages (σ : Tile M → Bool) :
    windingCount σ = (empty M).passages 0 σ := by
  refine congrArg card (filter_congr fun S hS ↦ ?_)
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  have h : ¬ Small 0 ((empty M).strand σ f) := by
    intro hs
    obtain ⟨a, -, ha, -⟩ := hs f mem_strand_self f mem_strand_self
    exact (not_lt.mpr (abs_nonneg a)) (by simpa using ha)
  refine ⟨fun hw ↦ ⟨h, .inr hw⟩, ?_⟩
  rintro ⟨-, ⟨g, -, hg⟩ | hw⟩
  · simp [empty] at hg
  · exact hw

private theorem loops_empty (σ : Tile M → Bool) :
    (empty M).loops id σ = #((empty M).strands σ) := by
  have h : (empty M).CapLink id σ = (empty M).Link σ := by
    funext f g
    simp [CapLink, empty]
  have e : (empty M).loopOf id σ = (empty M).strand σ := by
    funext f
    rw [loopOf, h, strand]
  rw [loops_eq, e, strands]

/-- Exact orientation sum for a fixed choice of switches. The extra factor is
`(2 / d) ^ windingCount σ` with `d = 2 * cos lam`. -/
theorem orientation_sum_empty (he : Even M) (hcos : 0 < cos lam) (σ : Tile M → Bool) :
    (∑ u : Flag M → Bool, if (empty M).Valid σ u then
      ∏ f, (empty M).flagWeight lam σ f (u f) else 0) =
      (((2 * cos lam) ^ (empty M).loops id σ * (cos lam)⁻¹ ^ windingCount σ : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := flag_orientation he σ
  have hw : (cos lam)⁻¹ ^ windingCount σ =
      ∏ S ∈ (empty M).strands σ, if (empty M).Winds σ S then (cos lam)⁻¹ else 1 := by
    rw [prod_ite, prod_const_one, mul_one, prod_const, windingCount]
  rw [empty_sum_eq_prod hc, hw, loops_empty, ← prod_const, ← prod_mul_distrib,
    Complex.ofReal_prod]
  refine prod_congr rfl fun S hS ↦ ?_
  rw [part_empty he hc hS]
  split_ifs <;> simp [hcos.ne']

/-- The unprojected empty arrow partition is an all-loop sum tilted by the number
of essential components. -/
theorem value_empty_eq_loopMass (he : Even M) (hcos : 0 < cos lam) :
    (empty M).value lam =
      ((switchWeight lam ^ (M ^ 2) *
        (empty M).loopMass lam id (fun σ ↦ (cos lam)⁻¹ ^ windingCount σ) : ℝ) : ℂ) := by
  rw [value_eq, loopMass, mul_sum, Complex.ofReal_sum]
  exact sum_congr rfl fun σ _ ↦ by
    simp only [orientation_sum_empty he hcos, Complex.ofReal_mul, Complex.ofReal_pow]

/-- In units of the empty arrow partition, the winding tilt restores total weight one. -/
theorem sum_capWeight_winding (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    ∑ σ, (empty M).capWeight lam id σ * (cos lam)⁻¹ ^ windingCount σ = 1 := by
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs := switchWeight_pos h₀ (by linarith [pi_pos])
  have hp := mul_pos (pow_pos hs (M ^ 2)) ((empty M).loopMass_pos id h₀ h₁
    (g := fun σ ↦ (cos lam)⁻¹ ^ windingCount σ) (fun _ ↦ by positivity))
  simp only [capWeight, div_mul_eq_mul_div, mul_assoc, ← sum_div, ← mul_sum]
  rw [value_empty_eq_loopMass he hcos, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact div_self hp.ne'

/-- Exact vacuum comparison. The ratio of the capped to the arrow partition is the
reciprocal of the winding moment under the all-loop law. -/
theorem exp_vacuumLog_mul_winding (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    exp (vacuumLog lam M) *
        (empty M).capMean lam id (fun σ ↦ (cos lam)⁻¹ ^ windingCount σ) = 1 := by
  rw [vacuumLog, exp_log ((empty M).sum_capWeight_pos id h₀ h₁), ← sum_capWeight_mul h₀ h₁]
  exact sum_capWeight_winding he h₀ h₁

/-- The all-false switches give zigzags with alternating quarter turns. -/
theorem windingCount_false_pos (he : Even M) :
    0 < windingCount (fun _ : Tile M ↦ false) := by
  let σ (_ : Tile M) := false
  let f : Flag M := ((0, 0), 0)
  refine card_pos.mpr ⟨(empty M).strand σ f, mem_filter.mpr ⟨strand_mem _ _ _, ?_⟩⟩
  obtain ⟨c, hc⟩ := flag_orientation he σ
  obtain ⟨n, hr, hn⟩ := empty_run σ f
  have h0 : lift (f.1, 3) (0, 0) f.2 = f := by rw [lift_abs]; simp [move]
  obtain ⟨A, d, b, hl, -, -⟩ := exists_lifted σ h0
  rw [winds_iff_displacement (one_lt_size he) he hr hn (fun _ _ ↦ ⟨rfl, rfl⟩) hc hl]
  intro ha
  have loop := hl.loop he hr hn ha
  have eq (j : ℕ) : quarter (b (j + 1)) = -quarter (b j) := by
    rw [hl.right_eq, hl.right_eq, ← turn_eq, ← turn_eq, run]
    exact (show ∀ q, turn false (partner false q + 2) = -turn false q by decide) _
  have hz := cyclic_sum (n := n) (fun i ↦ quarter (b i))
    (by simpa using congrArg quarter (loop.per 0).2.2)
  rw [sum_congr rfl fun j _ ↦ eq j, sum_neg_distrib] at hz
  change -turning b n = turning b n at hz
  rcases loop.turning_eq with h | h <;> omega

/-- **The empty loop vacuum is strictly smaller than the empty arrow vacuum.**
The non-strict consequence gives a one-sided comparison with constant one at every size. -/
theorem exp_vacuumLog_lt_one (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) :
    exp (vacuumLog lam M) < 1 := by
  have hcos : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have ht : 1 < (cos lam)⁻¹ := by
    rw [one_lt_inv₀ hcos]
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [pi_pos] : lam ≤ π) h₀
  rw [vacuumLog, exp_log ((empty M).sum_capWeight_pos id h₀ h₁)]
  refine lt_of_lt_of_eq ?_ (sum_capWeight_winding he h₀ h₁)
  refine sum_lt_sum (fun σ _ ↦ le_mul_of_one_le_right (capWeight_nonneg h₀ h₁ id σ)
    (one_le_pow₀ ht.le)) ⟨fun _ ↦ false, mem_univ _, ?_⟩
  exact lt_mul_of_one_lt_right ((empty M).capWeight_pos id h₀ h₁ _)
    (one_lt_pow₀ ht (windingCount_false_pos he).ne')

/-! ### Reverse comparison from winding tails -/

variable {C : ℝ}

/-- Tightness under the winding tilt suffices for a reverse bound. On even tori with
`k = 0` this is the lower bound by the probability of no winding under that law. -/
theorem le_exp_vacuumLog_of_tilted_mass (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (k : ℕ)
    (hm : C ≤ ∑ σ with windingCount σ ≤ k,
      (empty M).capWeight lam id σ * (cos lam)⁻¹ ^ windingCount σ) :
    C * cos lam ^ k ≤ exp (vacuumLog lam M) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hc.le k)).trans ?_
  rw [sum_mul, vacuumLog, exp_log ((empty M).sum_capWeight_pos id h₀ h₁)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun σ : Tile M → Bool ↦ windingCount σ ≤ k) univ)
    (fun σ _ _ ↦ capWeight_nonneg h₀ h₁ id σ))
  refine sum_le_sum fun σ hσ ↦ ?_
  have hl := pow_le_pow_of_le_one hc.le (cos_le_one lam) (mem_filter.mp hσ).2
  refine (mul_le_mul_of_nonneg_left hl (mul_nonneg (capWeight_nonneg h₀ h₁ id σ)
    (by positivity))).trans_eq ?_
  rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_pos hc _).ne', mul_one]

private theorem le_exp_vacuumLog_of_moment (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hm : (empty M).capMean lam id (fun σ ↦ (cos lam)⁻¹ ^ windingCount σ) ≤ C) :
    1 / C ≤ exp (vacuumLog lam M) := by
  have h : 1 ≤ exp (vacuumLog lam M) * C :=
    (exp_vacuumLog_mul_winding he h₀ h₁).symm.trans_le
      (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  exact (div_le_iff₀ (pos_of_mul_pos_right (one_pos.trans_le h) (exp_pos _).le)).mpr h

/-- A tail estimate under the all-loop law gives a size-independent reverse comparison.
The rate includes exactly the winding tilt and an extra geometric summability margin. -/
theorem le_exp_vacuumLog_of_winding_tail (he : Even M) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3)
    (hC : 0 ≤ C) (ht : ∀ k : ℕ,
      (empty M).capMean lam id (fun σ ↦ if k ≤ windingCount σ then 1 else 0) ≤
        C * exp (-((log ((cos lam)⁻¹) + log 2) * k))) :
    1 / (2 * C) ≤ exp (vacuumLog lam M) := by
  have hc : 0 < cos lam := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  apply le_exp_vacuumLog_of_moment he h₀ h₁
  have h := capMean_exp_le_of_tail h₀ h₁ hC (windingCount (M := M)) (log ((cos lam)⁻¹)) ht
  simpa only [mul_comm (log ((cos lam)⁻¹)), exp_nat_mul, exp_log (inv_pos.mpr hc)] using h

/-- A cover of the two seams with at most `N` patches and the indicated single-patch
tails suffices for a two-sided comparison. The constants do not depend on the side length,
and no joint tail estimate or independence assumption is required. -/
theorem vacuum_bounds_of_patch_tails {ι : Type*} [Fintype ι] {N r : ℕ}
    {P : ι → PassagePatch M} (h : (empty M).PassageCover r P) (he : Even M)
    (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) (hN : Fintype.card ι ≤ N) (hC : 0 ≤ C)
    (ht : ∀ i (k : ℕ), (empty M).capMean lam id
      (fun σ ↦ if k ≤ (empty M).patchCount (P i) σ then 1 else 0) ≤
        C * exp (-((PassageCover.rate lam 4 N + log 2) * k))) :
    1 / (N * (2 * C)) ≤ exp (vacuumLog lam M) ∧ exp (vacuumLog lam M) < 1 := by
  refine ⟨le_exp_vacuumLog_of_moment he h₀ h₁ ?_, exp_vacuumLog_lt_one he h₀ h₁⟩
  have h' : (empty M).PassageCover 0 P :=
    ⟨fun f hf ↦ by simp [empty] at hf, h.vertical, h.horizontal⟩
  have hm := h'.moment_le (cap := id) h₀ h₁ (by norm_num : (0 : ℝ) < 4) hN
    (mul_nonneg two_pos.le hC) (fun i ↦ (empty M).patchCount (P i)) (fun _ _ ↦ le_rfl)
    (fun i ↦ capMean_exp_le_of_tail h₀ h₁ hC _ _ (ht i))
  refine (capMean_mono h₀ h₁ id (fun σ ↦ ?_)).trans hm
  have hc := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
  rw [cos_pi_div_three] at hc
  have hs := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hd : (cos lam)⁻¹ ≤ 2 / sin lam := by
    rw [← one_div, div_le_div_iff₀ (by linarith) hs]
    linarith [sin_le_one lam]
  rw [windingCount_eq_passages, div_self (by norm_num : (4 : ℝ) ≠ 0), one_mul, rpow_natCast]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hd _

end Diagram
end StatMech.Tiles
