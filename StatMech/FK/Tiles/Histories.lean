module

public import StatMech.FK.Tiles.FiniteCover
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating reflected markers by perturbing the cuts

For a fixed list of axes each copy is specified by its starting point and the cuts where
it was reflected. Its time coordinate is affine in the cuts. At the last cut where two
copies made different choices, their coefficients differ. When the choices agree, it
suffices that the starting points do not lie on either common diagonal.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace StatMech.Tiles.AxisHistory

variable {d : ℕ}

/-- A vertical cut reflects the abscissa, a horizontal one the ordinate.
The unreflected copy stays put. -/
def step (vertical reflected : Bool) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if reflected then
    if vertical then (2 * c - p.1, p.2) else (p.1, 2 * c - p.2)
  else p

/-- Position after the cuts in increasing index order. The flag at each cut records
whether this copy was reflected there. -/
def position : {d : ℕ} → (Fin d → Bool) → (Fin d → Bool) → (Fin d → ℝ) → ℝ × ℝ → ℝ × ℝ
  | 0, _, _, _, p => p
  | n + 1, v, r, c, p =>
    step (v (Fin.last n)) (r (Fin.last n)) (c (Fin.last n))
      (position (Fin.init v) (Fin.init r) (Fin.init c) p)

/-- The intercept of the slope-one line through a copy. -/
def time (v r : Fin d → Bool) (c : Fin d → ℝ) (p : ℝ × ℝ) : ℝ :=
  (position v r c p).2 - (position v r c p).1

theorem continuous_position {X : Type*} [TopologicalSpace X] (v r : Fin d → Bool)
    {c : X → Fin d → ℝ} {p : X → ℝ × ℝ} (hc : Continuous c) (hp : Continuous p) :
    Continuous fun x ↦ position v r (c x) (p x) := by
  induction d with
  | zero => exact hp
  | succ n ih =>
    have hc' : Continuous fun x ↦ Fin.init (c x) :=
      continuous_pi fun i ↦ (continuous_apply i.castSucc).comp hc
    have hq := ih (Fin.init v) (Fin.init r) hc'
    have hl := (continuous_apply (Fin.last n)).comp hc
    simp only [position, step]
    split_ifs
    · exact ((continuous_const.mul hl).sub hq.fst).prodMk hq.snd
    · exact hq.fst.prodMk ((continuous_const.mul hl).sub hq.snd)
    · exact hq

private theorem position_zero (v r : Fin d → Bool) : position v r 0 0 = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [position, show Fin.init (0 : Fin (n + 1) → ℝ) = 0 from rfl, ih]
    unfold step
    split_ifs <;> simp

private theorem position_add_smul (v r : Fin d → Bool) (c e : Fin d → ℝ) (a : ℝ)
    (p q : ℝ × ℝ) :
    position v r (c + a • e) (p + a • q) = position v r c p + a • position v r e q := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [position, show Fin.init (c + a • e) = Fin.init c + a • Fin.init e from rfl,
      ih, step]
    split_ifs <;> ext <;> simp <;> ring

private theorem time_add_smul (v r : Fin d → Bool) (c e : Fin d → ℝ) (a : ℝ) (p q : ℝ × ℝ) :
    time v r (c + a • e) (p + a • q) = time v r c p + a * time v r e q := by
  simp only [time, position_add_smul, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    smul_eq_mul]
  ring

/-- Linear part of the time coordinate in the independent cut positions. -/
def timeLinear (v r : Fin d → Bool) : (Fin d → ℝ) →L[ℝ] ℝ where
  toFun c := time v r c 0
  map_add' c e := by simpa using time_add_smul v r c e 1 0 0
  map_smul' a e := by
    have hz : time v r 0 0 = 0 := by simp [time, position_zero]
    simpa [hz] using time_add_smul v r 0 e a 0 0
  cont := by
    have h := continuous_position v r (continuous_id' (X := Fin d → ℝ))
      (continuous_const (y := (0 : ℝ × ℝ)))
    exact h.snd.sub h.fst

theorem time_affine (v r : Fin d → Bool) (c : Fin d → ℝ) (p : ℝ × ℝ) :
    time v r c p = timeLinear v r c + time v r 0 p := by
  change time v r c p = time v r c 0 + time v r 0 p
  simpa using time_add_smul v r c 0 1 0 p

/-- Neither diagonal through one marker contains the other. -/
def Apart (p q : ℝ × ℝ) : Prop :=
  p.2 - p.1 ≠ q.2 - q.1 ∧ p.2 + p.1 ≠ q.2 + q.1

theorem Apart.after_step {p q : ℝ × ℝ} (h : Apart p q) (v r : Bool) (c : ℝ) :
    Apart (step v r c p) (step v r c q) := by
  rcases h with ⟨hm, hp⟩
  cases r
  · exact ⟨hm, hp⟩
  cases v <;> simp only [Apart, step, ↓reduceIte, Bool.false_eq_true] <;>
    constructor <;> intro he
  all_goals first | exact hp (by linarith) | exact hm (by linarith)

theorem Apart.after_cuts {p q : ℝ × ℝ} (h : Apart p q) (v r : Fin d → Bool) (c : Fin d → ℝ) :
    Apart (position v r c p) (position v r c q) := by
  induction d with
  | zero => exact h
  | succ n ih =>
    rw [position, position]
    exact (ih _ _ _).after_step _ _ _

/-- At the last differing cut the coefficients of the slope-one intercept differ.
The unit vector at that cut isolates the coefficient, even after later reflections. -/
theorem exists_last_difference (v r s : Fin d → Bool) (hne : r ≠ s) :
    ∃ i, r i ≠ s i ∧ (∀ j, i < j → r j = s j) ∧
      Apart (position v r (Pi.single i 1) 0) (position v s (Pi.single i 1) 0) := by
  induction d with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    by_cases hl : r (Fin.last n) = s (Fin.last n)
    · have hi : Fin.init r ≠ Fin.init s :=
        fun h ↦ hne (funext (Fin.lastCases hl fun i ↦ congrFun h i))
      obtain ⟨i, he, ha, hp⟩ := ih (Fin.init v) (Fin.init r) (Fin.init s) hi
      refine ⟨i.castSucc, he, ?_, ?_⟩
      · intro j
        cases j using Fin.lastCases with
        | last => exact fun _ ↦ hl
        | cast j => exact fun h ↦ ha j h
      rw [position, position, hl]
      apply Apart.after_step
      simpa only [Pi.single, Fin.init_update_castSucc,
        show Fin.init (0 : Fin (n + 1) → ℝ) = 0 from rfl] using hp
    refine ⟨Fin.last n, hl, fun j h ↦ (not_lt_of_ge (Fin.le_last j) h).elim, ?_⟩
    simp only [position, Pi.single, Fin.init_update_last, Function.update_self,
      show Fin.init (0 : Fin (n + 1) → ℝ) = 0 from rfl, position_zero]
    cases hr : r (Fin.last n) <;> cases hs : s (Fin.last n) <;> cases v (Fin.last n) <;>
      simp [hr, hs, Apart, step] at hl ⊢

theorem timeLinear_ne (v r s : Fin d → Bool) (hne : r ≠ s) :
    timeLinear v r ≠ timeLinear v s := by
  obtain ⟨i, _, _, hp⟩ := exists_last_difference v r s hne
  exact fun h ↦ hp.1 (DFunLike.congr_fun h (Pi.single i 1))

variable {X ι : Type*} [MetricSpace X] [Finite ι]

/-- Perturb a feasible schedule by less than `ε` so that every pair of copies has
a positive common time separation `δ`. The separation and the original open conditions
persist on a joint neighborhood of the probe and the cuts. Equal histories need only
the two initial diagonal inequalities, and different histories can start identically. -/
theorem exists_separated_cuts (v : Fin d → Bool) (r : ι → Fin d → Bool) (p : ι → X → ℝ × ℝ)
    (hp : ∀ i, Continuous (p i)) {x : X} {c : Fin d → ℝ}
    (ha : ∀ i j, i ≠ j → r i = r j → Apart (p i x) (p j x))
    {U : Set (X × (Fin d → ℝ))} (ho : IsOpen U) (hu : (x, c) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Fin d → ℝ, dist c' c < ε ∧ ∃ δ > (0 : ℝ),
      {z | z ∈ U ∧ ∀ i j, i ≠ j →
        δ < |time v (r i) z.2 (p i z.1) - time v (r j) z.2 (p j z.1)|} ∈ 𝓝 (x, c') := by
  let J := {ij : ι × ι // r ij.1 ≠ r ij.2}
  let L := fun ij : J ↦ timeLinear v (r ij.val.1) - timeLinear v (r ij.val.2)
  have hL : ∀ ij, L ij ≠ 0 := fun ij ↦ sub_ne_zero.mpr (timeLinear_ne v _ _ ij.property)
  let b := fun i y ↦ time v (r i) 0 (p i y)
  have hb (i) : Continuous (b i) := by
    have h := continuous_position v (r i) (continuous_const (y := (0 : Fin d → ℝ))) (hp i)
    exact h.snd.sub h.fst
  obtain ⟨c', hc', hg⟩ := CutTemplate.exists_generic_cuts ho hu L hL
    (fun ij y ↦ b ij.val.2 y - b ij.val.1 y) (fun ij ↦ (hb _).sub (hb _)) hε
  obtain ⟨hu', hne⟩ := mem_of_mem_nhds hg
  let t := fun i (z : X × (Fin d → ℝ)) ↦ time v (r i) z.2 (p i z.1)
  have ht (i) : Continuous (t i) := by
    have h := continuous_position v (r i) (continuous_snd (X := X)) ((hp i).comp continuous_fst)
    exact h.snd.sub h.fst
  have hd (i j) (hij : i ≠ j) : t i (x, c') ≠ t j (x, c') := by
    by_cases he : r i = r j
    · dsimp only [t]
      rw [he]
      exact ((ha i j hij he).after_cuts v (r j) c').1
    intro heq
    apply hne ⟨(i, j), he⟩
    change timeLinear v (r i) c' - timeLinear v (r j) c' =
      time v (r j) 0 (p j x) - time v (r i) 0 (p i x)
    dsimp only [t] at heq
    rw [time_affine, time_affine v (r j)] at heq
    linarith only [heq]
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ < |t i (x, c') - t j (x, c')| :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun hij ↦
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hd i j hij))))
  obtain ⟨δ, hδ, hsmall⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨c', hc', δ, hδ, ?_⟩
  change ∀ᶠ z in 𝓝 (x, c'), z ∈ U ∧ ∀ i j, i ≠ j → δ < |t i z - t j z|
  exact Filter.Eventually.and (ho.mem_nhds hu') (eventually_all.mpr fun i ↦
    eventually_all.mpr fun j ↦ eventually_all.mpr fun hij ↦
      (isOpen_lt continuous_const ((ht i).sub (ht j)).abs).mem_nhds (hsmall i j hij))

/-- One perturbation works even for the entire inventory of original markers paired
with all possible reflection histories. In particular, the successful copies are
separated from the unsuccessful ones as well as from each other. -/
theorem exists_all_separated_cuts (v : Fin d → Bool) (p : ι → X → ℝ × ℝ)
    (hp : ∀ i, Continuous (p i)) {x : X} {c : Fin d → ℝ}
    (ha : ∀ i j, i ≠ j → Apart (p i x) (p j x))
    {U : Set (X × (Fin d → ℝ))} (ho : IsOpen U) (hu : (x, c) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : Fin d → ℝ, dist c' c < ε ∧ ∃ δ > (0 : ℝ),
      {z | z ∈ U ∧ ∀ i j (r s : Fin d → Bool), i ≠ j ∨ r ≠ s →
        δ < |time v r z.2 (p i z.1) - time v s z.2 (p j z.1)|} ∈ 𝓝 (x, c') := by
  obtain ⟨c', hc', δ, hδ, hg⟩ := exists_separated_cuts v
    (fun ir : ι × (Fin d → Bool) ↦ ir.2) (fun ir ↦ p ir.1) (fun ir ↦ hp ir.1)
    (fun ir js hne he ↦ ha _ _ (fun h ↦ hne (Prod.ext h he))) ho hu hε
  refine ⟨c', hc', δ, hδ, mem_of_superset hg fun z hz ↦ ⟨hz.1, ?_⟩⟩
  intro i j r s hne
  apply hz.2 (i, r) (j, s)
  exact fun h ↦ hne.elim (fun e ↦ e (congrArg Prod.fst h)) (fun e ↦ e (congrArg Prod.snd h))

end StatMech.Tiles.AxisHistory
