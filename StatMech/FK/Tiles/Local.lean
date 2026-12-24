module

public import StatMech.FK.Tiles.ArcTips
import Mathlib.Tactic.LinearCombination

/-!
# The bound for one strand

* `Diagram.localFactor_eq`: the local factor of a choice of switches is a product over the strands.
* `Diagram.norm_part_le`: the bound for one strand of a regular diagram.
-/
@[expose] public section
noncomputable section
open Finset Real Classical
namespace StatMech.Tiles

variable {M : ℕ} [NeZero M]

namespace Diagram

variable (D : Diagram M) (lam : ℝ) (r : ℕ) (σ : Tile M → Bool) (S : Finset (Flag M))

/-- The strand is a small arc over the mark after `f`. -/
def Over (f : Flag M) : Prop := Small r S ∧ ∃ a b : ℕ, a < r ∧ b < r ∧ along f (-a) ∈ S ∧
  along f (b + 1) ∈ S ∧ D.wall (along f (-a)) ∧ D.wall (along f (b + 1))

/-- The strand is a small arc around a tip. -/
def AtTip : Prop := Small r S ∧ ∃ f ∈ S, ∃ g ∈ S, D.wall f ∧ D.wall g ∧ f.2 ≠ g.2

/-- The strand is large, and it meets a wall or a string or winds around the torus. -/
def Passes : Prop := ¬Small r S ∧ ((∃ f ∈ S, D.wall f ∨ D.string f ≠ 0) ∨ D.Winds σ S)

/-- The strand has a factor `2 cos lam`: a closed strand, or a small arc without a mark whose left
end is high. -/
def Counted : Prop := ((∀ f ∈ S, D.wall f = false ∧ D.source f = none) ∧ ¬D.Passes r σ S) ∨
  Small r S ∧ (∀ f ∈ S, D.source f = none) ∧ ∃ f ∈ S, ∃ k : ℤ, 0 < k ∧ k < r ∧ along f k ∈ S ∧
    D.wall f ∧ D.wall (along f k) ∧ D.high f ∧ ∀ i : ℕ, i < k → ¬D.Mark (along f i)

/-- The local factor of one strand. -/
def strandFactor : ℝ :=
  (∏ f with D.Mark f, if D.Over r S f then arcWeight lam (D.drop lam f) else 1) *
    (if D.AtTip r S then cos lam / sin lam else 1) *
    ∏ v with D.Point v, if D.Around r S v then |cos (lam + D.charge v)| / cos lam else 1

variable {D lam r σ S} {f : Flag M}

private theorem pow_card {ι : Type*} (s : Finset ι) (p : ι → Prop) (x : ℝ) :
    x ^ #{i ∈ s | p i} = ∏ i ∈ s, if p i then x else 1 := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

theorem localFactor_eq : D.localFactor lam r σ = ∏ S ∈ D.strands σ, D.strandFactor lam r S := by
  have e₁ : ∀ f, D.arcsOver r σ f = #{S ∈ D.strands σ | D.Over r S f} := fun _ ↦
    congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
  have e₂ : D.arcsAtTips r σ = #{S ∈ D.strands σ | D.AtTip r S} :=
    congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
  have e₃ : ∀ v, D.loopsAround r σ v = #{S ∈ D.strands σ | D.Around r S v} := fun _ ↦
    congrArg card (filter_congr fun _ _ ↦ Iff.rfl)
  simp only [strandFactor, prod_mul_distrib]
  rw [prod_comm, prod_comm (s := D.strands σ) (t := univ.filter D.Point), ← pow_card]
  simp only [← pow_card, localFactor, e₁, e₂, e₃]

theorem strandFactor_eq_one (h₁ : ∀ f, D.Mark f → ¬D.Over r S f) (h₂ : ¬D.AtTip r S)
    (h₃ : ∀ v, D.Point v → ¬D.Around r S v) : D.strandFactor lam r S = 1 := by
  rw [strandFactor, prod_eq_one fun f hf ↦ ite_eq_right (h₁ f (mem_filter.1 hf).2),
    ite_eq_right h₂, prod_eq_one fun v hv ↦ ite_eq_right (h₃ v (mem_filter.1 hv).2), mul_one,
    mul_one]

theorem strandFactor_of_not_small (h : ¬Small r S) : D.strandFactor lam r S = 1 :=
  strandFactor_eq_one (fun _ _ h' ↦ h h'.1) (fun h' ↦ h h'.1) fun _ _ h' ↦ h h'.1

omit [NeZero M] in
private theorem not_over (h : ∀ f ∈ S, D.wall f = false) (f : Flag M) : ¬D.Over r S f := by
  rintro ⟨-, a, b, -, -, h₁, -, h₂, -⟩
  rw [h _ h₁] at h₂; exact absurd h₂ (by simp)

omit [NeZero M] in
private theorem not_atTip (h : ∀ f ∈ S, D.wall f = false) : ¬D.AtTip r S := by
  rintro ⟨-, f, h₁, g, -, h₂, -⟩
  rw [h _ h₁] at h₂; exact absurd h₂ (by simp)

omit [NeZero M] in
private theorem not_around (hf : f ∈ S) (h : D.wall f = true) (v : Tile M) :
    ¬D.Around r S v := fun h' ↦ by
  rw [(h'.2.1 f hf).1] at h; exact absurd h (by simp)

omit [NeZero M] in
private theorem near_of_small (h : Small r S) {f g : Flag M} (hf : f ∈ S) (hg : g ∈ S) :
    Near (4 * r) f.1 g.1 := by
  obtain ⟨a, b, ha, hb, e⟩ := h f hf g hg
  exact ⟨a, b, by push_cast; omega, by push_cast; omega, e⟩

/-- A strand with a marked step has no local factor. -/
private theorem strandFactor_of_source (hD : D.Regular r) (hf : f ∈ S) (hs : D.source f ≠ none) :
    D.strandFactor lam r S = 1 := by
  have key : Small r S → ∀ g ∈ S, D.wall g = false := fun h g hg ↦
    (hD.source_far f g hs (near_of_small h hf hg)).1
  refine strandFactor_eq_one (fun g _ h ↦ not_over (key h.1) g h) (fun h ↦ not_atTip (key h.1) h)
    fun v hv h ↦ ?_
  obtain ⟨-, a, b, ha, hb, e⟩ := h.2.1 f hf
  have := hD.pos
  rw [abs_le] at ha hb
  exact hs (hD.point_wall v f hv a b (by omega) (by omega) (by omega) (by omega) e).2

namespace SmallArc

variable {A : ℕ → ℤ × ℤ} {d : ℕ → Fin 4} {b : ℕ → Bool} {n : ℕ} {k : ℤ}

theorem wall_left (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) {x : Flag M}
    (hx : x ∈ D.strand σ f) (hw : D.wall x = true) : x = f ∨ x = along f k := by
  have := (h.runs.wall_iff h.reg.wall_opp h.wall hx).1 hw
  rwa [(h.ends.resolve_right fun h' ↦ by
    rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2] at this

theorem wall_tip (h : D.SmallArc r σ f A d b n k) (hd : d n = 3) {x : Flag M}
    (hx : x ∈ D.strand σ f) (hw : D.wall x = true) : x = f ∨ x = opp (along f k) := by
  have := (h.runs.wall_iff h.reg.wall_opp h.wall hx).1 hw
  rwa [(h.ends.resolve_left fun h' ↦ by
    rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2] at this

/-- The marks below an arc are between its ends. -/
theorem over_iff (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) (hk : 0 < k) {m : Flag M} :
    D.Over r (D.strand σ f) m ↔ ∃ i : ℕ, i < k ∧ m = along f i := by
  have hkr := h.abs_lt
  have hM := h.reg.size
  rw [_root_.abs_lt] at hkr
  have e := (h.ends.resolve_right fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  constructor
  · rintro ⟨-, a, b', ha, hb, h₁, h₂, w₁, w₂⟩
    have hm : m = along (along m (-a)) a := by rw [along_add, neg_add_cancel, along_zero]
    have hm' : along m (b' + 1) = along (along m (-a)) (a + b' + 1) := by
      rw [along_add]; congr 1; ring
    rcases h.wall_left hd h₁ w₁ with e₁ | e₁ <;> rcases h.wall_left hd h₂ w₂ with e₂ | e₂ <;>
      rw [e₁] at hm hm' <;> rw [e₂] at hm'
    · have := along_inj ((along_zero f).trans hm') (by rw [_root_.abs_lt]; omega)
      omega
    · have := along_inj hm' (by rw [_root_.abs_lt]; omega)
      exact ⟨a, by omega, hm⟩
    · rw [along_add] at hm'
      have := along_inj ((along_zero f).trans hm') (by rw [_root_.abs_lt]; omega)
      omega
    · have := along_inj ((along_zero _).trans hm') (by rw [_root_.abs_lt]; omega)
      omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨h.small, i, (k - i - 1).toNat, by omega, by omega, ?_⟩
    have e₁ : along (along f i) (-i) = f := by rw [along_add, add_neg_cancel, along_zero]
    have e₂ : along (along f i) ((k - i - 1).toNat + 1) = along f k := by
      rw [along_add]; congr 1; omega
    rw [e₁, e₂]
    exact ⟨mem_strand_self, e ▸ h.runs.last_mem, h.wall, h.wall_last⟩

theorem strandFactor_left (h : D.SmallArc r σ f A d b n k) (hd : d n = 1) :
    D.strandFactor lam r (D.strand σ f) =
      ∏ f' with D.Mark f', if D.Over r (D.strand σ f) f' then arcWeight lam (D.drop lam f')
        else 1 := by
  have h₂ : ¬D.AtTip r (D.strand σ f) := by
    rintro ⟨-, x, hx, y, hy, w₁, w₂, hne⟩
    rcases h.wall_left hd hx w₁ with rfl | rfl <;> rcases h.wall_left hd hy w₂ with rfl | rfl <;>
      exact hne rfl
  rw [strandFactor, ite_eq_right h₂,
    prod_eq_one fun v _ ↦ ite_eq_right (not_around mem_strand_self h.wall v), mul_one, mul_one]

theorem strandFactor_tip (h : D.SmallArc r σ f A d b n k) (hd : d n = 3) :
    D.strandFactor lam r (D.strand σ f) = cos lam / sin lam := by
  have hM := h.reg.size
  have e := (h.ends.resolve_left fun h' ↦ by rw [hd] at h'; exact absurd h'.2.1 (by decide)).2.2
  have hq : ∀ q : Fin 4, q ≠ q + 2 := by decide
  have h₁ : D.AtTip r (D.strand σ f) := ⟨h.small, f, mem_strand_self, _, e ▸ h.runs.last_mem,
    h.wall, by rw [h.reg.wall_opp]; exact h.wall_last, hq f.2⟩
  have h₂ : ∀ m, ¬D.Over r (D.strand σ f) m := by
    rintro m ⟨-, a, b', ha, hb, m₁, m₂, w₁, w₂⟩
    have key : along m (-a) = along m (b' + 1) := by
      rcases h.wall_tip hd m₁ w₁ with e₁ | e₁ <;> rcases h.wall_tip hd m₂ w₂ with e₂ | e₂
      · rw [e₁, e₂]
      · have g₁ : m.2 = f.2 := by have := congrArg Prod.snd e₁; exact this
        have g₂ : m.2 = f.2 + 2 := by have := congrArg Prod.snd e₂; exact this
        exact absurd (g₁.symm.trans g₂) (hq f.2)
      · have g₁ : m.2 = f.2 + 2 := by have := congrArg Prod.snd e₁; exact this
        have g₂ : m.2 = f.2 := by have := congrArg Prod.snd e₂; exact this
        exact absurd (g₂.symm.trans g₁) (hq f.2)
      · rw [e₁, e₂]
    have := along_inj key (by rw [_root_.abs_lt]; omega)
    omega
  rw [strandFactor, ite_eq_left h₁, prod_eq_one fun m _ ↦ ite_eq_right (h₂ m), one_mul,
    prod_eq_one fun v _ ↦ ite_eq_right (not_around mem_strand_self h.wall v), mul_one]

end SmallArc

/-- **The bound for one strand.** -/
theorem norm_part_le (hD : D.Regular r) (h₀ : 0 < lam) (h₁ : lam ≤ π / 3) {c : Flag M → Bool}
    (hc : D.Valid σ c) (hS : S ∈ D.strands σ) : ‖D.part lam σ c S‖ ≤
      (if D.Counted r σ S then 2 * cos lam else 1) *
        (2 / sin lam) ^ (if D.Passes r σ S then 1 else 0) * D.strandFactor lam r S := by
  have hsin : 0 < sin lam := sin_pos_of_pos_of_lt_pi h₀ (by linarith [pi_pos])
  have hcos : 1 ≤ 2 * cos lam := by
    have := cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [pi_pos]) h₁
    rw [cos_pi_div_three] at this
    linarith
  have hlam : lam < π / 2 := by linarith [pi_pos]
  have hone : 1 ≤ 2 / sin lam := by rw [le_div_iff₀ hsin]; linarith [sin_le_one lam]
  have hC : 1 ≤ if D.Counted r σ S then 2 * cos lam else 1 := by split_ifs <;> linarith
  have hpos : 0 ≤ cos lam / sin lam := div_nonneg (by linarith) hsin.le
  by_cases hs : ∃ f ∈ S, D.source f ≠ none
  · obtain ⟨f, hf, hs'⟩ := hs
    rw [strandFactor_of_source hD hf hs', mul_one, norm_part_le_of_source hsin.le ⟨f, hf, hs'⟩]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    by_cases hw : ∃ g ∈ S, D.wall g = true
    · obtain ⟨g, hg, hw⟩ := hw
      have hP : D.Passes r σ S := ⟨fun h ↦ by
        rw [(hD.source_far f g hs' (near_of_small h hf hg)).1] at hw
        exact absurd hw (by simp), .inl ⟨g, hg, .inl hw⟩⟩
      rw [ite_eq_left hP, pow_one, ← (strand_eq_iff hD.wall_opp hS).2 hg]
      obtain ⟨n, hn⟩ := exists_runs (σ := σ) hD.wall_opp (.inl hw)
      rw [prod_amp_arc hD hsin hn hw, div_le_div_iff₀ (by positivity) hsin]
      linarith
    · push Not at hw
      rw [prod_eq_one fun g hg ↦ by simp [amp, hw g hg]]
      exact one_le_pow₀ hone
  push Not at hs
  by_cases hw : ∃ f ∈ S, D.wall f = true
  · obtain ⟨f, hf, hw⟩ := hw
    obtain rfl := ((strand_eq_iff hD.wall_opp hS).2 hf).symm
    by_cases hsm : Small r (D.strand σ f)
    · rw [ite_eq_right fun h : D.Passes r σ _ ↦ h.1 hsm, pow_zero, mul_one]
      obtain ⟨A, d, b, n, k, h⟩ := exists_smallArc hD hw hs hsm
      rcases h.ends with ⟨-, hd, -⟩ | ⟨-, hd, -⟩
      · obtain ⟨f', A', d', b', n', k', e, h', hd', hk⟩ := h.exists_left hd
        rw [← e] at hC hsm hs ⊢
        rw [h'.strandFactor_left hd']
        rcases h'.norm_part_left h₀ hlam hd' hk hc with ⟨i, hi, hm, key⟩ | ⟨hno, key⟩ <;> rw [key]
        · rw [prod_eq_single (along f' i) (fun m hm' hne ↦ ?_) fun h ↦
            absurd (mem_filter.2 ⟨mem_univ _, hm⟩) h,
          ite_eq_left ((h'.over_iff hd' hk).2 ⟨i, hi, rfl⟩)]
          · refine le_mul_of_one_le_left ?_ hC
            unfold arcWeight; positivity
          · refine ite_eq_right fun ho ↦ ?_
            obtain ⟨j, hj, rfl⟩ := (h'.over_iff hd' hk).1 ho
            have hkr := h'.abs_lt
            rw [abs_lt] at hkr
            have hij : (j : ℤ) - i ≠ 0 := fun h ↦ hne (by rw [show (j : ℤ) = i by omega])
            have := hD.mark_mark _ hm _ hij (by rw [abs_le]; omega)
            rw [along_add, add_sub_cancel] at this
            exact this (mem_filter.1 hm').2
        · rw [prod_eq_one fun m hm ↦ ite_eq_right fun ho ↦ ?_, mul_one]
          · split_ifs with hh hct
            · exact le_rfl
            · refine absurd (.inr ⟨hsm, hs, f', mem_strand_self, k', hk, ?_, ?_, h'.wall,
                h'.wall_last, hh, hno⟩) hct
              · have := h'.abs_lt
                rw [abs_lt] at this; omega
              · have := h'.runs.last_mem
                rwa [(h'.ends.resolve_right fun h'' ↦ by
                  rw [hd'] at h''; exact absurd h''.2.1 (by decide)).2.2] at this
            · exact hcos
            · exact le_rfl
          · obtain ⟨j, hj, rfl⟩ := (h'.over_iff hd' hk).1 ho
            exact hno j hj (mem_filter.1 hm).2
      · rw [h.norm_part_tip h₀ hlam hd hc, h.strandFactor_tip hd]
        exact le_mul_of_one_le_left hpos hC
    · have hP : D.Passes r σ (D.strand σ f) := ⟨hsm, .inl ⟨f, hf, .inl hw⟩⟩
      obtain ⟨n, hn⟩ := exists_runs (σ := σ) hD.wall_opp (.inl hw)
      rw [strandFactor_of_not_small hsm, mul_one, ite_eq_left hP, pow_one,
        norm_part_arc hD hsin hn hw hs hc]
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
      rw [div_le_div_iff_of_pos_right hsin]
      exact (abs_cos_le_one _).trans (by norm_num)
  · push Not at hw
    have hw : ∀ f ∈ S, D.wall f = false := fun f hf ↦ by simpa using hw f hf
    have hS' : ∀ f ∈ S, D.wall f = false ∧ D.source f = none := fun f hf ↦ ⟨hw f hf, hs f hf⟩
    obtain ⟨f, -, rfl⟩ := mem_image.1 hS
    by_cases hsm : Small r (D.strand σ f)
    · have hP : ¬D.Passes r σ (D.strand σ f) := fun h ↦ h.1 hsm
      obtain ⟨A, d, b, n, h⟩ := exists_smallLoop hD hS' hsm
      rw [ite_eq_right hP, pow_zero, mul_one, ite_eq_left (.inl ⟨hS', hP⟩),
        h.norm_part (by linarith) hc, strandFactor, ite_eq_right (not_atTip hw),
        prod_eq_one fun m _ ↦ ite_eq_right (not_over hw m), one_mul, one_mul]
      refine le_of_eq (congrArg _ (prod_congr rfl fun v _ ↦ ?_))
      split_ifs <;> simp
    · rw [strandFactor_of_not_small hsm, mul_one]
      by_cases hP : D.Passes r σ (D.strand σ f)
      · obtain ⟨n, hn⟩ := exists_runs (σ := σ) hD.wall_opp (.inr hw)
        have hback : run σ f n = f := by
          rcases hn.ends with ⟨h, -⟩ | ⟨-, -, h⟩
          · rw [hw f mem_strand_self] at h; exact absurd h (by simp)
          · exact h
        rw [ite_eq_left hP, pow_one, norm_part_closed hD hn hback hS' hc]
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
        rw [le_div_iff₀ hsin]
        have := abs_cos_le_one (lam / 4 * StatMech.Tiles.turning (fun j ↦ right σ (run σ f j)) n +
          ∑ j ∈ range n, D.string (pass σ (run σ f j)))
        nlinarith [sin_le_one lam, abs_nonneg (cos (lam / 4 *
          StatMech.Tiles.turning (fun j ↦ right σ (run σ f j)) n +
            ∑ j ∈ range n, D.string (pass σ (run σ f j))))]
      · rw [ite_eq_right hP, pow_zero, mul_one, ite_eq_left (.inl ⟨hS', hP⟩),
          norm_part_of_not_winds hD (by linarith) hS' (fun g hg ↦ ?_) (fun h ↦ hP ⟨hsm, .inr h⟩) hc]
        by_contra h
        exact hP ⟨hsm, .inl ⟨g, hg, .inr h⟩⟩

end Diagram
end StatMech.Tiles
