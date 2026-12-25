module

public import StatMech.FK.Continuity.Leave
public import StatMech.FK.Plane.Constants
public import StatMech.FK.Plane.Staircase
public import StatMech.FK.Plane.Two

/-!
# Percolation below the given parameter

The connections in two directions give the crossings of one scale of the staircase. This is an event
in a finite volume, so the crossings are still likely at a slightly smaller parameter. There the
staircase gives an infinite cluster for the free measure (`exists_lt_of_arms`).
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped NNReal
open StatMech.Network
namespace StatMech.FKDomain

variable {J : Sym2 Pt → ℝ≥0} {a b q : ℝ} {c L R M M' u n C : ℕ} {hq : 1 ≤ q}

/-! ### The first scale -/

theorem point_ext (k : Fin 2) {x y : Pt} (h₁ : x k = y k) (h₂ : x (k + 1) = y (k + 1)) :
    x = y := by
  ext i
  obtain rfl | rfl : i = k ∨ i = k + 1 := by
    fin_cases i <;> fin_cases k <;> decide
  exacts [h₁, h₂]

/-- A chain of connections along the axis `k` crosses a rectangle. -/
theorem Model.leg_le (hJ : Model J a b c L R) (huM : u ≤ M) (k : Fin 2) {s Q : ℕ} (hQ : 1 ≤ Q)
    {x₀ y₀ e c' d' T : ℤ} (hT : Q * s = T) {B D₀ D : Finset Pt} {δ ε : ℝ}
    (hstep : pr J hq B (fun ω ↦ ¬ Big M u B 0 (point k s 0) ω) ≤ δ)
    (hU : ∀ t : ℤ, 0 ≤ t → t ≤ T →
      pr J hq D₀ (fun ω ↦ ¬ Uniq L (point k (x₀ + t) y₀) u M ω) ≤ ε)
    (hbox : ∀ t : ℤ, 0 ≤ t → t ≤ T → box (point k (x₀ + t) y₀) M ⊆ D₀)
    (hB : ∀ t : ℤ, 0 ≤ t → t + s ≤ T → ∀ x ∈ B, x + point k (x₀ + t) y₀ ∈ D₀) (hD : D₀ ⊆ D)
    (hband : ∀ z ∈ D₀, c' ≤ z (k + 1) ∧ z (k + 1) ≤ d') (h₀ : x₀ + u < 0) (he : e + u < x₀ + T)
    (hLe : L ≤ e) : pr J hq D (fun ω ↦ ¬ (leg k 0 e c' d').Cr L ω) ≤ Q * (δ + ε) := by
  let z (i : ℕ) : Pt := point k (x₀ + i * s) y₀
  have hz (i : ℕ) : z i k = x₀ + i * s := point_self _ _ _
  have hz' (i : ℕ) : z i (k + 1) = y₀ := point_other _ _ _
  have hi {i : ℕ} (hi : i ≤ Q) : (0 : ℤ) ≤ i * s ∧ (i : ℤ) * s ≤ T := by
    rw [← hT]
    exact ⟨by positivity, by exact_mod_cast Nat.mul_le_mul_right s hi⟩
  have h₁ := hJ.not_big_chain_le (hq := hq) (D := D₀) (z := z) huM (η := δ) (ε := ε)
    (fun i h ↦ hbox _ (hi h).1 (hi h).2) (fun i h ↦ ?_) (fun i h ↦ hU _ (hi h).1 (hi h).2) hQ
  · refine le_trans ?_ h₁
    refine le_trans (b := pr J hq D₀ fun ω ↦ ¬ (leg k 0 e c' d').Cr L ω) ?_ ?_
    · rw [pr_not, pr_not]
      exact sub_le_sub_left (pr_mono_set hD monotone_meet) 1
    · refine pr_mono fun ω hω h₂ (h₃ : Big M u D₀ (z 0) (z Q) ω) ↦ h₂ ?_
      refine cross_of_meet (by omega) (hJ.short hω) hband (fun x hx ↦ ?_) (fun x hx ↦ ?_) h₃.meet
      · have h₄ := abs_le.mp (mem_box.mp hx k)
        rw [hz, Nat.cast_zero, zero_mul] at h₄
        omega
      · have h₄ := abs_le.mp (mem_box.mp hx k)
        rw [hz, hT] at h₄
        omega
  · have h₂ := pr_not_big_shift (hq := hq) (M := M) (u := u) hJ.inv (z i) (z := 0)
      (z' := point k s 0) (D₀ := B) (D := D₀) (hB _ (hi h.le).1 (by
        have h₃ := (hi (i := i + 1) h).2
        push_cast at h₃
        linarith))
    have h₃ : point k s 0 + z i = z (i + 1) := by
      refine point_ext k ?_ ?_
      · rw [Pi.add_apply, hz, hz, point_self]
        push_cast
        ring
      · rw [Pi.add_apply, hz', hz', point_other, zero_add]
    rw [zero_add (z i), h₃] at h₂
    exact h₂.trans hstep

/-- The units of the first scale. -/
def units (C n : ℕ) : Fin 2 → ℕ := ![16 * n, C * n ^ 3]

/-- **The first scale of the staircase.** -/
theorem Model.fine_start (hJ : Model J a b c L R) (huM : u ≤ M) (hMM : M ≤ M') (hMn : M' ≤ n)
    (hun : u < n) (hLn : L ≤ n) (hC : 56 ≤ C) {δ ε : ℝ}
    (h₁ : pr J hq (Both C n) (fun ω ↦ ¬ Big M u (Both C n) 0 (across (4 * n)) ω) ≤ δ)
    (h₂ : pr J hq (Both C n) (fun ω ↦ ¬ Big M u (Both C n) 0 (up (n ^ 3)) ω) ≤ δ)
    (hU : ∀ (z : Pt) (D : Finset Pt), box z M' ⊆ D → pr J hq D (fun ω ↦ ¬ Uniq L z u M ω) ≤ ε) :
    Fine J hq L (units C n) (14 * C * (δ + ε)) := by
  have hδ : 0 ≤ δ + ε := add_nonneg (pr_nonneg.trans h₁) (pr_nonneg.trans (hU 0 _ subset_rfl))
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 3 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = C * N := ⟨_, rfl⟩
  have hnN : n ≤ N := hN ▸ Nat.le_self_pow (by norm_num) n
  have hNP : 56 * N ≤ P := hP ▸ Nat.mul_le_mul_right N hC
  have hBoth {x : Pt} (hx : x ∈ Both C n) :
      -(16 * n : ℤ) ≤ x 0 ∧ x 0 ≤ 16 * n ∧ -(P : ℤ) ≤ x 1 ∧ x 1 ≤ P := by
    have h₃ : (C : ℤ) * (n : ℤ) ^ 3 = P := by
      rw [hP, hN]
      push_cast
      ring
    have h₄ := mem_rect.mp hx
    rwa [h₃] at h₄
  have hu₀ : units C n 0 = 16 * n := rfl
  have hu₁ : units C n 1 = P := by
    rw [hP, hN]
    rfl
  rw [show across (4 * n) = point 0 ((4 * n : ℕ) : ℤ) 0 by ext i; fin_cases i <;> rfl] at h₁
  rw [show up (n ^ 3) = point 1 ((n ^ 3 : ℕ) : ℤ) 0 by ext i; fin_cases i <;> rfl, ← hN] at h₂
  have hbox {k : Fin 2} {x₀ y₀ t : ℤ} {D₀ : Finset Pt}
      (h : ∀ z : Pt, |z k - (x₀ + t)| ≤ n → |z (k + 1) - y₀| ≤ n → z ∈ D₀) :
      box (point k (x₀ + t) y₀) M' ⊆ D₀ := fun z hz ↦ by
    have h₃ := mem_box.mp hz k
    have h₄ := mem_box.mp hz (k + 1)
    rw [point_self] at h₃
    rw [point_other] at h₄
    exact h z (h₃.trans (by exact_mod_cast hMn)) (h₄.trans (by exact_mod_cast hMn))
  intro k
  fin_cases k
  · change pr J hq (slab 0 (-(4 * units C n 0)) (16 * units C n 0) (-units C n 1)
      (5 * units C n 1)) (fun ω ↦ ¬ (leg 0 0 (12 * units C n 0) 0 (4 * units C n 1)).Cr L ω) ≤ _
    rw [hu₀, hu₁]
    have h₃ {t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ 208 * n) : box (point 0 (-(8 * n) + t) (2 * P)) M' ⊆
        slab 0 (-(24 * n)) (216 * n) P (3 * P) := hbox fun z h₄ h₅ ↦ by
      rw [abs_le] at h₄ h₅
      rw [mem_slab]
      omega
    refine (hJ.leg_le huM 0 (s := 4 * n) (Q := 52) (by norm_num) (x₀ := -(8 * n)) (y₀ := 2 * P)
      (T := 208 * n) (by push_cast; ring) (D₀ := slab 0 (-(24 * n)) (216 * n) P (3 * P)) h₁
      (fun t h₄ h₅ ↦ hU _ _ (h₃ h₄ h₅)) (fun t h₄ h₅ ↦ (box_mono hMM).trans (h₃ h₄ h₅))
      (fun t h₄ h₅ x hx ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ ?_ ?_).trans ?_
    · have h₆ := hBoth hx
      rw [mem_slab, Pi.add_apply, Pi.add_apply, point_self, point_other]
      change _ ∧ _ ∧ _ ≤ x 1 + _ ∧ x 1 + _ ≤ _
      omega
    · rw [mem_slab] at hz ⊢
      omega
    · rw [mem_slab] at hz
      omega
    · omega
    · omega
    · omega
    · refine mul_le_mul_of_nonneg_right ?_ hδ
      exact_mod_cast (by omega : 52 ≤ 14 * C)
  · change pr J hq (slab 1 (-(4 * units C n 1)) (16 * units C n 1) (-units C n 0)
      (5 * units C n 0)) (fun ω ↦ ¬ (leg 1 0 (12 * units C n 1) 0 (4 * units C n 0)).Cr L ω) ≤ _
    rw [hu₀, hu₁]
    have h₃ {t : ℤ} (ht : 0 ≤ t) (ht' : t ≤ 14 * P) : box (point 1 (-(2 * N) + t) (32 * n)) M' ⊆
        slab 1 (-(2 * P)) (15 * P) (16 * n) (48 * n) := hbox fun z h₄ h₅ ↦ by
      rw [abs_le] at h₄ h₅
      rw [mem_slab]
      omega
    refine (hJ.leg_le huM 1 (s := N) (Q := 14 * C) (by omega) (x₀ := -(2 * N)) (y₀ := 32 * n)
      (T := 14 * P) (by rw [hP]; push_cast; ring)
      (D₀ := slab 1 (-(2 * P)) (15 * P) (16 * n) (48 * n)) h₂
      (fun t h₄ h₅ ↦ hU _ _ (h₃ h₄ h₅)) (fun t h₄ h₅ ↦ (box_mono hMM).trans (h₃ h₄ h₅))
      (fun t h₄ h₅ x hx ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ ?_ ?_).trans_eq ?_
    · have h₆ := hBoth hx
      rw [mem_slab, Pi.add_apply, Pi.add_apply, point_self, point_other]
      change _ ∧ _ ∧ _ ≤ x 0 + _ ∧ x 0 + _ ≤ _
      omega
    · rw [mem_slab] at hz ⊢
      omega
    · rw [mem_slab] at hz
      omega
    · omega
    · omega
    · omega
    · push_cast
      ring

theorem Arms.exists_fine {M M' : ℕ → ℕ} {ε : ℕ → ℝ} (h : Arms J hq L M M' ε)
    (hJ : Model J a b c L R) {κ : ℝ} (hκ : 0 < κ) (hglue : Glues J hq κ (8 * L : ℕ) R) {η : ℝ}
    (hη : 0 < η) (X : ℕ) : ∃ U : Fin 2 → ℕ, (∀ k, X < U k) ∧ Fine J hq L U η := by
  obtain ⟨C, hC, h₁⟩ := h.exists_two hJ hκ hglue
  have hC₀ : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  set δ : ℝ := η / (28 * C) with hδ
  have hδ₀ : 0 < δ := by positivity
  obtain ⟨u, ⟨h₂, h₃⟩, h₄⟩ :=
    ((h₁ δ hδ₀).and h.uniq |>.and (h.tendsto.eventually_le_const hδ₀)).exists
  obtain ⟨n, ⟨h₅, h₆⟩, h₇⟩ := (h₂.and_eventually
    (eventually_ge_atTop (M' u + u + 1 + L + X))).exists
  refine ⟨units C n, fun k ↦ ?_, (hJ.fine_start (h.le u) (h.le' u) (by omega) (by omega) (by omega)
    hC h₅ h₆ h₃).mono ?_⟩
  · have h₈ : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h₉ : n ^ 3 ≤ C * n ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
    fin_cases k
    · change X < 16 * n
      omega
    · change X < C * n ^ 3
      omega
  · calc 14 * C * (δ + ε u) ≤ 14 * C * (δ + δ) := by gcongr
      _ = η := by
        rw [hδ]
        field_simp
        norm_num

/-! ### A smaller parameter -/

theorem Fine.exists_lt {β₀ β : ℝ≥0} (hβ : β₀ < β) {U : Fin 2 → ℕ} {η η' : ℝ}
    (h : Fine (β • J) hq L U η) (hη : η < η') :
    ∃ β', β₀ < β' ∧ β' < β ∧ Fine (β' • J) hq L U η' := by
  have h₁ : ∀ᶠ β' in 𝓝 β, Fine (β' • J) hq L U η' := by
    refine eventually_all.mpr fun k ↦ ?_
    exact ((continuous_freeBox J (zero_lt_one.trans_le hq) _ _).continuousAt.eventually_lt_const
      ((h k).trans_lt hη)).mono fun _ h ↦ h.le
  obtain ⟨l, hl, h₂⟩ := exists_Ioc_subset_of_mem_nhds h₁ ⟨β₀, hβ⟩
  obtain ⟨β', h₃, h₄⟩ := exists_between (max_lt hl hβ)
  exact ⟨β', (le_max_right _ _).trans_lt h₃, h₄, h₂ ⟨(le_max_left _ _).trans_lt h₃, h₄.le⟩⟩

/-! ### The free measure -/

theorem pr_le_freeArm {x : Pt} {Λ Δ : Finset Pt} (hx : x ∈ Δ) :
    pr J hq Δ (fun ω ↦ ∃ z, z ∉ Λ ∧ Conn Δ ω x z) ≤
      Network.freeArm J q (zero_lt_one.trans_le hq) x Λ Δ := by
  refine chance_mono _ fun A ↦ ?_
  rintro ⟨z, hz, h⟩
  refine ⟨⟨x, hx⟩, ⟨z, h.mem hx⟩, rfl, hz, (linked_iff (S := Δ) fun e ↦ ?_).mpr h⟩
  exact ⟨fun he ↦ ⟨he, Subtype.property _, Subtype.property _⟩, And.left⟩

/-- If a finite set is joined to points at any distance, then the free measure has an infinite
cluster. -/
theorem freeTheta_pos_of_far (hJ : ∀ z x y, J s(x + z, y + z) = J s(x, y)) {T : Finset Pt}
    {S : Set Pt} (hS : S ⊆ T)
    (h : ∀ K : ℕ, ∃ D : Finset Pt, 1 / 2 ≤ pr J hq D (Meet D S {z | ∃ i, K < |z i|})) (x : Pt) :
    0 < Network.freeTheta J q (zero_lt_one.trans_le hq) x := by
  let far (K : ℕ) (D : Finset Pt) (t : Pt) (ω : Finset (Sym2 Pt)) : Prop :=
    ∃ z : Pt, (∃ i, (K : ℤ) < |z i|) ∧ Conn D ω t z
  have hsum (K : ℕ) (D : Finset Pt) : pr J hq D (Meet D S {z | ∃ i, K < |z i|}) ≤
      ∑ t ∈ T, pr J hq D (far K D t) := by
    refine (pr_mono fun ω _ h ↦ ?_).trans (pr_exists_le T (far K D))
    obtain ⟨t, ht, z, hz, h⟩ := h
    exact ⟨t, hS ht, z, hz, h⟩
  have hT : T.Nonempty := by
    obtain ⟨D, hD⟩ := h 0
    by_contra hT
    have h₁ := hD.trans (hsum 0 D)
    rw [not_nonempty_iff_eq_empty.mp hT, sum_empty] at h₁
    norm_num at h₁
  have hT₀ : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  have key (Λ : Finset Pt) : ∃ Δ : Finset Pt, Λ ⊆ Δ ∧
      1 / (2 * #T : ℝ) ≤ Network.freeArm J q (zero_lt_one.trans_le hq) x Λ Δ := by
    let K : ℕ := (T ×ˢ Λ).sup fun p ↦ univ.sup fun i ↦ ((p.2 + (p.1 - x)) i).natAbs
    have hK {t y : Pt} (ht : t ∈ T) (hy : y ∈ Λ) (i : Fin 2) : |(y + (t - x)) i| ≤ K := by
      rw [Int.abs_eq_natAbs]
      have h₁ := le_sup (f := fun i ↦ ((y + (t - x)) i).natAbs) (mem_univ i)
      have h₂ := le_sup (f := fun p : Pt × Pt ↦ univ.sup fun i ↦ ((p.2 + (p.1 - x)) i).natAbs)
        (mem_product.mpr ⟨ht, hy⟩ : (t, y) ∈ T ×ˢ Λ)
      exact_mod_cast h₁.trans h₂
    obtain ⟨D, hD⟩ := h K
    obtain ⟨t, ht, h₁⟩ : ∃ t ∈ T, 1 / (2 * #T : ℝ) ≤ pr J hq D (far K D t) := by
      refine exists_le_of_sum_le hT ?_
      rw [sum_const, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) (hD.trans (hsum K D))
      field_simp
    have htx : t + (x - t) = x := by abel
    let Δ : Finset Pt := insert x (Λ ∪ D.map (shift (x - t)))
    refine ⟨Δ, fun y hy ↦ mem_insert_of_mem (mem_union_left _ hy), h₁.trans ?_⟩
    have hDΔ : ∀ y ∈ D, y + (x - t) ∈ Δ := fun y hy ↦
      mem_insert_of_mem (mem_union_right _ (mem_map_of_mem (shift (x - t)) hy))
    refine le_trans ?_ (pr_le_freeArm (hq := hq) (mem_insert_self _ _))
    refine pr_shift_le hJ (x - t) hDΔ (fun ω ω' hω h ↦ ?_) fun ω h ↦ ?_
    · obtain ⟨z, hz, h⟩ := h
      exact ⟨z, hz, h.mono subset_rfl hω⟩
    · obtain ⟨z, ⟨i, hi⟩, h⟩ := h
      refine ⟨z + (x - t), fun hz ↦ ?_, ?_⟩
      · have h₂ := hK ht hz i
        rw [show z + (x - t) + (t - x) = z by abel] at h₂
        omega
      · have h₂ := h.shift (S' := Δ) (z := x - t) hDΔ
        rwa [htx] at h₂
  have : Nonempty {Λ : Finset Pt // x ∈ Λ} := ⟨⟨{x}, mem_singleton_self x⟩⟩
  refine lt_of_lt_of_le (by positivity : 0 < 1 / (2 * #T : ℝ)) (le_ciInf fun Λ ↦ ?_)
  obtain ⟨Δ, hΔ, h₁⟩ := key Λ.val
  exact h₁.trans (le_ciSup (f := fun Δ : {Δ : Finset Pt // Λ.val ⊆ Δ} ↦
    Network.freeArm J q (zero_lt_one.trans_le hq) x Λ.val Δ.val)
      ⟨1, by rintro _ ⟨Δ, rfl⟩; exact chance_le_one _ _⟩ ⟨Δ, hΔ⟩)

/-- **Percolation below.** The uniqueness bounds and the exits at `β` give an infinite cluster for
the free measure at a smaller parameter. -/
theorem exists_lt_of_arms (hinv : ∀ a x y, J s(x + a, y + a) = J s(x, y))
    (hfin : ∀ x, {y | J s(x, y) ≠ 0}.Finite)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b ↦ 0 < J s(a, b)) x y) (hq : 1 ≤ q) {β : ℝ≥0}
    (hβ : 0 < β) (h : ∀ {a b : ℝ} {c L R : ℕ}, Model (β • J) a b c L R →
      ∃ (M M' : ℕ → ℕ) (ε : ℕ → ℝ), Arms (β • J) hq L M M' ε) (x : Pt) :
    ∃ β' < β, 0 < Network.freeTheta (β' • J) q (zero_lt_one.trans_le hq) x := by
  obtain ⟨a, b, c, L, R, ha, hmodel⟩ := exists_model hinv hfin hconn (β₁ := β) (half_pos hβ)
  obtain ⟨κ, hκ, hκ₁, hglue⟩ := exists_glues.{0} hq ha b c
  obtain ⟨m, η, hη, hfar⟩ := exists_far_meet hκ hκ₁
  have hJ := hmodel β (half_le_self (zero_le (a := β))) le_rfl
  obtain ⟨M, M', ε, harms⟩ := h hJ
  obtain ⟨U, hU, hfine⟩ := harms.exists_fine hJ hκ (hglue hJ.loc) (half_pos hη) (20 * L + 4 * R)
  obtain ⟨β', h₁, h₂, h₃⟩ := hfine.exists_lt (half_lt_self hβ) (half_lt_self hη)
  have hJ' := hmodel β' h₁.le h₂.le
  refine ⟨β', h₂, freeTheta_pos_of_far hJ'.inv
    (T := rect 0 (40 * (m * U 0 : ℕ)) (23 * U 1) (39 * U 1)) (fun z hz ↦ ?_)
    (hfar hJ' (hglue hJ'.loc) hU h₃) x⟩
  obtain ⟨⟨h₄, h₅, h₆, h₇⟩, -⟩ := hz
  simp only [stair, leg, one_mul, zero_add] at h₄ h₅ h₆ h₇
  exact mem_coe.mpr (mem_rect.mpr ⟨h₄, h₅, h₆, h₇⟩)

end StatMech.FKDomain
