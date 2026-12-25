module

public import StatMech.FK.Gluing.Least

/-!
# Links between a path and a cluster

Let `Γ` be the smallest open path and `K` a set that is not joined to `Γ`. A link (`IsLink`) is a
set of edges that joins a vertex `g` of `Γ` to a vertex of `K`, such that all other vertices of the
link are outside `Γ` and `K`. We open the links at some vertices `g`, and we close all other edges
at their inner vertices.

* `exists_link`: a connection between `Γ` and `K` contains a link.
* `Surgery.least`: the path `Γ` is still the smallest one if at every `g` its next edge has a
  smaller number than the first edge of the link.
* `Surgery.mem_iff`: the vertices `g` can be found from the new configuration and `Γ`. They are the
  vertices of `Γ` that are joined to `K` without another vertex of `Γ`.
-/

@[expose] public section
noncomputable section
open Classical Finset
namespace StatMech.Network

variable {V E : Type*} [Fintype E] {G : Network V E}
variable {A A' Λ Λ₀ : Finset E} {Γ K D D' S : Set V} {x y z : V}

omit [Fintype E] in
theorem touch_union : G.Touch (A ∪ A') x y ↔ G.Touch A x y ∨ G.Touch A' x y := by
  constructor
  · rintro ⟨e, he, h⟩
    exact (mem_union.mp he).imp (fun he ↦ ⟨e, he, h⟩) fun he ↦ ⟨e, he, h⟩
  · rintro (h | h)
    exacts [h.mono subset_union_left, h.mono subset_union_right]

theorem touch_union_within : G.Touch ((A ∪ A') ∩ G.within D) x y ↔
    (G.Touch A x y ∨ G.Touch A' x y) ∧ x ∈ D ∧ y ∈ D := by
  rw [touch_within, touch_union]

/-- A cluster is connected by its own edges. -/
theorem linked_in_cluster (h : G.Linked (A ∩ G.within S) x y) :
    G.Linked (A ∩ G.within {w | G.Linked (A ∩ G.within S) x w}) x y := by
  have hx : x ∈ {w | G.Linked (A ∩ G.within S) x w ∧
    G.Linked (A ∩ G.within {w | G.Linked (A ∩ G.within S) x w}) x w} := ⟨rfl, rfl⟩
  refine (mem_of_linked (fun w w' hw hwS ↦ ?_) h hx).2
  have hw' : G.Linked (A ∩ G.within S) x w' := hwS.1.trans hw.linked
  exact ⟨hw', hwS.2.trans (touch_within.mpr ⟨(touch_within.mp hw).1, hwS.1, hw'⟩).linked⟩

/-! ### Links -/

/-- The edges `Λ` form a link from `g ∈ Γ` to `k ∈ K` with the inner vertices `I`. At `g` the link
has only edges to `v`. -/
structure IsLink (G : Network V E) (Γ K : Set V) (g v k : V) (I : Set V) (Λ : Finset E) : Prop where
  left_mem : g ∈ Γ
  right_mem : k ∈ K
  inner : ∀ e ∈ Λ, G.src e ∈ I ∨ G.dst e ∈ I
  ends : ∀ x y, G.Touch Λ x y → x ∈ I ∨ x = g ∨ x = k
  first : ∀ y, G.Touch Λ g y → y = v
  notMem : ∀ x ∈ I, x ∉ Γ ∧ x ∉ K
  linked : G.Linked Λ g k

omit [Fintype E] in
/-- A connection is a sequence of edges. -/
theorem exists_walk (h : G.Linked A x y) : ∃ (n : ℕ) (f : ℕ → V), f 0 = x ∧ f n = y ∧
    ∀ i < n, G.Touch A (f i) (f (i + 1)) := by
  have hx : x ∈ {y | ∃ (n : ℕ) (f : ℕ → V), f 0 = x ∧ f n = y ∧
    ∀ i < n, G.Touch A (f i) (f (i + 1))} := ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
  refine mem_of_linked (fun w w' hw hwS ↦ ?_) h hx
  obtain ⟨n, f, h₀, hn, hf⟩ := hwS
  refine ⟨n + 1, fun i ↦ if i ≤ n then f i else w', ?_, ?_, fun i hi ↦ ?_⟩
  · exact (ite_eq_left (Nat.zero_le n)).trans h₀
  · exact ite_eq_right (by omega)
  · dsimp only
    rw [ite_eq_left (show i ≤ n by omega)]
    by_cases hin : i + 1 ≤ n
    · rw [ite_eq_left hin]
      exact hf i (by omega)
    · rw [ite_eq_right hin, show i = n by omega, hn]
      exact hw

omit [Fintype E] in
/-- **Links exist.** If `Γ` and `K` are joined by edges of `Λ₀`, and no edge of `Λ₀` has one end in
`Γ` and one in `K`, then `Λ₀` contains a link. -/
theorem exists_link (hx : x ∈ Γ) (hy : y ∈ K) (h : G.Linked Λ₀ x y) (hΓK : ∀ x ∈ Γ, x ∉ K)
    (hno : ∀ x ∈ Γ, ∀ y ∈ K, ¬ G.Touch Λ₀ x y) :
    ∃ (g v k : V) (I : Set V) (Λ : Finset E), G.IsLink Γ K g v k I Λ ∧ Λ ⊆ Λ₀ ∧
      (∃ y, G.Touch Λ₀ g y) ∧ ∀ x ∈ I, ∃ y, G.Touch Λ₀ x y := by
  have hex : ∃ n, ∃ f : ℕ → V, f 0 ∈ Γ ∧ f n ∈ K ∧ ∀ i < n, G.Touch Λ₀ (f i) (f (i + 1)) := by
    obtain ⟨n, f, h₀, hn, hf⟩ := exists_walk h
    exact ⟨n, f, h₀ ▸ hx, hn ▸ hy, hf⟩
  obtain ⟨f, h₀, hn, hf⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) ↦ Nat.find_min hex hm
  set n := Nat.find hex
  have hn₀ : n ≠ 0 := fun h ↦ hΓK _ h₀ (by rwa [h] at hn)
  have hn₁ : n ≠ 1 := fun h ↦ hno _ h₀ _ (by rwa [h] at hn) (hf 0 (by omega))
  have hΓ (i : ℕ) (hi : i ≤ n) (h : f i ∈ Γ) : i = 0 := by
    by_contra hi₀
    refine hmin (n - i) (by omega) ⟨fun j ↦ f (i + j), h, ?_, fun j hj ↦ hf (i + j) (by omega)⟩
    exact (congrArg (f · ∈ K) (Nat.add_sub_cancel' hi)).mpr hn
  have hK (i : ℕ) (hi : i ≤ n) (h : f i ∈ K) : i = n := by
    by_contra hi₀
    exact hmin i (by omega) ⟨f, h₀, h, fun j hj ↦ hf j (by omega)⟩
  let Λ : Finset E := {e ∈ Λ₀ | ∃ i < n, G.src e = f i ∧ G.dst e = f (i + 1) ∨
    G.src e = f (i + 1) ∧ G.dst e = f i}
  have hΛ : ∀ x y, G.Touch Λ x y → ∃ i < n, x = f i ∧ y = f (i + 1) ∨ x = f (i + 1) ∧ y = f i := by
    rintro x y ⟨e, he, h⟩
    obtain ⟨-, i, hi, h'⟩ := mem_filter.mp he
    refine ⟨i, hi, ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [h', h'.symm.imp And.symm And.symm]
  refine ⟨f 0, f 1, f n, {x | ∃ i, 0 < i ∧ i < n ∧ x = f i}, Λ, ⟨h₀, hn, fun e he ↦ ?_,
    fun x y h ↦ ?_, fun y h ↦ ?_, ?_, ?_⟩, filter_subset _ _, ⟨_, hf 0 (by omega)⟩, ?_⟩
  · obtain ⟨i, hi, h⟩ := hΛ _ _ ⟨e, he, .inl ⟨rfl, rfl⟩⟩
    have key : ∃ j, 0 < j ∧ j < n ∧ (G.src e = f j ∨ G.dst e = f j) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · exact ⟨1, one_pos, by omega, h.symm.imp And.left And.right⟩
      · exact ⟨i, hi₀, hi, h.imp And.left And.right⟩
    obtain ⟨j, h₁, h₂, h₃⟩ := key
    exact h₃.imp (fun h ↦ ⟨j, h₁, h₂, h⟩) fun h ↦ ⟨j, h₁, h₂, h⟩
  · obtain ⟨i, hi, h⟩ := hΛ _ _ h
    have key : ∃ j ≤ n, x = f j := by
      obtain h | h := h
      exacts [⟨i, by omega, h.1⟩, ⟨i + 1, by omega, h.1⟩]
    obtain ⟨j, hj, rfl⟩ := key
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · exact .inr (.inl rfl)
    rcases hj.lt_or_eq with hj | hj
    · exact .inl ⟨j, hj₀, hj, rfl⟩
    · exact .inr (.inr (by rw [hj]))
  · obtain ⟨i, hi, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hΛ _ _ h
    · obtain rfl := hΓ i (by omega) (h₁ ▸ h₀)
      exact h₂
    · exact absurd (hΓ (i + 1) (by omega) (h₁ ▸ h₀)) (by omega)
  · rintro x ⟨i, h₁, h₂, rfl⟩
    exact ⟨fun h ↦ h₁.ne' (hΓ i (by omega) h), fun h ↦ h₂.ne (hK i (by omega) h)⟩
  · have key (i : ℕ) (hi : i ≤ n) : G.Linked Λ (f 0) (f i) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        refine (ih (by omega)).trans (Touch.linked ?_)
        obtain ⟨e, he, h⟩ := hf i (by omega)
        exact ⟨e, mem_filter.mpr ⟨he, i, by omega, h⟩, h⟩
    exact key n le_rfl
  · rintro x ⟨i, h₁, h₂, rfl⟩
    exact ⟨_, hf i h₂⟩

/-! ### Opening links -/

/-- The set-up of the surgery. The configuration `ρ ∪ Λ` is obtained from `A`: the edges of `ρ` are
open edges of `A` without an end in the set `I` of the inner vertices, and `Λ` is the union of the
links at the vertices `g ∈ T`. The first edges of the links lead to `v g`. -/
structure Surgery (G : Network V E) (A ρ Λ : Finset E) (Γ K I T DB D : Set V) (v : V → V) :
    Prop where
  subset : ρ ⊆ A
  notMem : ∀ x y, G.Touch ρ x y → x ∉ I
  keep : ∀ x y, x ∉ I → y ∉ I → G.Touch A x y → G.Touch ρ x y
  ends : ∀ x y, G.Touch Λ x y → x ∈ I ∨ x ∈ Γ ∨ x ∈ K
  first : ∀ x y, G.Touch Λ x y → x ∈ Γ → x ∈ T ∧ y = v x
  inner : ∀ x ∈ I, x ∉ Γ ∧ x ∉ K
  /-- The path and the cluster are not joined in `D`. -/
  apart : ∀ x ∈ Γ, ∀ y ∈ K, ¬ G.Linked (A ∩ G.within D) x y
  path_subset : Γ ⊆ DB
  subset_domain : DB ⊆ D

namespace Surgery
variable {ρ : Finset E} {I T DB B B₁ D₁ : Set V} {v : V → V} {U U' : V → V → ℕ} {l : List V}

/-- What can be reached in the new configuration could be reached before. -/
theorem reaches (h : G.Surgery A ρ Λ Γ K I T DB D v) (hΓ : ∀ w ∈ Γ, w ∈ D₁ → G.Reaches A B D₁ w)
    (hx : x ∉ I) (hK : ∀ k ∈ K, ¬ G.Linked (A ∩ G.within D₁) x k)
    (hr : G.Reaches (ρ ∪ Λ) B D₁ x) : G.Reaches A B D₁ x := by
  by_contra hn
  obtain ⟨hxD, z, hz, hzD, hl⟩ := hr
  have hsub {w : V} (hw : G.Linked (ρ ∩ G.within D₁) x w) : G.Linked (A ∩ G.within D₁) x w :=
    linked_within_mono h.subset subset_rfl hw
  have hS : ∀ w w', G.Touch ((ρ ∪ Λ) ∩ G.within D₁) w w' →
      w ∈ {w | w ∉ I ∧ G.Linked (ρ ∩ G.within D₁) x w} →
      w' ∈ {w | w ∉ I ∧ G.Linked (ρ ∩ G.within D₁) x w} := by
    rintro w w' hw ⟨h₁, h₂⟩
    obtain ⟨hw | hw, hwD, hwD'⟩ := touch_union_within.mp hw
    · exact ⟨h.notMem w' w hw.symm, h₂.trans (touch_within.mpr ⟨hw, hwD, hwD'⟩).linked⟩
    · exfalso
      obtain h₃ | h₃ | h₃ := h.ends w w' hw
      · exact h₁ h₃
      · obtain ⟨-, z', hz', hzD', hl'⟩ := hΓ w h₃ hwD
        exact hn ⟨hxD, z', hz', hzD', (hsub h₂).trans hl'⟩
      · exact hK w h₃ (hsub h₂)
  have hzS := mem_of_linked hS hl ⟨hx, rfl⟩
  exact hn ⟨hxD, z, hz, hzD, hsub hzS.2⟩

/-- **The smallest path is the same after the surgery** if its edges at the vertices of `T` have
smaller numbers than the links. -/
theorem least {x₀ : V} (h : G.Surgery A ρ Λ {w | w ∈ l} K I T DB D v)
    (hl : G.Least A B U DB x₀ l)
    (hU : ∀ g y, next l g = some y → (∀ y', G.Touch A g y' → U g y ≤ U g y' → U' g y ≤ U' g y') ∧
      (g ∈ T → U' g y ≤ U' g (v g))) : G.Least (ρ ∪ Λ) B U' DB x₀ l := by
  refine hl.transfer (Γ := {w | w ∈ l}) (D₀ := DB) (P := fun g y ↦ next l g = some y)
    (fun x y hx hy hxy ↦ ?_) (fun D₁ x y y' hD₁ hx hy hΓ hxy hr ↦ ?_) subset_rfl
    (fun w ↦ ⟨fun hw ↦ ⟨hw, hl.mem w hw⟩, And.left⟩) fun g y hg ↦ hg
  · exact (h.keep x y (fun hI ↦ (h.inner x hI).1 hx) (fun hI ↦ (h.inner y hI).1 hy) hxy).mono
      subset_union_left
  · obtain hxy | hxy := touch_union.mp hxy
    · have hA := hxy.mono h.subset
      refine .inr ⟨hA, h.reaches hΓ (h.notMem _ _ hxy.symm) (fun k hk hk' ↦ ?_) hr,
        (hU x y hy).1 y' hA⟩
      refine h.apart x hx k hk (Eq.trans (Touch.linked (touch_within.mpr
        ⟨hA, h.subset_domain (h.path_subset hx), h.subset_domain (hD₁ hr.1)⟩)) ?_)
      exact linked_within_mono subset_rfl (hD₁.trans h.subset_domain) hk'
    · obtain ⟨hT, rfl⟩ := h.first _ _ hxy hx
      exact .inl ((hU x y hy).2 hT)

/-- **The links can be found again.** -/
theorem mem_iff (h : G.Surgery A ρ Λ Γ K I T DB D v) {A₀ : Set V} (hA₀ : A₀ ⊆ K)
    (hK : ∀ k ∈ K, ∃ a ∈ A₀, G.Linked (A ∩ G.within K) k a) (hKD : K ⊆ D) (hKΓ : ∀ k ∈ K, k ∉ Γ)
    (hID : I ⊆ D) (hT : ∀ g ∈ T, g ∈ Γ ∧ ∃ k ∈ K, G.Linked (Λ ∩ G.within (I ∪ {g} ∪ K)) g k)
    {g : V} (hg : g ∈ Γ) :
    (∃ a ∈ A₀, G.Linked ((ρ ∪ Λ) ∩ G.within ((D \ Γ) ∪ {g})) g a) ↔ g ∈ T := by
  have hgD : g ∈ D := h.subset_domain (h.path_subset hg)
  constructor
  · rintro ⟨a, ha, hl⟩
    by_contra hgT
    have hsub {w : V} (hw : G.Linked (ρ ∩ G.within ((D \ Γ) ∪ {g})) g w) :
        G.Linked (A ∩ G.within D) g w := by
      refine linked_within_mono h.subset ?_ hw
      rintro w (hw | rfl)
      exacts [hw.1, hgD]
    have hS : ∀ w w', G.Touch ((ρ ∪ Λ) ∩ G.within ((D \ Γ) ∪ {g})) w w' →
        w ∈ {w | w ∉ I ∧ G.Linked (ρ ∩ G.within ((D \ Γ) ∪ {g})) g w} →
        w' ∈ {w | w ∉ I ∧ G.Linked (ρ ∩ G.within ((D \ Γ) ∪ {g})) g w} := by
      rintro w w' hww ⟨h₁, h₂⟩
      obtain ⟨hw | hw, hwD, hwD'⟩ := touch_union_within.mp hww
      · exact ⟨h.notMem w' w hw.symm, h₂.trans (touch_within.mpr ⟨hw, hwD, hwD'⟩).linked⟩
      · exfalso
        obtain h₃ | h₃ | h₃ := h.ends w w' hw
        · exact h₁ h₃
        · obtain hwD | rfl := hwD
          · exact hwD.2 h₃
          · exact hgT (h.first _ _ hw hg).1
        · exact h.apart g hg w h₃ (hsub h₂)
    have haS := mem_of_linked hS hl ⟨fun hI ↦ (h.inner g hI).1 hg, rfl⟩
    exact h.apart g hg a (hA₀ ha) (hsub haS.2)
  · intro hgT
    obtain ⟨-, k, hk, hl⟩ := hT g hgT
    obtain ⟨a, ha, hl'⟩ := hK k hk
    have hKD' : K ⊆ (D \ Γ) ∪ {g} := fun w hw ↦ .inl ⟨hKD hw, hKΓ w hw⟩
    refine ⟨a, ha, (linked_within_mono subset_union_right ?_ hl).trans
      (linked_within_mono subset_union_left hKD' ?_)⟩
    · rintro w ((hw | rfl) | hw)
      exacts [.inl ⟨hID hw, (h.inner w hw).1⟩, .inr rfl, hKD' hw]
    · refine mem_of_linked (S := {w | G.Linked (ρ ∩ G.within K) k w}) (fun w w' hw hwS ↦ ?_) hl' rfl
      obtain ⟨h₁, h₂, h₃⟩ := touch_within.mp hw
      exact hwS.trans (touch_within.mpr ⟨h.keep w w' (fun hI ↦ (h.inner w hI).2 h₂)
        (fun hI ↦ (h.inner w' hI).2 h₃) h₁, h₂, h₃⟩).linked

end Surgery

end StatMech.Network
