module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryCycles
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lemma 46.9: joining matchgate signatures

A function of `n` bits is a function `Finset (Fin n) → ℂ` on the sets of the places of its ones;
the matchgate identities (27.mgi) are `SymPlGH.Bridge.CaiFuMatchgateIdentities`.

* `cyclicShift ψ` is `(x_1, …, x_m) ↦ ψ(x_2, …, x_m, x_1)` and `reversal ψ` is
  `(x_1, …, x_m) ↦ ψ(x_m, …, x_1)`.
* `appendSet X Y` is the string `(x, y)`: the places of `X` first, then those of `Y`.
* `planeJoin ψ φ` is `χ(x, y) = Σ_z ψ(x, z) φ(rev z, y)`, for `ψ` of `a + k` bits and `φ` of
  `k + b` bits (so `k ≤ min(m, n)` with `m = a + k`, `n = k + b`).
* A string of `N` blocks of `l` bits is `blockSet N l ξ`: bit `j` of block `i` is the place
  `j + l i`. Two blocks: `blockSet 2 l ![ξ, η] = joinSet l ξ (revSet l η)`, the set read by
  `twoBlockValue`.
* `siteValue l n direct Θ Φv Φs ξ η` is the contraction of a vertex of degree `n + 2` (signature
  `Φv`, blocks `ξ, ζ_1, …, ζ_n, η`), its satellite of degree `n` (signature `Φs`) and the `n`
  parallel edges between them (signature `Θ`, first block at the vertex):
  `Σ_{ζ, b} Φv(ξ, ζ_1, …, ζ_n, η) ∏_i Θ(ϱ ζ_i, b_i) Φs(ϱ b_n, …, ϱ b_1)`, with `ϱ = rev` for the
  plane joining (`direct = false`) and `ϱ = id` for the direct joining (`direct = true`);
  `siteFunction` is the same function of `2l` bits.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Finset SymPlGH.Bridge
open scoped symmDiff

/-! ## The identities on a set of places of a linearly ordered type -/

section General

variable {V : Type} [LinearOrder V]

/-- The left side of (27.mgi) at `T`, `T'`. -/
def mgSum (f : Finset V → ℂ) (T T' : Finset V) : ℂ :=
  ∑ k ∈ T ∆ T', (-1 : ℂ) ^ ((T ∆ T').filter (· < k)).card * f (T ∆ {k}) * f (T' ∆ {k})

/-- The identities (27.mgi) for the subsets of `D`. -/
def MGIOn (D : Finset V) (f : Finset V → ℂ) : Prop :=
  ∀ T ⊆ D, ∀ T' ⊆ D, mgSum f T T' = 0

theorem caiFu_iff_mgiOn [Fintype V] (f : Finset V → ℂ) :
    CaiFuMatchgateIdentities f ↔ MGIOn univ f :=
  ⟨fun h T _ T' _ => h T T', fun h T T' => h T (subset_univ _) T' (subset_univ _)⟩

theorem symmDiff_singleton_subset {D T : Finset V} {k : V} (hT : T ⊆ D) (hk : k ∈ D) :
    T ∆ {k} ⊆ D := by
  intro x hx
  rw [mem_symmDiff, mem_singleton] at hx
  rcases hx with ⟨hx, -⟩ | ⟨rfl, -⟩
  · exact hT hx
  · exact hk

theorem symmDiff_subset_of {D T T' : Finset V} (hT : T ⊆ D) (hT' : T' ⊆ D) : T ∆ T' ⊆ D := by
  intro x hx
  rw [mem_symmDiff] at hx
  rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
  · exact hT hx
  · exact hT' hx

theorem symmDiff_singleton_symmDiff (T T' : Finset V) (k : V) :
    (T ∆ {k}) ∆ (T' ∆ {k}) = T ∆ T' := by
  ext x
  simp only [mem_symmDiff, mem_singleton]
  tauto

theorem mgSum_congr {D : Finset V} {f g : Finset V → ℂ} (hfg : ∀ T ⊆ D, f T = g T)
    {T T' : Finset V} (hT : T ⊆ D) (hT' : T' ⊆ D) : mgSum f T T' = mgSum g T T' := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkD := symmDiff_subset_of hT hT' hk
  rw [hfg _ (symmDiff_singleton_subset hT hkD), hfg _ (symmDiff_singleton_subset hT' hkD)]

theorem MGIOn.congr {D : Finset V} {f g : Finset V → ℂ} (hf : MGIOn D f)
    (hfg : ∀ T ⊆ D, f T = g T) : MGIOn D g := fun T hT T' hT' => by
  rw [← mgSum_congr hfg hT hT']
  exact hf T hT T' hT'

theorem MGIOn.mono_set {D D' : Finset V} {f : Finset V → ℂ} (hf : MGIOn D f) (h : D' ⊆ D) :
    MGIOn D' f := fun T hT T' hT' => hf T (hT.trans h) T' (hT'.trans h)

theorem symmDiff_two_erase {T T' : Finset V} {i k : V} (hi : i ∈ T ∆ T') (hk : k ∈ T ∆ T')
    (hki : k ≠ i) : ((T ∆ {i}) ∆ {k}) ∆ T' = ((T ∆ T').erase i).erase k := by
  rw [mem_symmDiff] at hi hk
  ext x
  simp only [mem_symmDiff, mem_singleton, mem_erase]
  by_cases hxi : x = i
  · subst hxi
    tauto
  · by_cases hxk : x = k
    · subst hxk
      tauto
    · tauto

theorem map_symmDiff' {W : Type} [DecidableEq W] (e : V ↪ W) (s t : Finset V) :
    (s ∆ t).map e = s.map e ∆ t.map e := by
  simp only [symmDiff_def, Finset.map_union, Finset.map_sdiff]

/-- **Parity** (Section 37): `f(T) f(T') = 0` when `T ∆ T'` has an odd number of elements. -/
theorem MGIOn.parity {D : Finset V} {f : Finset V → ℂ} (hf : MGIOn D f) :
    ∀ (N : ℕ) (T T' : Finset V), T ⊆ D → T' ⊆ D → (T ∆ T').card = N → Odd N →
      f T * f T' = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T T' hT hT' hN hodd
    by_contra hne
    have hne' : f T' ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨i, hi⟩ : (T ∆ T').Nonempty := by
      rw [← Finset.card_pos, hN]
      exact hodd.pos
    have hiD := symmDiff_subset_of hT hT' hi
    have hsum := hf (T ∆ {i}) (symmDiff_singleton_subset hT hiD) (T' ∆ {i})
      (symmDiff_singleton_subset hT' hiD)
    rw [mgSum, symmDiff_singleton_symmDiff, ← Finset.add_sum_erase _ _ hi] at hsum
    rw [Finset.sum_eq_zero, add_zero] at hsum
    · have e1 : (T ∆ {i}) ∆ {i} = T := by
        rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
      have e2 : (T' ∆ {i}) ∆ {i} = T' := by
        rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
      rw [e1, e2, mul_assoc] at hsum
      exact hne ((mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (by norm_num)))
    · intro k hk
      obtain ⟨hki, hk⟩ := Finset.mem_erase.mp hk
      have hkD := symmDiff_subset_of hT hT' hk
      have hsub : (T ∆ {i}) ∆ {k} ⊆ D :=
        symmDiff_singleton_subset (symmDiff_singleton_subset hT hiD) hkD
      have hcard : (((T ∆ {i}) ∆ {k}) ∆ T').card = N - 2 := by
        have heq := symmDiff_two_erase hi hk hki
        rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hki, hk⟩), card_erase_of_mem hi, hN]
        omega
      have hN2 : 2 ≤ N := by
        have : ({i, k} : Finset V) ⊆ T ∆ T' := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hi
          · exact hk
        have := card_le_card this
        rw [card_pair (Ne.symm hki)] at this
        omega
      have h0 := ih (N - 2) (by omega) _ _ hsub hT' hcard (by
        obtain ⟨r, hr⟩ := hodd
        exact ⟨r - 1, by omega⟩)
      have h1 : f ((T ∆ {i}) ∆ {k}) = 0 := (mul_eq_zero.mp h0).resolve_right hne'
      rw [h1]
      ring

theorem MGIOn.parity' {D : Finset V} {f : Finset V → ℂ} (hf : MGIOn D f) {T T' : Finset V}
    (hT : T ⊆ D) (hT' : T' ⊆ D) (hodd : Odd (T ∆ T').card) : f T * f T' = 0 :=
  hf.parity _ T T' hT hT' rfl hodd

/-! ### Transport along embeddings -/

variable {W : Type} [LinearOrder W]

theorem mgSum_map (e : V ↪ W) (f : Finset W → ℂ) (T T' : Finset V) :
    mgSum f (T.map e) (T'.map e) = ∑ k ∈ T ∆ T',
      (-1 : ℂ) ^ (((T ∆ T').map e).filter (· < e k)).card *
        f ((T ∆ {k}).map e) * f ((T' ∆ {k}).map e) := by
  rw [mgSum, ← map_symmDiff', Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.map_singleton, ← map_symmDiff', ← map_symmDiff']

theorem mgSum_map_orderEmb (e : V ↪o W) (f : Finset W → ℂ) (T T' : Finset V) :
    mgSum f (T.map e.toEmbedding) (T'.map e.toEmbedding) =
      mgSum (fun S => f (S.map e.toEmbedding)) T T' := by
  rw [mgSum_map, mgSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.filter_map, card_map]
  congr 4
  ext x
  simp

theorem mgiOn_map_iff (e : V ↪o W) (D : Finset V) (f : Finset W → ℂ) :
    MGIOn (D.map e.toEmbedding) f ↔ MGIOn D (fun S => f (S.map e.toEmbedding)) := by
  constructor
  · intro h T hT T' hT'
    rw [← mgSum_map_orderEmb]
    exact h _ (Finset.map_subset_map.mpr hT) _ (Finset.map_subset_map.mpr hT')
  · intro h T hT T' hT'
    obtain ⟨U, hU, rfl⟩ := Finset.subset_map_iff.mp hT
    obtain ⟨U', hU', rfl⟩ := Finset.subset_map_iff.mp hT'
    rw [mgSum_map_orderEmb]
    exact h U hU U' hU'

/-- The function `f` of the places of `X` placed at the places `e X`. -/
def pushOn {X : Type} [Fintype X] (e : X → V) (f : Finset X → ℂ) : Finset V → ℂ :=
  fun U => f (univ.filter fun x => e x ∈ U)

theorem pushOn_map {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ V) (f : Finset X → ℂ)
    (S : Finset X) : pushOn e f (S.map e) = f S := by
  unfold pushOn
  congr 1
  ext x
  simp

theorem pushOn_inter {X : Type} [Fintype X] (e : X → V) (f : Finset X → ℂ) (U : Finset V)
    (D : Finset V) (hD : ∀ x, e x ∈ D) : pushOn e f (U ∩ D) = pushOn e f U := by
  unfold pushOn
  congr 1
  ext x
  simp [hD x]

theorem mgiOn_pushOn {X : Type} [LinearOrder X] [Fintype X] (e : X ↪o V) {f : Finset X → ℂ}
    (hf : CaiFuMatchgateIdentities f) : MGIOn (univ.map e.toEmbedding) (pushOn e f) := by
  rw [mgiOn_map_iff]
  refine ((caiFu_iff_mgiOn f).mp hf).congr fun S _ => ?_
  exact (pushOn_map e.toEmbedding f S).symm

/-! ### Products, nested and side by side -/

/-- **Nested product**: `f` on `A ∪ C`, `g` on `B`, with `A < B < C`. -/
theorem MGIOn.nested {A B C : Finset V} (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (hBC : ∀ y ∈ B, ∀ z ∈ C, y < z) (hAC : ∀ x ∈ A, ∀ z ∈ C, x < z) {f g : Finset V → ℂ}
    (hf : MGIOn (A ∪ C) f) (hg : MGIOn B g) :
    MGIOn (A ∪ B ∪ C) (fun T => f (T ∩ (A ∪ C)) * g (T ∩ B)) := by
  intro T hT T' hT'
  unfold mgSum
  dsimp only
  set Δ := T ∆ T' with hΔ
  have hΔsub : Δ ⊆ A ∪ B ∪ C := symmDiff_subset_of hT hT'
  have hdisAB : ∀ x, x ∈ A → x ∉ B := fun x hA hB => lt_irrefl x (hAB x hA x hB)
  have hdisBC : ∀ x, x ∈ B → x ∉ C := fun x hB hC => lt_irrefl x (hBC x hB x hC)
  have hdisAC : ∀ x, x ∈ A → x ∉ C := fun x hA hC => lt_irrefl x (hAC x hA x hC)
  set T1 := T ∩ (A ∪ C)
  set T1' := T' ∩ (A ∪ C)
  set T2 := T ∩ B
  set T2' := T' ∩ B
  have hΔ1 : T1 ∆ T1' = Δ ∩ (A ∪ C) := by
    ext x; simp only [T1, T1', hΔ, mem_symmDiff, mem_inter]; tauto
  have hΔ2 : T2 ∆ T2' = Δ ∩ B := by
    ext x; simp only [T2, T2', hΔ, mem_symmDiff, mem_inter]; tauto
  have hsplit : Δ = Δ ∩ (A ∪ C) ∪ Δ ∩ B := by
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · intro hx
      have := hΔsub hx
      simp only [mem_union] at this
      tauto
    · tauto
  have hdisj : Disjoint (Δ ∩ (A ∪ C)) (Δ ∩ B) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_inter, mem_union] at hx hx'
    rcases hx.2 with h | h
    · exact hdisAB x h hx'.2
    · exact hdisBC x hx'.2 h
  rw [hsplit, Finset.sum_union hdisj]
  -- the part over `B`
  have hBpart : ∑ k ∈ Δ ∩ B, (-1 : ℂ) ^ ((Δ ∩ (A ∪ C) ∪ Δ ∩ B).filter (· < k)).card *
      (f ((T ∆ {k}) ∩ (A ∪ C)) * g ((T ∆ {k}) ∩ B)) *
      (f ((T' ∆ {k}) ∩ (A ∪ C)) * g ((T' ∆ {k}) ∩ B)) =
      (-1 : ℂ) ^ (Δ ∩ A).card * f T1 * f T1' * mgSum g T2 T2' := by
    rw [mgSum, hΔ2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkB : k ∈ B := (mem_inter.mp hk).2
    have e1 : (T ∆ {k}) ∩ (A ∪ C) = T1 := by
      ext x; simp only [T1, mem_inter, mem_symmDiff, mem_singleton, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1.1, h2⟩
        · exfalso; rw [h1.1] at h2; rcases h2 with h2 | h2
          · exact hdisAB k h2 hkB
          · exact hdisBC k hkB h2
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inl ⟨h1, ?_⟩, h2⟩
        rintro rfl; rcases h2 with h2 | h2
        · exact hdisAB _ h2 hkB
        · exact hdisBC _ hkB h2
    have e1' : (T' ∆ {k}) ∩ (A ∪ C) = T1' := by
      ext x; simp only [T1', mem_inter, mem_symmDiff, mem_singleton, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1.1, h2⟩
        · exfalso; rw [h1.1] at h2; rcases h2 with h2 | h2
          · exact hdisAB k h2 hkB
          · exact hdisBC k hkB h2
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inl ⟨h1, ?_⟩, h2⟩
        rintro rfl; rcases h2 with h2 | h2
        · exact hdisAB _ h2 hkB
        · exact hdisBC _ hkB h2
    have e2 : (T ∆ {k}) ∩ B = T2 ∆ {k} := by
      ext x; simp only [T2, mem_inter, mem_symmDiff, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩ <;> [exact Or.inl ⟨⟨h1.1, h2⟩, h1.2⟩; exact Or.inr ⟨h1.1, fun h => h1.2 h.1⟩]
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
        · refine ⟨Or.inr ⟨h1, fun h => h2 ⟨h, ?_⟩⟩, ?_⟩ <;> (rw [h1]; exact hkB)
    have e2' : (T' ∆ {k}) ∩ B = T2' ∆ {k} := by
      ext x; simp only [T2', mem_inter, mem_symmDiff, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩ <;> [exact Or.inl ⟨⟨h1.1, h2⟩, h1.2⟩; exact Or.inr ⟨h1.1, fun h => h1.2 h.1⟩]
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
        · refine ⟨Or.inr ⟨h1, fun h => h2 ⟨h, ?_⟩⟩, ?_⟩ <;> (rw [h1]; exact hkB)
    have hfil : (Δ ∩ (A ∪ C) ∪ Δ ∩ B).filter (· < k) = Δ ∩ A ∪ (Δ ∩ B).filter (· < k) := by
      ext x
      simp only [mem_filter, mem_union, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with ⟨h1, h3 | h3⟩ | ⟨h1, h3⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact absurd (hBC k hkB x h3) (not_lt.mpr h2.le)
        · exact Or.inr ⟨⟨h1, h3⟩, h2⟩
      · rintro (⟨h1, h3⟩ | ⟨⟨h1, h3⟩, h2⟩)
        · exact ⟨Or.inl ⟨h1, Or.inl h3⟩, hAB x h3 k hkB⟩
        · exact ⟨Or.inr ⟨h1, h3⟩, h2⟩
    have hdis2 : Disjoint (Δ ∩ A) ((Δ ∩ B).filter (· < k)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact hdisAB x (mem_inter.mp hx).2 (mem_inter.mp (mem_filter.mp hx').1).2
    rw [hfil, card_union_of_disjoint hdis2, pow_add, e1, e1', e2, e2']
    ring
  have hB0 : mgSum g T2 T2' = 0 := hg T2 inter_subset_right T2' inter_subset_right
  rw [hBpart, hB0, mul_zero, add_zero]
  -- the part over `A ∪ C`
  by_cases hz : g T2 * g T2' = 0
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hkB : k ∉ B := fun h => Finset.disjoint_left.mp hdisj hk (mem_inter.mpr
      ⟨(mem_inter.mp hk).1, h⟩)
    have e2 : (T ∆ {k}) ∩ B = T2 := by
      ext x; simp only [T2, mem_inter, mem_symmDiff, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1.1, h2⟩
        · exact absurd (h1.1 ▸ h2) hkB
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl ⟨h1, fun h => hkB (h ▸ h2)⟩, h2⟩
    have e2' : (T' ∆ {k}) ∩ B = T2' := by
      ext x; simp only [T2', mem_inter, mem_symmDiff, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1.1, h2⟩
        · exact absurd (h1.1 ▸ h2) hkB
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inl ⟨h1, fun h => hkB (h ▸ h2)⟩, h2⟩
    rw [e2, e2']
    linear_combination ((-1 : ℂ) ^ ((Δ ∩ (A ∪ C) ∪ Δ ∩ B).filter (· < k)).card *
      f ((T ∆ {k}) ∩ (A ∪ C)) * f ((T' ∆ {k}) ∩ (A ∪ C))) * hz
  · have heven : Even (Δ ∩ B).card := by
      rw [← hΔ2]
      by_contra hodd
      exact hz (hg.parity' inter_subset_right inter_subset_right (Nat.not_even_iff_odd.mp hodd))
    have h1 := hf T1 inter_subset_right T1' inter_subset_right
    rw [mgSum, hΔ1] at h1
    calc _ = ∑ k ∈ Δ ∩ (A ∪ C), g T2 * g T2' * ((-1 : ℂ) ^ ((Δ ∩ (A ∪ C)).filter (· < k)).card *
          f (T1 ∆ {k}) * f (T1' ∆ {k})) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkAC : k ∈ A ∪ C := (mem_inter.mp hk).2
          have hkB : k ∉ B := fun h => Finset.disjoint_left.mp hdisj hk (mem_inter.mpr
            ⟨(mem_inter.mp hk).1, h⟩)
          have e2 : (T ∆ {k}) ∩ B = T2 := by
            ext x; simp only [T2, mem_inter, mem_symmDiff, mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact ⟨h1.1, h2⟩
              · exact absurd (h1.1 ▸ h2) hkB
            · rintro ⟨h1, h2⟩
              exact ⟨Or.inl ⟨h1, fun h => hkB (h ▸ h2)⟩, h2⟩
          have e2' : (T' ∆ {k}) ∩ B = T2' := by
            ext x; simp only [T2', mem_inter, mem_symmDiff, mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact ⟨h1.1, h2⟩
              · exact absurd (h1.1 ▸ h2) hkB
            · rintro ⟨h1, h2⟩
              exact ⟨Or.inl ⟨h1, fun h => hkB (h ▸ h2)⟩, h2⟩
          have e1 : (T ∆ {k}) ∩ (A ∪ C) = T1 ∆ {k} := by
            ext x; simp only [T1, mem_inter, mem_symmDiff, mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl ⟨⟨h1.1, h2⟩, h1.2⟩
              · exact Or.inr ⟨h1.1, fun h => h1.2 h.1⟩
            · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
              · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
              · exact ⟨Or.inr ⟨h1, fun h => h2 ⟨h, h1 ▸ hkAC⟩⟩, h1 ▸ hkAC⟩
          have e1' : (T' ∆ {k}) ∩ (A ∪ C) = T1' ∆ {k} := by
            ext x; simp only [T1', mem_inter, mem_symmDiff, mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl ⟨⟨h1.1, h2⟩, h1.2⟩
              · exact Or.inr ⟨h1.1, fun h => h1.2 h.1⟩
            · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
              · exact ⟨Or.inl ⟨h1, h3⟩, h2⟩
              · exact ⟨Or.inr ⟨h1, fun h => h2 ⟨h, h1 ▸ hkAC⟩⟩, h1 ▸ hkAC⟩
          have hsign : (-1 : ℂ) ^ ((Δ ∩ (A ∪ C) ∪ Δ ∩ B).filter (· < k)).card =
              (-1 : ℂ) ^ ((Δ ∩ (A ∪ C)).filter (· < k)).card := by
            rw [Finset.filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
              pow_add]
            rcases mem_union.mp hkAC with hkA | hkC
            · have : (Δ ∩ B).filter (· < k) = ∅ := by
                refine Finset.filter_eq_empty_iff.mpr fun x hx hxk => ?_
                exact lt_asymm hxk (hAB k hkA x (mem_inter.mp hx).2)
              rw [this, card_empty, pow_zero, mul_one]
            · have : (Δ ∩ B).filter (· < k) = Δ ∩ B := by
                refine Finset.filter_true_of_mem fun x hx => ?_
                exact hBC x (mem_inter.mp hx).2 k hkC
              rw [this, heven.neg_one_pow, mul_one]
          rw [e1, e1', e2, e2', hsign]
          ring
      _ = 0 := by rw [← Finset.mul_sum, h1, mul_zero]

/-! ### Closing two neighbouring places -/

theorem symmDiff_singleton_of_notMem {T : Finset V} {x : V} (h : x ∉ T) :
    T ∆ {x} = T ∪ {x} := by
  ext y
  simp only [mem_symmDiff, mem_singleton, mem_union]
  by_cases hy : y = x
  · subst hy; tauto
  · tauto

theorem union_pair_symmDiff_left {T : Finset V} {p q : V} (hpq : p ≠ q) (hp : p ∉ T) :
    (T ∪ {p, q}) ∆ {p} = T ∪ {q} := by
  ext y
  simp only [mem_symmDiff, mem_singleton, mem_union, mem_insert]
  by_cases hy : y = p
  · subst hy; tauto
  · by_cases hyq : y = q
    · subst hyq; tauto
    · tauto

theorem union_pair_symmDiff_right {T : Finset V} {p q : V} (hpq : p ≠ q) (hq : q ∉ T) :
    (T ∪ {p, q}) ∆ {q} = T ∪ {p} := by
  ext y
  simp only [mem_symmDiff, mem_singleton, mem_union, mem_insert]
  by_cases hy : y = p
  · subst hy; tauto
  · by_cases hyq : y = q
    · subst hyq; tauto
    · tauto

theorem union_symmDiff_singleton {T P : Finset V} {k : V} (hk : k ∉ P) :
    (T ∪ P) ∆ {k} = (T ∆ {k}) ∪ P := by
  ext y
  simp only [mem_symmDiff, mem_singleton, mem_union]
  by_cases hy : y = k
  · subst hy; tauto
  · tauto

theorem symmDiff_union_disj {T T' P : Finset V} (hT : Disjoint T P) (hT' : Disjoint T' P) :
    (T ∪ P) ∆ (T' ∪ P) = T ∆ T' ∧ T ∆ (T' ∪ P) = T ∆ T' ∪ P ∧
      (T ∪ P) ∆ T' = T ∆ T' ∪ P := by
  refine ⟨?_, ?_, ?_⟩ <;> ext y <;>
    have h1 : y ∈ T → y ∉ P := fun h => Finset.disjoint_left.mp hT h <;>
    have h2 : y ∈ T' → y ∉ P := fun h => Finset.disjoint_left.mp hT' h <;>
    simp only [mem_symmDiff, mem_union] <;> tauto

/-- **Closing two neighbouring places** `p < q` of `D`: `T ↦ f(T) + f(T ∪ {p, q})`. -/
theorem MGIOn.close {D : Finset V} {f : Finset V → ℂ} {p q : V} (hp : p ∈ D) (hq : q ∈ D)
    (hpq : p < q) (hadj : ∀ d ∈ D, p < d → d < q → False) (hf : MGIOn D f) :
    MGIOn (D \ {p, q}) (fun T => f T + f (T ∪ {p, q})) := by
  intro T hT T' hT'
  set P : Finset V := {p, q} with hP
  have hpq' : p ≠ q := hpq.ne
  have hTD : T ⊆ D := hT.trans sdiff_subset
  have hT'D : T' ⊆ D := hT'.trans sdiff_subset
  have hPD : P ⊆ D := by
    intro x hx; rw [hP, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hdT : Disjoint T P := by
    rw [Finset.disjoint_left]; intro x hx hxP; exact (mem_sdiff.mp (hT hx)).2 hxP
  have hdT' : Disjoint T' P := by
    rw [Finset.disjoint_left]; intro x hx hxP; exact (mem_sdiff.mp (hT' hx)).2 hxP
  have hpT : p ∉ T := fun h => Finset.disjoint_left.mp hdT h (by simp [hP])
  have hqT : q ∉ T := fun h => Finset.disjoint_left.mp hdT h (by simp [hP])
  have hpT' : p ∉ T' := fun h => Finset.disjoint_left.mp hdT' h (by simp [hP])
  have hqT' : q ∉ T' := fun h => Finset.disjoint_left.mp hdT' h (by simp [hP])
  set Δ := T ∆ T' with hΔ
  have hΔD : Δ ⊆ D \ P := symmDiff_subset_of hT hT'
  have hdΔ : Disjoint Δ P := by
    rw [Finset.disjoint_left]; intro x hx hxP; exact (mem_sdiff.mp (hΔD hx)).2 hxP
  have hkP : ∀ k ∈ Δ, k ∉ P := fun k hk => Finset.disjoint_left.mp hdΔ hk
  have hklt : ∀ k ∈ Δ, k < p ∨ q < k := by
    intro k hk
    have hkD := (mem_sdiff.mp (hΔD hk)).1
    have hk1 : k ≠ p := fun h => hkP k hk (by simp [hP, h])
    have hk2 : k ≠ q := fun h => hkP k hk (by simp [hP, h])
    rcases lt_or_gt_of_ne hk1 with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hk2 with h' | h'
      · exact (hadj k hkD h h').elim
      · exact Or.inr h'
  have hsign : ∀ k ∈ Δ, (-1 : ℂ) ^ ((Δ ∪ P).filter (· < k)).card =
      (-1 : ℂ) ^ (Δ.filter (· < k)).card := by
    intro k hk
    rw [Finset.filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hdΔ),
      pow_add]
    rcases hklt k hk with h | h
    · have : P.filter (· < k) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun x hx hxk => ?_
        rw [hP, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact lt_asymm hxk h
        · exact lt_asymm hxk (h.trans hpq)
      rw [this, card_empty, pow_zero, mul_one]
    · have : P.filter (· < k) = P := by
        refine Finset.filter_true_of_mem fun x hx => ?_
        rw [hP, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hpq.trans h
        · exact h
      rw [this, hP, card_pair hpq']
      ring
  set ρ := ((Δ ∪ P).filter (· < p)).card
  have hρ : ((Δ ∪ P).filter (· < q)).card = ρ + 1 := by
    have : (Δ ∪ P).filter (· < q) = insert p ((Δ ∪ P).filter (· < p)) := by
      ext x
      simp only [mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨hx | hx, hxq⟩
        · rcases hklt x hx with h | h
          · exact Or.inr ⟨Or.inl hx, h⟩
          · exact absurd (h.trans hxq) (lt_irrefl _)
        · rw [hP, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact absurd hxq (lt_irrefl _)
      · rintro (rfl | ⟨hx, hxp⟩)
        · exact ⟨Or.inr (by simp [hP]), hpq⟩
        · exact ⟨hx, hxp.trans hpq⟩
    rw [this, card_insert_of_notMem (by simp)]
  obtain ⟨hU2, hU3, hU4⟩ := symmDiff_union_disj hdT hdT'
  have hpairs : P = {p, q} := hP
  have hdisj : Disjoint Δ P := hdΔ
  -- the four identities
  have I1 := hf T hTD T' hT'D
  have I2 := hf (T ∪ P) (union_subset hTD hPD) (T' ∪ P) (union_subset hT'D hPD)
  have I3 := hf T hTD (T' ∪ P) (union_subset hT'D hPD)
  have I4 := hf (T ∪ P) (union_subset hTD hPD) T' hT'D
  have h2 : mgSum f (T ∪ P) (T' ∪ P) = ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card *
      f ((T ∆ {k}) ∪ P) * f ((T' ∆ {k}) ∪ P) := by
    rw [mgSum, hU2]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [union_symmDiff_singleton (hkP k hk), union_symmDiff_singleton (hkP k hk)]
  have h3 : mgSum f T (T' ∪ P) = ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card *
      f (T ∆ {k}) * f ((T' ∆ {k}) ∪ P) +
      (-1 : ℂ) ^ ρ * (f (T ∪ {p}) * f (T' ∪ {q}) - f (T ∪ {q}) * f (T' ∪ {p})) := by
    rw [mgSum, hU3, Finset.sum_union hdisj, hP, Finset.sum_pair hpq', ← hP]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsign k hk, union_symmDiff_singleton (hkP k hk)]
    · rw [hρ, symmDiff_singleton_of_notMem hpT, symmDiff_singleton_of_notMem hqT, hP,
        union_pair_symmDiff_left hpq' hpT', union_pair_symmDiff_right hpq' hqT']
      ring
  have h4 : mgSum f (T ∪ P) T' = ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card *
      f ((T ∆ {k}) ∪ P) * f (T' ∆ {k}) +
      (-1 : ℂ) ^ ρ * (f (T ∪ {q}) * f (T' ∪ {p}) - f (T ∪ {p}) * f (T' ∪ {q})) := by
    rw [mgSum, hU4, Finset.sum_union hdisj, hP, Finset.sum_pair hpq', ← hP]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsign k hk, union_symmDiff_singleton (hkP k hk)]
    · rw [hρ, symmDiff_singleton_of_notMem hpT', symmDiff_singleton_of_notMem hqT', hP,
        union_pair_symmDiff_left hpq' hpT, union_pair_symmDiff_right hpq' hqT]
      ring
  have hgoal : mgSum (fun T => f T + f (T ∪ P)) T T' =
      mgSum f T T' + mgSum f (T ∪ P) (T' ∪ P) + mgSum f T (T' ∪ P) + mgSum f (T ∪ P) T' := by
    have hexp : ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card *
        (f (T ∆ {k}) + f ((T ∆ {k}) ∪ P)) * (f (T' ∆ {k}) + f ((T' ∆ {k}) ∪ P)) =
        ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card * f (T ∆ {k}) * f (T' ∆ {k}) +
        ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card * f ((T ∆ {k}) ∪ P) *
          f ((T' ∆ {k}) ∪ P) +
        ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card * f (T ∆ {k}) * f ((T' ∆ {k}) ∪ P) +
        ∑ k ∈ Δ, (-1 : ℂ) ^ (Δ.filter (· < k)).card * f ((T ∆ {k}) ∪ P) * f (T' ∆ {k}) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h2, h3, h4, mgSum, mgSum, ← hΔ]
    rw [hexp]
    ring
  rw [hgoal, I1, I2, I3, I4]
  ring

/-! ### Closing a rainbow of nested pairs -/

/-- **Closing a rainbow**: the pairs `lo x < hi x`, `x ∈ S`, nested (`lo` increasing, `hi`
decreasing), with nothing else of `D` between them, are closed one after the other. -/
theorem MGIOn.rainbow {X : Type} [LinearOrder X] (lo hi : X → V) (hlo : StrictMono lo)
    (hhi : StrictAnti hi) (hlh : ∀ x, lo x < hi x) (S : Finset X) :
    ∀ (D : Finset V) (f : Finset V → ℂ), MGIOn D f → (∀ x ∈ S, lo x ∈ D ∧ hi x ∈ D) →
      (∀ d ∈ D, ∀ x ∈ S, lo x < d → d < hi x → d ∈ S.image lo ∪ S.image hi) →
      MGIOn (D \ (S.image lo ∪ S.image hi))
        (fun T => ∑ Z ∈ S.powerset, f (T ∪ Z.image lo ∪ Z.image hi)) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro D f hf _ _
    simpa using hf
  | insert a S hlt ih =>
    intro D f hf hmem hconv
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have ha := hmem a (mem_insert_self _ _)
    have hadj : ∀ d ∈ D, lo a < d → d < hi a → False := by
      intro d hd h1 h2
      rcases mem_union.mp (hconv d hd a (mem_insert_self _ _) h1 h2) with h | h <;>
        obtain ⟨y, hy, rfl⟩ := mem_image.mp h <;> rcases mem_insert.mp hy with rfl | hy
      · exact lt_irrefl _ h1
      · exact lt_asymm h1 (hlo (hlt y hy))
      · exact lt_irrefl _ h2
      · exact lt_asymm h2 (hhi (hlt y hy))
    have hf1 := hf.close ha.1 ha.2 (hlh a) hadj
    have hmem1 : ∀ x ∈ S, lo x ∈ D \ {lo a, hi a} ∧ hi x ∈ D \ {lo a, hi a} := by
      intro x hx
      have hxa := hlt x hx
      have h := hmem x (mem_insert_of_mem hx)
      refine ⟨mem_sdiff.mpr ⟨h.1, ?_⟩, mem_sdiff.mpr ⟨h.2, ?_⟩⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(hlo hxa).ne, ((hlo hxa).trans (hlh a)).ne⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨((hlh a).trans (hhi hxa)).ne', (hhi hxa).ne'⟩
    have hconv1 : ∀ d ∈ D \ {lo a, hi a}, ∀ x ∈ S, lo x < d → d < hi x →
        d ∈ S.image lo ∪ S.image hi := by
      intro d hd x hx h1 h2
      obtain ⟨hdD, hd'⟩ := mem_sdiff.mp hd
      simp only [mem_insert, mem_singleton, not_or] at hd'
      have := hconv d hdD x (mem_insert_of_mem hx) h1 h2
      simp only [image_insert, mem_union, mem_insert] at this
      rw [mem_union]
      tauto
    have h1 := ih (D \ {lo a, hi a}) _ hf1 hmem1 hconv1
    have hset : D \ ((insert a S).image lo ∪ (insert a S).image hi) =
        (D \ {lo a, hi a}) \ (S.image lo ∪ S.image hi) := by
      ext d
      simp only [mem_sdiff, image_insert, mem_union, mem_insert, mem_singleton]
      tauto
    rw [hset]
    refine h1.congr fun T _ => ?_
    rw [Finset.sum_powerset_insert haS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Z _ => ?_
    congr 2
    rw [image_insert, image_insert]
    ext d
    simp only [mem_union, mem_insert, mem_singleton]
    tauto

end General


/-- `(x_1, …, x_m) ↦ ψ(x_2, …, x_m, x_1)`. -/
def cyclicShift {m : ℕ} (ψ : Finset (Fin m) → ℂ) : Finset (Fin m) → ℂ :=
  fun T => ψ (T.map (finRotate m).symm.toEmbedding)

/-- `(x_1, …, x_m) ↦ ψ(x_m, …, x_1)`. -/
def reversal {m : ℕ} (ψ : Finset (Fin m) → ℂ) : Finset (Fin m) → ℂ :=
  fun T => ψ (revSet m T)

/-- The string `(x, y)`: `X` on the first `a` places, `Y` on the last `b`. -/
def appendSet {a b : ℕ} (X : Finset (Fin a)) (Y : Finset (Fin b)) : Finset (Fin (a + b)) :=
  X.map (Fin.castAddEmb b) ∪ Y.map (Fin.natAddEmb a)

/-- The first `a` bits of a string of `a + b` bits. -/
def leftSet {a b : ℕ} (S : Finset (Fin (a + b))) : Finset (Fin a) :=
  univ.filter fun i => Fin.castAdd b i ∈ S

/-- The last `b` bits of a string of `a + b` bits. -/
def rightSet {a b : ℕ} (S : Finset (Fin (a + b))) : Finset (Fin b) :=
  univ.filter fun i => Fin.natAdd a i ∈ S

/-- **The plane joining** `χ(x, y) = Σ_z ψ(x, z) φ(rev z, y)` of `k` bits. -/
def planeJoin {a k b : ℕ} (ψ : Finset (Fin (a + k)) → ℂ) (φ : Finset (Fin (k + b)) → ℂ) :
    Finset (Fin (a + b)) → ℂ :=
  fun S => ∑ Z : Finset (Fin k),
    ψ (appendSet (leftSet S) Z) * φ (appendSet (revSet k Z) (rightSet S))

/-- The string of `N` blocks `ξ_0, …, ξ_{N-1}` of `l` bits: bit `j` of block `i` at `j + l i`. -/
def blockSet (N l : ℕ) (ξ : Fin N → Finset (Fin l)) : Finset (Fin (N * l)) :=
  univ.filter fun p => (finProdFinEquiv.symm p).2 ∈ ξ (finProdFinEquiv.symm p).1

/-- Block `i` of a string of `N` blocks. -/
def blockPart {N l : ℕ} (S : Finset (Fin (N * l))) (i : Fin N) : Finset (Fin l) :=
  univ.filter fun j => finProdFinEquiv (i, j) ∈ S

/-- The facing string across a joining: `rev` (plane) or the identity (direct). -/
def facing (l : ℕ) (direct : Bool) (ξ : Finset (Fin l)) : Finset (Fin l) :=
  if direct then ξ else revSet l ξ

/-- The blocks `ξ, ζ_1, …, ζ_n, η` of the vertex. -/
def vertexBlocks {l n : ℕ} (ξ : Finset (Fin l)) (ζ : Fin n → Finset (Fin l))
    (η : Finset (Fin l)) : Fin (n + 2) → Finset (Fin l) :=
  Fin.cons ξ (Fin.snoc ζ η)

/-- **The site**: `Σ_{ζ, b} Φv(ξ, ζ_1, …, ζ_n, η) ∏_i Θ(ϱ ζ_i, b_i) Φs(ϱ b_n, …, ϱ b_1)`. -/
def siteValue (l n : ℕ) (direct : Bool) (Θ : Finset (Fin (2 * l)) → ℂ)
    (Φv : Finset (Fin ((n + 2) * l)) → ℂ) (Φs : Finset (Fin (n * l)) → ℂ)
    (ξ η : Finset (Fin l)) : ℂ :=
  ∑ ζ : Fin n → Finset (Fin l), ∑ b : Fin n → Finset (Fin l),
    Φv (blockSet (n + 2) l (vertexBlocks ξ ζ η)) *
      (∏ i, twoBlockValue l Θ (facing l direct (ζ i)) (b i)) *
      Φs (blockSet n l fun i => facing l direct (b (Fin.rev i)))

/-- The site as a function of `2l` bits, `Γ(ξ, η)`. -/
def siteFunction (l n : ℕ) (direct : Bool) (Θ : Finset (Fin (2 * l)) → ℂ)
    (Φv : Finset (Fin ((n + 2) * l)) → ℂ) (Φs : Finset (Fin (n * l)) → ℂ) :
    Finset (Fin (2 * l)) → ℂ :=
  fun S => siteValue l n direct Θ Φv Φs (blockPart S 0) (blockPart S 1)

/-! ## Shift and reversal -/

section ShiftReversal

variable {m : ℕ}

/-- (i), the reversal. -/
theorem caiFu_reversal {ψ : Finset (Fin m) → ℂ} (hψ : CaiFuMatchgateIdentities ψ) :
    CaiFuMatchgateIdentities (reversal ψ) := by
  intro T T'
  have h := hψ (revSet m T) (revSet m T')
  change mgSum ψ (T.map Fin.revPerm.toEmbedding) (T'.map Fin.revPerm.toEmbedding) = 0 at h
  rw [mgSum_map] at h
  change mgSum (reversal ψ) T T' = 0
  set Δ := T ∆ T'
  have hsign : ∀ k ∈ Δ, (-1 : ℂ) ^ ((Δ.map Fin.revPerm.toEmbedding).filter
      (· < Fin.revPerm.toEmbedding k)).card =
      (-1 : ℂ) ^ (Δ.card + 1) * (-1 : ℂ) ^ (Δ.filter (· < k)).card := by
    intro k hk
    rw [Finset.filter_map, card_map]
    have hf : Δ.filter ((· < Fin.revPerm.toEmbedding k) ∘ Fin.revPerm.toEmbedding) =
        Δ.filter (k < ·) := by
      refine Finset.filter_congr fun x _ => ?_
      simp [Fin.rev_lt_rev]
    have hsq : (-1 : ℂ) ^ (Δ.filter (· < k)).card * (-1 : ℂ) ^ (Δ.filter (· < k)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hf, ← card_filter_lt_add_gt Δ hk, pow_add, pow_add, pow_add, pow_one]
    linear_combination (-(-1 : ℂ) ^ (Δ.filter (k < ·)).card) * hsq
  have h2 : (-1 : ℂ) ^ (Δ.card + 1) * mgSum (reversal ψ) T T' = 0 := by
    rw [← h, mgSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsign k hk]
    simp only [reversal, revSet]
    ring
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))

theorem val_finRotate_symm {n : ℕ} (x : Fin (n + 1)) :
    ((finRotate (n + 1)).symm x : ℕ) = if (x : ℕ) = 0 then n else x - 1 := by
  set y := (finRotate (n + 1)).symm x with hy
  have hx : x = finRotate (n + 1) y := by rw [hy, Equiv.apply_symm_apply]
  have hc := coe_finRotate y
  rw [← hx] at hc
  have hyl : (y : ℕ) < n + 1 := y.isLt
  split_ifs at hc with h
  · rw [hc, ite_eq_left rfl, h, Fin.val_last]
  · have : (y : ℕ) ≠ n := fun h' => h (Fin.ext (by rw [h', Fin.val_last]))
    rw [hc]
    simp

/-- (i), the cyclic shift; parity is used when the symmetric difference is odd. -/
theorem caiFu_cyclicShift {ψ : Finset (Fin m) → ℂ} (hψ : CaiFuMatchgateIdentities ψ) :
    CaiFuMatchgateIdentities (cyclicShift ψ) := by
  intro T T'
  change mgSum (cyclicShift ψ) T T' = 0
  have hP := (caiFu_iff_mgiOn ψ).mp hψ
  set τ := (finRotate m).symm.toEmbedding with hτ
  set Δ := T ∆ T' with hΔ
  by_cases hodd : Odd Δ.card
  · refine Finset.sum_eq_zero fun k _ => ?_
    have h0 := hP.parity' (subset_univ ((T ∆ {k}).map τ)) (subset_univ ((T' ∆ {k}).map τ))
      (by rw [← map_symmDiff', symmDiff_singleton_symmDiff, card_map]; exact hodd)
    simp only [cyclicShift]
    rw [← hτ, mul_assoc, h0, mul_zero]
  · have heven : Even Δ.card := Nat.not_odd_iff_even.mp hodd
    cases m with
    | zero =>
      have : Δ = ∅ := Finset.eq_empty_of_isEmpty _
      rw [mgSum, ← hΔ, this, sum_empty]
    | succ n =>
      have h := hψ (T.map τ) (T'.map τ)
      change mgSum ψ (T.map τ) (T'.map τ) = 0 at h
      rw [mgSum_map] at h
      have hval : ∀ x : Fin (n + 1), (τ x : ℕ) = if (x : ℕ) = 0 then n else x - 1 :=
        fun x => val_finRotate_symm x
      set c : ℂ := if (0 : Fin (n + 1)) ∈ Δ then -1 else 1 with hc
      have hsign : ∀ k ∈ Δ, (-1 : ℂ) ^ ((Δ.map τ).filter (· < τ k)).card =
          c * (-1 : ℂ) ^ (Δ.filter (· < k)).card := by
        intro k hk
        rw [Finset.filter_map, card_map]
        by_cases h0 : (0 : Fin (n + 1)) ∈ Δ
        · rw [hc, ite_eq_left h0]
          by_cases hk0 : (k : ℕ) = 0
          · have hk0' : k = 0 := Fin.ext hk0
            have e1 : Δ.filter ((· < τ k) ∘ τ) = Δ.erase 0 := by
              ext x
              simp only [mem_filter, mem_erase, Function.comp_apply, Fin.lt_def, hval, hk0,
                ite_true]
              constructor
              · rintro ⟨hx, hlt⟩
                refine ⟨fun h => ?_, hx⟩
                rw [h] at hlt
                simp at hlt
              · rintro ⟨hx0, hx⟩
                refine ⟨hx, ?_⟩
                have : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext h)
                rw [ite_eq_right this]
                omega
            have e2 : Δ.filter (· < k) = ∅ := by
              refine Finset.filter_eq_empty_iff.mpr fun x _ hx => ?_
              rw [Fin.lt_def, hk0] at hx
              omega
            rw [e1, e2, card_erase_of_mem h0, card_empty, pow_zero, mul_one]
            obtain ⟨r, hr⟩ := heven
            have hpos : 0 < Δ.card := card_pos.mpr ⟨_, h0⟩
            rw [show Δ.card - 1 = 2 * (r - 1) + 1 by omega, pow_add, pow_mul]
            norm_num
          · have e1 : Δ.filter ((· < τ k) ∘ τ) = (Δ.filter (· < k)).erase 0 := by
              ext x
              simp only [mem_filter, mem_erase, Function.comp_apply, Fin.lt_def, hval,
                ite_eq_right hk0]
              constructor
              · rintro ⟨hx, hlt⟩
                by_cases hx0 : (x : ℕ) = 0
                · rw [ite_eq_left hx0] at hlt
                  omega
                · rw [ite_eq_right hx0] at hlt
                  exact ⟨fun h => hx0 (by rw [h]; rfl), hx, by omega⟩
              · rintro ⟨hx0, hx, hlt⟩
                have : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext h)
                rw [ite_eq_right this]
                exact ⟨hx, by omega⟩
            have hmem0 : (0 : Fin (n + 1)) ∈ Δ.filter (· < k) :=
              mem_filter.mpr ⟨h0, by rw [Fin.lt_def, Fin.val_zero]; omega⟩
            rw [e1, card_erase_of_mem hmem0]
            have hpos : 0 < (Δ.filter (· < k)).card := card_pos.mpr ⟨_, hmem0⟩
            obtain ⟨r, hr⟩ : ∃ r, (Δ.filter (· < k)).card = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
            rw [hr, Nat.add_sub_cancel, pow_succ]
            ring
        · rw [hc, ite_eq_right h0, one_mul]
          have hk0 : (k : ℕ) ≠ 0 := fun h => h0 (by rwa [show k = 0 from Fin.ext h] at hk)
          congr 2
          refine Finset.filter_congr fun x hx => ?_
          have hx0 : (x : ℕ) ≠ 0 := fun h => h0 (by rwa [show x = 0 from Fin.ext h] at hx)
          simp only [Function.comp_apply, Fin.lt_def, hval, ite_eq_right hx0, ite_eq_right hk0]
          omega
      have hcne : c ≠ 0 := by rw [hc]; split_ifs <;> norm_num
      have h2 : c * mgSum (cyclicShift ψ) T T' = 0 := by
        rw [← h, mgSum, ← hΔ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hsign k hk]
        simp only [cyclicShift]
        rw [← hτ]
        ring
      exact (mul_eq_zero.mp h2).resolve_left hcne

end ShiftReversal


/-! ## The plane joining -/

section Join

variable {a k b : ℕ}

theorem castAdd_mem_appendSet (X : Finset (Fin a)) (Y : Finset (Fin b)) (i : Fin a) :
    Fin.castAdd b i ∈ appendSet X Y ↔ i ∈ X := by
  simp only [appendSet, mem_union, mem_map]
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨y, _, he⟩)
    · have := congrArg Fin.val he
      simp at this
      rwa [show x = i from Fin.ext this] at hx
    · have := congrArg Fin.val he
      simp at this
      omega
  · intro h
    exact Or.inl ⟨i, h, rfl⟩

theorem natAdd_mem_appendSet (X : Finset (Fin a)) (Y : Finset (Fin b)) (j : Fin b) :
    Fin.natAdd a j ∈ appendSet X Y ↔ j ∈ Y := by
  simp only [appendSet, mem_union, mem_map]
  constructor
  · rintro (⟨x, _, he⟩ | ⟨y, hy, he⟩)
    · have := congrArg Fin.val he
      simp at this
      omega
    · have := congrArg Fin.val he
      simp at this
      rwa [show y = j from Fin.ext (by omega)] at hy
  · intro h
    exact Or.inr ⟨j, h, rfl⟩

/-- The places of `χ` among those of `ψ` and `φ`: `i ↦ i` for `i < a`, `i ↦ i + 2k` else. -/
def joinOuter (a k b : ℕ) : Fin (a + b) ↪o Fin ((a + k) + (k + b)) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) < a then (i : ℕ) else (i : ℕ) + 2 * k, by split_ifs <;> omega⟩) (by
      intro i j h
      rw [Fin.lt_def] at h ⊢
      simp only
      split_ifs <;> omega)

theorem joinOuter_val (i : Fin (a + b)) :
    (joinOuter a k b i : ℕ) = if (i : ℕ) < a then (i : ℕ) else (i : ℕ) + 2 * k := rfl

/-- (ii), **the plane joining**. -/
theorem caiFu_planeJoin {ψ : Finset (Fin (a + k)) → ℂ} {φ : Finset (Fin (k + b)) → ℂ}
    (hψ : CaiFuMatchgateIdentities ψ) (hφ : CaiFuMatchgateIdentities φ) :
    CaiFuMatchgateIdentities (planeJoin ψ φ) := by
  set eψ : Fin (a + k) ↪o Fin ((a + k) + (k + b)) := Fin.castAddOrderEmb (k + b)
  set eφ : Fin (k + b) ↪o Fin ((a + k) + (k + b)) := Fin.natAddOrderEmb (a + k)
  set A := (univ : Finset (Fin (a + k))).map eψ.toEmbedding
  set B := (univ : Finset (Fin (k + b))).map eφ.toEmbedding
  have hA : ∀ v, v ∈ A ↔ (v : ℕ) < a + k := by
    intro v
    simp only [A, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      simp [eψ]
    · intro h
      exact ⟨⟨v, h⟩, Fin.ext (by simp [eψ])⟩
  have hB : ∀ v, v ∈ B ↔ a + k ≤ (v : ℕ) := by
    intro v
    simp only [B, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      simp [eφ]
    · intro h
      exact ⟨⟨v - (a + k), by omega⟩, Fin.ext (by simp [eφ]; omega)⟩
  have hprod := MGIOn.nested (A := A) (B := B) (C := ∅)
    (fun x hx y hy => by rw [hA] at hx; rw [hB] at hy; rw [Fin.lt_def]; omega)
    (fun _ _ _ hz => absurd hz (by simp)) (fun _ _ _ hz => absurd hz (by simp))
    (f := pushOn eψ ψ) (g := pushOn eφ φ)
    (by rw [union_empty]; exact mgiOn_pushOn eψ hψ) (mgiOn_pushOn eφ hφ)
  have hU : A ∪ B ∪ ∅ = univ := by
    ext v
    simp only [union_empty, mem_union, hA, hB, mem_univ, iff_true]
    omega
  rw [hU] at hprod
  have hF : MGIOn univ (fun T => pushOn eψ ψ T * pushOn eφ φ T) := by
    refine hprod.congr fun T _ => ?_
    rw [union_empty, pushOn_inter _ _ _ _ (fun x => by simp [A]),
      pushOn_inter _ _ _ _ (fun x => by simp [B])]
  set lo : Fin k → Fin ((a + k) + (k + b)) := fun j => eψ (Fin.natAdd a j)
  set hi : Fin k → Fin ((a + k) + (k + b)) := fun j => eφ (Fin.castAdd b (Fin.rev j))
  have hlo_val : ∀ j, (lo j : ℕ) = a + j := fun j => by simp [lo, eψ]
  have hhi_val : ∀ j, (hi j : ℕ) = a + k + (k - 1 - j) := fun j => by
    simp [hi, eφ, Fin.val_rev]
    omega
  have hlo : StrictMono lo := fun i j h => by
    rw [Fin.lt_def, hlo_val, hlo_val]; rw [Fin.lt_def] at h; omega
  have hhi : StrictAnti hi := fun i j h => by
    rw [Fin.lt_def, hhi_val, hhi_val]; rw [Fin.lt_def] at h; have := j.isLt; omega
  have hlh : ∀ j, lo j < hi j := fun j => by
    rw [Fin.lt_def, hlo_val, hhi_val]; have := j.isLt; omega
  have hR := MGIOn.rainbow lo hi hlo hhi hlh univ univ _ hF (by simp) (by
    intro d _ x _ h1 h2
    rw [Fin.lt_def, hlo_val] at h1
    rw [Fin.lt_def, hhi_val] at h2
    have hx := x.isLt
    rw [mem_union]
    by_cases hd : (d : ℕ) < a + k
    · refine Or.inl (mem_image.mpr ⟨⟨d - a, by omega⟩, mem_univ _, Fin.ext ?_⟩)
      rw [hlo_val]
      simp only
      omega
    · refine Or.inr (mem_image.mpr ⟨⟨k - 1 - (d - (a + k)), by omega⟩, mem_univ _,
        Fin.ext ?_⟩)
      rw [hhi_val]
      simp only
      omega)
  have hset : univ \ (univ.image lo ∪ univ.image hi) =
      (univ : Finset (Fin (a + b))).map (joinOuter a k b).toEmbedding := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_image, mem_map,
      RelEmbedding.coe_toEmbedding, not_or, not_exists]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hv : (v : ℕ) < a
      · exact ⟨⟨v, by omega⟩, Fin.ext (by rw [joinOuter_val]; simp [hv])⟩
      · have hv2 : a + 2 * k ≤ (v : ℕ) := by
          by_contra hc
          by_cases hv3 : (v : ℕ) < a + k
          · exact h1 ⟨v - a, by omega⟩ (Fin.ext (by rw [hlo_val]; simp only; omega))
          · exact h2 ⟨k - 1 - (v - (a + k)), by omega⟩
              (Fin.ext (by rw [hhi_val]; simp only; omega))
        refine ⟨⟨v - 2 * k, by omega⟩, Fin.ext ?_⟩
        rw [joinOuter_val]
        simp only
        rw [ite_eq_right (by omega)]
        omega
    · rintro ⟨i, rfl⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := congrArg Fin.val hj
        rw [hlo_val, joinOuter_val] at this
        split_ifs at this <;> omega
      · have := congrArg Fin.val hj
        rw [hhi_val, joinOuter_val] at this
        have hj' := j.isLt
        split_ifs at this <;> omega
  rw [hset, mgiOn_map_iff] at hR
  rw [caiFu_iff_mgiOn]
  refine hR.congr fun S _ => ?_
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun Z _ => ?_
  set eχ := joinOuter a k b
  have heψ : ∀ x, (eψ x : ℕ) = x := fun x => by simp [eψ]
  have heφ : ∀ x, (eφ x : ℕ) = a + k + x := fun x => by simp [eφ]
  have hmS : ∀ w, eχ w ∈ S.map eχ.toEmbedding ↔ w ∈ S := fun w => by
    simp only [mem_map, RelEmbedding.coe_toEmbedding, eχ.injective.eq_iff, exists_eq_right]
  have hnS : ∀ v : Fin ((a + k) + (k + b)), a ≤ (v : ℕ) → (v : ℕ) < a + 2 * k →
      v ∉ S.map eχ.toEmbedding := by
    intro v h1 h2 hv
    obtain ⟨w, _, hw⟩ := mem_map.mp hv
    have := congrArg Fin.val hw
    simp only [RelEmbedding.coe_toEmbedding, eχ, joinOuter_val] at this
    split_ifs at this <;> omega
  have hnlo : ∀ v : Fin ((a + k) + (k + b)), ¬ (a ≤ (v : ℕ) ∧ (v : ℕ) < a + k) →
      v ∉ Z.image lo := by
    intro v h hv
    obtain ⟨j, _, hj⟩ := mem_image.mp hv
    have := congrArg Fin.val hj
    rw [hlo_val] at this
    have := j.isLt
    omega
  have hnhi : ∀ v : Fin ((a + k) + (k + b)), ¬ (a + k ≤ (v : ℕ) ∧ (v : ℕ) < a + 2 * k) →
      v ∉ Z.image hi := by
    intro v h hv
    obtain ⟨j, _, hj⟩ := mem_image.mp hv
    have := congrArg Fin.val hj
    rw [hhi_val] at this
    have := j.isLt
    omega
  congr 1
  · unfold pushOn
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    induction i using Fin.addCases with
    | left i' =>
      have hi' := i'.isLt
      have e : eψ (Fin.castAdd k i') = eχ (Fin.castAdd b i') :=
        Fin.ext (by rw [heψ, joinOuter_val]; simp [hi'])
      rw [castAdd_mem_appendSet, e, hmS]
      simp only [leftSet, mem_filter, mem_univ, true_and]
      have h1 := hnlo (eχ (Fin.castAdd b i')) (by rw [← e, heψ]; simp)
      have h2 := hnhi (eχ (Fin.castAdd b i')) (by rw [← e, heψ]; simp; omega)
      tauto
    | right j =>
      have hj := j.isLt
      have e : eψ (Fin.natAdd a j) = lo j := rfl
      rw [natAdd_mem_appendSet, e, (hlo.injective.mem_finset_image)]
      have h1 := hnS (lo j) (by rw [hlo_val]; omega) (by rw [hlo_val]; omega)
      have h2 := hnhi (lo j) (by rw [hlo_val]; omega)
      tauto
  · unfold pushOn
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    induction i using Fin.addCases with
    | left j =>
      have hj := j.isLt
      have e : eφ (Fin.castAdd b j) = hi (Fin.rev j) := by
        simp only [hi, Fin.rev_rev]
      rw [castAdd_mem_appendSet, e, (hhi.injective.mem_finset_image), mem_revSet]
      have h1 := hnS (hi (Fin.rev j)) (by rw [hhi_val]; omega) (by rw [hhi_val]; omega)
      have h2 := hnlo (hi (Fin.rev j)) (by rw [hhi_val]; omega)
      tauto
    | right j' =>
      have hj' := j'.isLt
      have e : eφ (Fin.natAdd k j') = eχ (Fin.natAdd a j') :=
        Fin.ext (by rw [heφ, joinOuter_val]; simp; omega)
      rw [natAdd_mem_appendSet, e, hmS]
      simp only [rightSet, mem_filter, mem_univ, true_and]
      have h1 := hnlo (eχ (Fin.natAdd a j')) (by rw [← e, heφ]; simp)
      have h2 := hnhi (eχ (Fin.natAdd a j')) (by rw [← e, heφ]; simp; omega)
      tauto

end Join


/-! ## Strings of blocks -/

section Blocks

variable {l : ℕ}

/-- The place of bit `j` of block `B`. -/
def bpos {K : ℕ} (B : Fin K) (j : Fin l) : Fin (K * l) := finProdFinEquiv (B, j)

theorem bpos_val {K : ℕ} (B : Fin K) (j : Fin l) : (bpos B j : ℕ) = j + l * B := rfl

theorem bpos_divMod {K : ℕ} (v : Fin (K * l)) : bpos v.divNat v.modNat = v :=
  finProdFinEquiv.apply_symm_apply v

theorem divNat_bpos {K : ℕ} (B : Fin K) (j : Fin l) : (bpos B j).divNat = B :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (B, j))

theorem modNat_bpos {K : ℕ} (B : Fin K) (j : Fin l) : (bpos B j).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (B, j))

theorem bpos_inj {K : ℕ} {B B' : Fin K} {j j' : Fin l} :
    bpos B j = bpos B' j' ↔ B = B' ∧ j = j' := by
  unfold bpos
  rw [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem lex_lt_nat {B B' j j' : ℕ} (hj : j < l) (hj' : j' < l) :
    j + l * B < j' + l * B' ↔ B < B' ∨ (B = B' ∧ j < j') := by
  constructor
  · intro h
    rcases lt_trichotomy B B' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_left l (show B' + 1 ≤ B by omega)
      rw [mul_add, mul_one] at this
      omega
  · rintro (h1 | ⟨rfl, h2⟩)
    · have := Nat.mul_le_mul_left l (show B + 1 ≤ B' by omega)
      rw [mul_add, mul_one] at this
      omega
    · omega

theorem bpos_lt_iff {K : ℕ} {B B' : Fin K} {j j' : Fin l} :
    bpos B j < bpos B' j' ↔ B < B' ∨ (B = B' ∧ j < j') := by
  rw [Fin.lt_def, bpos_val, bpos_val, lex_lt_nat j.isLt j'.isLt, Fin.lt_def, Fin.lt_def,
    Fin.ext_iff]

theorem mem_blockSet {N : ℕ} (ξ : Fin N → Finset (Fin l)) (i : Fin N) (j : Fin l) :
    bpos i j ∈ blockSet N l ξ ↔ j ∈ ξ i := by
  unfold blockSet bpos
  rw [mem_filter, Equiv.symm_apply_apply]
  simp

theorem blockPart_blockSet {N : ℕ} (ξ : Fin N → Finset (Fin l)) (i : Fin N) :
    blockPart (blockSet N l ξ) i = ξ i := by
  ext j
  simp only [blockPart, mem_filter, mem_univ, true_and]
  exact mem_blockSet ξ i j

theorem blockSet_blockPart {N : ℕ} (S : Finset (Fin (N * l))) :
    blockSet N l (blockPart S) = S := by
  ext v
  rw [← bpos_divMod v, mem_blockSet]
  simp only [blockPart, mem_filter, mem_univ, true_and]
  rfl

/-- Strings of `N` blocks of `l` bits are functions of `N l` bits. -/
def blockStringEquiv (N l : ℕ) : (Fin N → Finset (Fin l)) ≃ Finset (Fin (N * l)) where
  toFun := blockSet N l
  invFun := blockPart
  left_inv ξ := funext (blockPart_blockSet ξ)
  right_inv := blockSet_blockPart

theorem blockSet_two (x y : Finset (Fin l)) :
    blockSet 2 l ![x, y] = joinSet l x (revSet l y) := by
  ext v
  rw [← bpos_divMod v, mem_blockSet]
  generalize v.divNat = B
  generalize v.modNat = j
  match B with
  | ⟨0, _⟩ =>
    have e : bpos (0 : Fin 2) j = rowPlace l j := Fin.ext (by rw [bpos_val, rowPlace_val]; simp)
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, e, rowPlace_mem_joinSet]
    simp
  | ⟨1, _⟩ =>
    have e : bpos (1 : Fin 2) j = colPlace l (Fin.rev j) :=
      Fin.ext (by rw [bpos_val, colPlace_val, Fin.val_rev]; simp; have := j.isLt; omega)
    rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, e, colPlace_mem_joinSet, mem_revSet,
      Fin.rev_rev]
    simp

/-- The block embedding along a strictly increasing map of the blocks. -/
def blockEmb {N K : ℕ} (β : Fin N → Fin K) (hβ : StrictMono β) : Fin (N * l) ↪o Fin (K * l) :=
  OrderEmbedding.ofStrictMono (fun p => bpos (β p.divNat) p.modNat) (by
    intro p q h
    have h' : bpos p.divNat p.modNat < bpos q.divNat q.modNat := by
      rwa [bpos_divMod, bpos_divMod]
    rw [bpos_lt_iff] at h' ⊢
    rcases h' with h1 | ⟨h1, h2⟩
    · exact Or.inl (hβ h1)
    · exact Or.inr ⟨by rw [h1], h2⟩)

theorem blockEmb_bpos {N K : ℕ} (β : Fin N → Fin K) (hβ : StrictMono β) (i : Fin N)
    (j : Fin l) : blockEmb β hβ (bpos i j) = bpos (β i) j := by
  show bpos (β (bpos i j).divNat) (bpos i j).modNat = _
  rw [divNat_bpos, modNat_bpos]

theorem filter_blockEmb {N K : ℕ} (β : Fin N → Fin K) (hβ : StrictMono β)
    (U : Finset (Fin (K * l))) :
    univ.filter (fun p => blockEmb β hβ p ∈ U) =
      blockSet N l (fun i => univ.filter fun j => bpos (β i) j ∈ U) := by
  ext p
  rw [← bpos_divMod p, mem_blockSet, mem_filter, blockEmb_bpos]
  simp

/-- The places of the blocks in `I`. -/
def blockPlaces {K : ℕ} (l : ℕ) (I : Finset (Fin K)) : Finset (Fin (K * l)) :=
  univ.filter fun v => v.divNat ∈ I

theorem mem_blockPlaces {K : ℕ} (I : Finset (Fin K)) (B : Fin K) (j : Fin l) :
    bpos B j ∈ blockPlaces l I ↔ B ∈ I := by
  simp [blockPlaces, divNat_bpos]

theorem blockPlaces_union {K : ℕ} (I J : Finset (Fin K)) :
    blockPlaces l I ∪ blockPlaces l J = blockPlaces l (I ∪ J) := by
  ext v
  simp [blockPlaces]

theorem blockPlaces_lt {K : ℕ} {I J : Finset (Fin K)} (h : ∀ B ∈ I, ∀ B' ∈ J, B < B') :
    ∀ x ∈ blockPlaces l I, ∀ y ∈ blockPlaces l J, x < y := by
  intro x hx y hy
  rw [← bpos_divMod x, mem_blockPlaces] at hx
  rw [← bpos_divMod y, mem_blockPlaces] at hy
  rw [← bpos_divMod x, ← bpos_divMod y, bpos_lt_iff]
  exact Or.inl (h _ hx _ hy)

theorem map_blockEmb {N K : ℕ} (β : Fin N → Fin K) (hβ : StrictMono β) :
    (univ : Finset (Fin (N * l))).map (blockEmb β hβ).toEmbedding = blockPlaces l (univ.image β) := by
  ext v
  rw [← bpos_divMod v, mem_blockPlaces]
  generalize v.divNat = B
  generalize v.modNat = j
  simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding, mem_image]
  constructor
  · rintro ⟨p, hp⟩
    rw [← bpos_divMod p, blockEmb_bpos, bpos_inj] at hp
    exact ⟨_, hp.1⟩
  · rintro ⟨i, rfl⟩
    exact ⟨bpos i j, blockEmb_bpos β hβ i j⟩

/-- The interval of blocks `[lo, hi]`. -/
def bIcc (K lo hi : ℕ) : Finset (Fin K) := univ.filter fun B => lo ≤ (B : ℕ) ∧ (B : ℕ) ≤ hi

theorem mem_bIcc {K a b : ℕ} (B : Fin K) : B ∈ bIcc K a b ↔ a ≤ (B : ℕ) ∧ (B : ℕ) ≤ b := by
  simp [bIcc]


/-- The blocks `lo ≤ B < hi`. -/
def bIco (K lo hi : ℕ) : Finset (Fin K) := univ.filter fun B => lo ≤ (B : ℕ) ∧ (B : ℕ) < hi

theorem mem_bIco {K a b : ℕ} (B : Fin K) : B ∈ bIco K a b ↔ a ≤ (B : ℕ) ∧ (B : ℕ) < b := by
  simp [bIco]

theorem mem_image_blockMap {N K : ℕ} (β : Fin N → Fin K) (τ : Fin l → Fin l)
    (ζ : Fin N → Finset (Fin l)) (B : Fin K) (j : Fin l) :
    bpos B j ∈ (blockSet N l ζ).image (fun p => bpos (β p.divNat) (τ p.modNat)) ↔
      ∃ i, β i = B ∧ ∃ j' ∈ ζ i, τ j' = j := by
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← bpos_divMod p, mem_blockSet] at hp
    rw [bpos_inj] at he
    exact ⟨_, he.1, _, hp, he.2⟩
  · rintro ⟨i, rfl, j', hj', rfl⟩
    refine ⟨bpos i j', (mem_blockSet ζ i j').mpr hj', ?_⟩
    rw [divNat_bpos, modNat_bpos]

end Blocks



/-! ### Rainbows of blocks -/

section BlockRainbow

variable {l : ℕ}

/-- Bit `j` of block `i` of the lower side of a rainbow of blocks starting at block `s`. -/
def rbLo (K s n l : ℕ) (h : s + 2 * n ≤ K) (p : Fin (n * l)) : Fin (K * l) :=
  bpos (⟨s + p.divNat, by have := p.divNat.isLt; omega⟩ : Fin K) p.modNat

/-- Its partner on the upper side: block `s + 2n - 1 - i`, bit `l - 1 - j`. -/
def rbHi (K s n l : ℕ) (h : s + 2 * n ≤ K) (p : Fin (n * l)) : Fin (K * l) :=
  bpos (⟨s + 2 * n - 1 - p.divNat, by have := p.divNat.isLt; omega⟩ : Fin K) (Fin.rev p.modNat)

theorem rbLo_bpos {K s n : ℕ} (h : s + 2 * n ≤ K) (i : Fin n) (j : Fin l) :
    rbLo K s n l h (bpos i j) = bpos ⟨s + i, by omega⟩ j := by
  simp only [rbLo, divNat_bpos, modNat_bpos]

theorem rbHi_bpos {K s n : ℕ} (h : s + 2 * n ≤ K) (i : Fin n) (j : Fin l) :
    rbHi K s n l h (bpos i j) = bpos ⟨s + 2 * n - 1 - i, by omega⟩ (Fin.rev j) := by
  simp only [rbHi, divNat_bpos, modNat_bpos]

theorem mem_image_rbLo {K s n : ℕ} (h : s + 2 * n ≤ K) (ζ : Fin n → Finset (Fin l)) (B : Fin K)
    (j : Fin l) : bpos B j ∈ (blockSet n l ζ).image (rbLo K s n l h) ↔
      ∃ i : Fin n, s + (i : ℕ) = B ∧ j ∈ ζ i := by
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← bpos_divMod p, mem_blockSet] at hp
    rw [← bpos_divMod p, rbLo_bpos, bpos_inj, Fin.ext_iff] at he
    exact ⟨_, he.1, by rw [← he.2]; exact hp⟩
  · rintro ⟨i, hi, hj⟩
    refine ⟨bpos i j, (mem_blockSet ζ i j).mpr hj, ?_⟩
    rw [rbLo_bpos, bpos_inj, Fin.ext_iff]
    exact ⟨hi, rfl⟩

theorem mem_image_rbHi {K s n : ℕ} (h : s + 2 * n ≤ K) (ζ : Fin n → Finset (Fin l)) (B : Fin K)
    (j : Fin l) : bpos B j ∈ (blockSet n l ζ).image (rbHi K s n l h) ↔
      ∃ i : Fin n, s + 2 * n - 1 - (i : ℕ) = B ∧ Fin.rev j ∈ ζ i := by
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← bpos_divMod p, mem_blockSet] at hp
    rw [← bpos_divMod p, rbHi_bpos, bpos_inj, Fin.ext_iff] at he
    refine ⟨_, he.1, ?_⟩
    rw [← he.2, Fin.rev_rev]; exact hp
  · rintro ⟨i, hi, hj⟩
    refine ⟨bpos i (Fin.rev j), (mem_blockSet ζ i _).mpr hj, ?_⟩
    rw [rbHi_bpos, bpos_inj, Fin.ext_iff, Fin.rev_rev]
    exact ⟨hi, rfl⟩

theorem mem_rb {K s n : ℕ} (h : s + 2 * n ≤ K) (v : Fin (K * l)) :
    v ∈ univ.image (rbLo K s n l h) ∪ univ.image (rbHi K s n l h) ↔
      v ∈ blockPlaces l (bIco K s (s + 2 * n)) := by
  rw [← bpos_divMod v, mem_blockPlaces, mem_bIco]
  generalize v.divNat = B
  generalize v.modNat = j
  have hB := B.isLt
  simp only [mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · rw [← bpos_divMod p, rbLo_bpos, bpos_inj, Fin.ext_iff] at hp
      have := p.divNat.isLt
      simp only at hp
      omega
    · rw [← bpos_divMod p, rbHi_bpos, bpos_inj, Fin.ext_iff] at hp
      have := p.divNat.isLt
      simp only at hp
      omega
  · intro hB'
    by_cases h1 : (B : ℕ) < s + n
    · refine Or.inl ⟨bpos ⟨B - s, by omega⟩ j, ?_⟩
      rw [rbLo_bpos, bpos_inj, Fin.ext_iff]
      exact ⟨by simp only; omega, rfl⟩
    · refine Or.inr ⟨bpos ⟨s + 2 * n - 1 - B, by omega⟩ (Fin.rev j), ?_⟩
      rw [rbHi_bpos, bpos_inj, Fin.ext_iff, Fin.rev_rev]
      exact ⟨by simp only; omega, rfl⟩

/-- **Closing a rainbow of blocks** `[s, s + 2n - 1]` of `D`. -/
theorem MGIOn.blockRainbow {K s n : ℕ} (h : s + 2 * n ≤ K) {D : Finset (Fin (K * l))}
    {f : Finset (Fin (K * l)) → ℂ} (hf : MGIOn D f) (hD : blockPlaces l (bIco K s (s + 2 * n)) ⊆ D) :
    MGIOn (D \ blockPlaces l (bIco K s (s + 2 * n))) (fun T => ∑ Z : Finset (Fin (n * l)),
      f (T ∪ Z.image (rbLo K s n l h) ∪ Z.image (rbHi K s n l h))) := by
  have hlo : StrictMono (rbLo K s n l h) := by
    intro p q hpq
    have h' : bpos p.divNat p.modNat < bpos q.divNat q.modNat := by rwa [bpos_divMod, bpos_divMod]
    rw [bpos_lt_iff] at h'
    rw [← bpos_divMod p, ← bpos_divMod q, rbLo_bpos, rbLo_bpos, bpos_lt_iff, Fin.lt_def, Fin.ext_iff]
    rw [Fin.lt_def, Fin.ext_iff] at h'
    simp only
    omega
  have hhi : StrictAnti (rbHi K s n l h) := by
    intro p q hpq
    have h' : bpos p.divNat p.modNat < bpos q.divNat q.modNat := by rwa [bpos_divMod, bpos_divMod]
    rw [bpos_lt_iff] at h'
    rw [← bpos_divMod p, ← bpos_divMod q, rbHi_bpos, rbHi_bpos, bpos_lt_iff, Fin.lt_def, Fin.ext_iff]
    have := q.divNat.isLt
    rcases h' with h1 | ⟨h1, h2⟩
    · rw [Fin.lt_def] at h1
      left; simp only; omega
    · right; refine ⟨by simp only; rw [h1], Fin.rev_lt_rev.mpr h2⟩
  have hlh : ∀ p, rbLo K s n l h p < rbHi K s n l h p := by
    intro p
    rw [← bpos_divMod p, rbLo_bpos, rbHi_bpos, bpos_lt_iff, Fin.lt_def]
    have := p.divNat.isLt
    left; simp only; omega
  have hR := MGIOn.rainbow _ _ hlo hhi hlh univ D f hf
    (fun x _ => ⟨hD ((mem_rb h _).mp (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))),
      hD ((mem_rb h _).mp (mem_union_right _ (mem_image_of_mem _ (mem_univ x))))⟩)
    (by
      intro d _ x _ h1 h2
      rw [mem_rb h]
      rw [← bpos_divMod x, rbLo_bpos] at h1
      rw [← bpos_divMod x, rbHi_bpos] at h2
      rw [← bpos_divMod d] at h1 h2 ⊢
      rw [bpos_lt_iff, Fin.lt_def, Fin.ext_iff] at h1 h2
      rw [mem_blockPlaces, mem_bIco]
      have := x.divNat.isLt
      simp only at h1 h2
      omega)
  have hset : D \ (univ.image (rbLo K s n l h) ∪ univ.image (rbHi K s n l h)) =
      D \ blockPlaces l (bIco K s (s + 2 * n)) := by
    ext v
    rw [mem_sdiff, mem_sdiff, mem_rb h]
  rw [hset] at hR
  refine hR.congr fun T _ => ?_
  rw [Finset.powerset_univ]

end BlockRainbow

/-! ## The site -/

section Site

variable {l n : ℕ}

theorem mgiOn_of_eq_empty {V : Type} [LinearOrder V] {D : Finset V} (h : D = ∅)
    (f : Finset V → ℂ) : MGIOn D f := by
  intro T hT T' hT'
  rw [h, subset_empty] at hT hT'
  rw [hT, hT', mgSum, symmDiff_self, bot_eq_empty, sum_empty]

theorem mem_blockPlaces_blockEmb {N K : ℕ} (β : Fin N → Fin K) (hβ : StrictMono β)
    (I : Finset (Fin K)) (hI : ∀ i, β i ∈ I) (x : Fin (N * l)) :
    blockEmb β hβ x ∈ blockPlaces l I := by
  rw [← bpos_divMod x, blockEmb_bpos, mem_blockPlaces]
  exact hI _

/-- The blocks of the vertex: `ξ` at `0`, `ζ_i` at `i`, `η` at `4n + 1`. -/
def vBlk (n : ℕ) (i : Fin (n + 2)) : Fin (4 * n + 2) :=
  ⟨if (i : ℕ) ≤ n then i else 4 * n + 1, by have := i.isLt; split_ifs <;> omega⟩

theorem vBlk_mono (n : ℕ) : StrictMono (vBlk n) := by
  intro i j h
  rw [Fin.lt_def] at h ⊢
  have := j.isLt
  simp only [vBlk]
  split_ifs <;> omega

/-- The blocks of the edge `i`: its first block at `2n - i`, its second at `2n + 1 + i`. -/
def eBlk (n : ℕ) (i : Fin n) (t : Fin 2) : Fin (4 * n + 2) :=
  ⟨if (t : ℕ) = 0 then 2 * n - i else 2 * n + 1 + i, by have := i.isLt; split_ifs <;> omega⟩

theorem eBlk_mono (n : ℕ) (i : Fin n) : StrictMono (eBlk n i) := by
  intro t t' h
  rw [Fin.lt_def] at h ⊢
  have := t'.isLt
  simp only [eBlk]
  split_ifs <;> omega

/-- The blocks of the satellite: block `i` at `3n + 1 + i`. -/
def sBlk (n : ℕ) (i : Fin n) : Fin (4 * n + 2) := ⟨3 * n + 1 + i, by have := i.isLt; omega⟩

theorem sBlk_mono (n : ℕ) : StrictMono (sBlk n) := by
  intro i j h
  rw [Fin.lt_def] at h ⊢
  simp only [sBlk]
  omega

/-- The two free blocks: `0` and `4n + 1`. -/
def oBlk (n : ℕ) (t : Fin 2) : Fin (4 * n + 2) :=
  ⟨if (t : ℕ) = 0 then 0 else 4 * n + 1, by split_ifs <;> omega⟩

theorem oBlk_mono (n : ℕ) : StrictMono (oBlk n) := by
  intro t t' h
  rw [Fin.lt_def] at h ⊢
  have := t'.isLt
  simp only [oBlk]
  split_ifs <;> omega

/-- The product of the signatures of the site, its places spread over `4n + 2` blocks. -/
def siteProd (n l : ℕ) (Θ : Finset (Fin (2 * l)) → ℂ) (Φv : Finset (Fin ((n + 2) * l)) → ℂ)
    (Φs : Finset (Fin (n * l)) → ℂ) : Finset (Fin ((4 * n + 2) * l)) → ℂ :=
  fun U => pushOn (blockEmb (vBlk n) (vBlk_mono n)) Φv U *
    ((∏ i, pushOn (blockEmb (eBlk n i) (eBlk_mono n i)) Θ U) *
      pushOn (blockEmb (sBlk n) (sBlk_mono n)) Φs U)

/-- The edges with index below `k`. -/
def edgeProd (n l : ℕ) (Θ : Finset (Fin (2 * l)) → ℂ) (k : ℕ) :
    Finset (Fin ((4 * n + 2) * l)) → ℂ :=
  fun U => ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
    pushOn (blockEmb (eBlk n i) (eBlk_mono n i)) Θ U

theorem edgeProd_mgi {Θ : Finset (Fin (2 * l)) → ℂ} (hΘ : CaiFuMatchgateIdentities Θ) :
    ∀ k ≤ n, MGIOn (blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - k) (2 * n + k)))
      (edgeProd n l Θ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine mgiOn_of_eq_empty ?_ _
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    rw [← bpos_divMod v, mem_blockPlaces, mem_bIcc] at hv
    omega
  | succ k ih =>
    intro hk
    have hN := ih (by omega)
    set i0 : Fin n := ⟨k, by omega⟩
    have hf := mgiOn_pushOn (blockEmb (eBlk n i0) (eBlk_mono n i0)) hΘ
    rw [map_blockEmb] at hf
    have hAC : blockPlaces l (univ.image (eBlk n i0)) =
        blockPlaces l (bIcc (4 * n + 2) (2 * n - k) (2 * n - k)) ∪
          blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 + k) (2 * n + 1 + k)) := by
      rw [blockPlaces_union]
      congr 1
      ext B
      simp only [mem_image, mem_univ, true_and, Fin.exists_fin_two, mem_union, mem_bIcc,
        Fin.ext_iff, eBlk, i0]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false]
      omega
    rw [hAC] at hf
    have hnest := MGIOn.nested
      (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) (2 * n - k) (2 * n - k))
        (J := bIcc (4 * n + 2) (2 * n + 1 - k) (2 * n + k))
        (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
      (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) (2 * n + 1 - k) (2 * n + k))
        (J := bIcc (4 * n + 2) (2 * n + 1 + k) (2 * n + 1 + k))
        (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
      (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) (2 * n - k) (2 * n - k))
        (J := bIcc (4 * n + 2) (2 * n + 1 + k) (2 * n + 1 + k))
        (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
      hf hN
    have hset : blockPlaces l (bIcc (4 * n + 2) (2 * n - k) (2 * n - k)) ∪
        blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - k) (2 * n + k)) ∪
        blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 + k) (2 * n + 1 + k)) =
        blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - (k + 1)) (2 * n + (k + 1))) := by
      rw [blockPlaces_union, blockPlaces_union]
      congr 1
      ext B
      simp only [mem_union, mem_bIcc]
      omega
    rw [hset] at hnest
    refine hnest.congr fun T _ => ?_
    have h1 : pushOn (blockEmb (eBlk n i0) (eBlk_mono n i0)) Θ
        (T ∩ (blockPlaces l (bIcc (4 * n + 2) (2 * n - k) (2 * n - k)) ∪
          blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 + k) (2 * n + 1 + k)))) =
        pushOn (blockEmb (eBlk n i0) (eBlk_mono n i0)) Θ T := by
      refine pushOn_inter _ _ _ _ fun x => ?_
      rw [← hAC]
      exact mem_blockPlaces_blockEmb _ _ _ (fun t => mem_image_of_mem _ (mem_univ t)) x
    have h2 : edgeProd n l Θ k (T ∩ blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - k) (2 * n + k))) =
        edgeProd n l Θ k T := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : (i : ℕ) < k := (mem_filter.mp hi).2
      refine pushOn_inter _ _ _ _ fun x => mem_blockPlaces_blockEmb _ _ _ (fun t => ?_) x
      rw [mem_bIcc]
      have := t.isLt
      simp only [eBlk]
      split_ifs <;> omega
    rw [h1, h2]
    have hfil : univ.filter (fun i : Fin n => (i : ℕ) < k + 1) =
        insert i0 (univ.filter (fun i : Fin n => (i : ℕ) < k)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i0]
      omega
    simp only [edgeProd]
    rw [hfil, prod_insert (by simp [i0])]

theorem siteProd_mgi {Θ : Finset (Fin (2 * l)) → ℂ} {Φv : Finset (Fin ((n + 2) * l)) → ℂ}
    {Φs : Finset (Fin (n * l)) → ℂ} (hΘ : CaiFuMatchgateIdentities Θ)
    (hΦv : CaiFuMatchgateIdentities Φv) (hΦs : CaiFuMatchgateIdentities Φs) :
    MGIOn univ (siteProd n l Θ Φv Φs) := by
  have hE := edgeProd_mgi (n := n) (l := l) hΘ n le_rfl
  have hS := mgiOn_pushOn (blockEmb (sBlk n) (sBlk_mono n)) hΦs
  rw [map_blockEmb] at hS
  have hSset : blockPlaces l (univ.image (sBlk n)) = blockPlaces l (bIcc (4 * n + 2) (3 * n + 1) (4 * n)) := by
    congr 1
    ext B
    simp only [mem_image, mem_univ, true_and, mem_bIcc, sBlk, Fin.ext_iff]
    constructor
    · rintro ⟨i, hi⟩; have := i.isLt; omega
    · intro h; exact ⟨⟨B - (3 * n + 1), by omega⟩, by simp only; omega⟩
  rw [hSset] at hS
  have hX := MGIOn.nested (C := ∅)
    (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) (2 * n + 1 - n) (2 * n + n))
      (J := bIcc (4 * n + 2) (3 * n + 1) (4 * n))
      (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
    (fun _ _ _ h => absurd h (by simp)) (fun _ _ _ h => absurd h (by simp))
    (by rw [union_empty]; exact hE) hS
  have hXset : blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - n) (2 * n + n)) ∪
      blockPlaces l (bIcc (4 * n + 2) (3 * n + 1) (4 * n)) ∪ ∅ =
      blockPlaces l (bIcc (4 * n + 2) (n + 1) (4 * n)) := by
    rw [union_empty, blockPlaces_union]
    congr 1
    ext B
    simp only [mem_union, mem_bIcc]
    omega
  rw [hXset] at hX
  have hV := mgiOn_pushOn (blockEmb (vBlk n) (vBlk_mono n)) hΦv
  rw [map_blockEmb] at hV
  have hVset : blockPlaces l (univ.image (vBlk n)) = blockPlaces l (bIcc (4 * n + 2) 0 n) ∪
      blockPlaces l (bIcc (4 * n + 2) (4 * n + 1) (4 * n + 1)) := by
    rw [blockPlaces_union]
    congr 1
    ext B
    simp only [mem_image, mem_univ, true_and, mem_union, mem_bIcc, vBlk, Fin.ext_iff]
    constructor
    · rintro ⟨i, hi⟩; have := i.isLt; split_ifs at hi <;> omega
    · intro h
      by_cases hB : (B : ℕ) ≤ n
      · exact ⟨⟨B, by omega⟩, by simp only; rw [ite_eq_left hB]⟩
      · exact ⟨⟨n + 1, by omega⟩, by simp only; rw [ite_eq_right (by omega)]; omega⟩
  rw [hVset] at hV
  have hF := MGIOn.nested
    (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) 0 n) (J := bIcc (4 * n + 2) (n + 1) (4 * n))
      (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
    (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) (n + 1) (4 * n))
      (J := bIcc (4 * n + 2) (4 * n + 1) (4 * n + 1))
      (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
    (blockPlaces_lt (l := l) (I := bIcc (4 * n + 2) 0 n)
      (J := bIcc (4 * n + 2) (4 * n + 1) (4 * n + 1))
      (fun B hB B' hB' => by rw [mem_bIcc] at hB hB'; rw [Fin.lt_def]; omega))
    hV hX
  have hFset : blockPlaces l (bIcc (4 * n + 2) 0 n) ∪ blockPlaces l (bIcc (4 * n + 2) (n + 1) (4 * n)) ∪
      blockPlaces l (bIcc (4 * n + 2) (4 * n + 1) (4 * n + 1)) = univ := by
    rw [blockPlaces_union, blockPlaces_union]
    refine Finset.eq_univ_of_forall fun v => ?_
    rw [← bpos_divMod v, mem_blockPlaces]
    simp only [mem_union, mem_bIcc]
    have := (v.divNat).isLt
    omega
  rw [hFset] at hF
  refine hF.congr fun T _ => ?_
  simp only [siteProd]
  rw [← hVset, pushOn_inter _ _ _ _ (fun x => mem_blockPlaces_blockEmb _ _ _
    (fun i => mem_image_of_mem _ (mem_univ i)) x)]
  congr 1
  rw [union_empty]
  have hEi : ∀ i : Fin n, ∀ x, blockEmb (eBlk n i) (eBlk_mono n i) x ∈
      blockPlaces l (bIcc (4 * n + 2) (n + 1) (4 * n)) := by
    intro i x
    refine mem_blockPlaces_blockEmb _ _ _ (fun t => ?_) x
    rw [mem_bIcc]
    have := t.isLt
    have := i.isLt
    simp only [eBlk]
    split_ifs <;> omega
  have hEi' : ∀ i : Fin n, ∀ x, blockEmb (eBlk n i) (eBlk_mono n i) x ∈
      blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - n) (2 * n + n)) := by
    intro i x
    refine mem_blockPlaces_blockEmb _ _ _ (fun t => ?_) x
    rw [mem_bIcc]
    have := t.isLt
    have := i.isLt
    simp only [eBlk]
    split_ifs <;> omega
  have hEprod : edgeProd n l Θ n (T ∩ blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - n) (2 * n + n))) =
      ∏ i, pushOn (blockEmb (eBlk n i) (eBlk_mono n i)) Θ T := by
    simp only [edgeProd]
    rw [show univ.filter (fun i : Fin n => (i : ℕ) < n) = univ from
      Finset.filter_true_of_mem fun i _ => i.isLt]
    refine Finset.prod_congr rfl fun i _ => pushOn_inter _ _ _ _ (hEi' i)
  have hXl : T ∩ blockPlaces l (bIcc (4 * n + 2) (n + 1) (4 * n)) ∩
      blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - n) (2 * n + n)) =
      T ∩ blockPlaces l (bIcc (4 * n + 2) (2 * n + 1 - n) (2 * n + n)) := by
    ext v
    simp only [mem_inter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [← bpos_divMod v, mem_blockPlaces, mem_bIcc] at h3 ⊢
      omega
  have hS1 : ∀ x, blockEmb (sBlk n) (sBlk_mono n) x ∈
      blockPlaces l (bIcc (4 * n + 2) (3 * n + 1) (4 * n)) := fun x =>
    mem_blockPlaces_blockEmb _ _ _ (fun i => by rw [mem_bIcc]; have := i.isLt; simp only [sBlk]; omega) x
  have hS2 : ∀ x, blockEmb (sBlk n) (sBlk_mono n) x ∈
      blockPlaces l (bIcc (4 * n + 2) (n + 1) (4 * n)) := fun x =>
    mem_blockPlaces_blockEmb _ _ _ (fun i => by rw [mem_bIcc]; have := i.isLt; simp only [sBlk]; omega) x
  rw [hXl, hEprod, pushOn_inter _ _ _ _ hS1, pushOn_inter _ _ _ _ hS2]


theorem mem_map_blockEmb {N K : ℕ} (β : Fin N → Fin K) (hβ : StrictMono β)
    (ζ : Fin N → Finset (Fin l)) (B : Fin K) (j : Fin l) :
    bpos B j ∈ (blockSet N l ζ).map (blockEmb β hβ).toEmbedding ↔ ∃ i, β i = B ∧ j ∈ ζ i := by
  simp only [mem_map, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← bpos_divMod p, mem_blockSet] at hp
    rw [← bpos_divMod p, blockEmb_bpos, bpos_inj] at he
    exact ⟨_, he.1, by rw [← he.2]; exact hp⟩
  · rintro ⟨i, rfl, hj⟩
    exact ⟨bpos i j, (mem_blockSet ζ i j).mpr hj, blockEmb_bpos β hβ i j⟩

/-- **The site is a matchgate signature on two blocks** (plane joining). -/
theorem caiFu_siteFunction_plane {Θ : Finset (Fin (2 * l)) → ℂ}
    {Φv : Finset (Fin ((n + 2) * l)) → ℂ} {Φs : Finset (Fin (n * l)) → ℂ}
    (hΘ : CaiFuMatchgateIdentities Θ) (hΦv : CaiFuMatchgateIdentities Φv)
    (hΦs : CaiFuMatchgateIdentities Φs) :
    CaiFuMatchgateIdentities (siteFunction l n false Θ Φv Φs) := by
  have h0 := siteProd_mgi (n := n) (l := l) hΘ hΦv hΦs
  have hK1 : 1 + 2 * n ≤ 4 * n + 2 := by omega
  have h1 := h0.blockRainbow hK1 (subset_univ _)
  have hK2 : (2 * n + 1) + 2 * n ≤ 4 * n + 2 := by omega
  have hsub : blockPlaces l (bIco (4 * n + 2) (2 * n + 1) (2 * n + 1 + 2 * n)) ⊆
      univ \ blockPlaces l (bIco (4 * n + 2) 1 (1 + 2 * n)) := by
    intro v hv
    rw [mem_sdiff]
    refine ⟨mem_univ _, fun h => ?_⟩
    rw [← bpos_divMod v, mem_blockPlaces, mem_bIco] at hv h
    omega
  have h2 := h1.blockRainbow hK2 hsub
  have hset : (univ \ blockPlaces l (bIco (4 * n + 2) 1 (1 + 2 * n))) \
      blockPlaces l (bIco (4 * n + 2) (2 * n + 1) (2 * n + 1 + 2 * n)) =
      univ.map (blockEmb (l := l) (oBlk n) (oBlk_mono n)).toEmbedding := by
    rw [map_blockEmb]
    ext v
    rw [← bpos_divMod v, mem_sdiff, mem_sdiff, mem_blockPlaces, mem_blockPlaces, mem_blockPlaces, mem_bIco,
      mem_bIco]
    simp only [mem_univ, true_and, mem_image, Fin.exists_fin_two, oBlk, Fin.ext_iff,
      Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false]
    have := (v.divNat).isLt
    omega
  rw [hset, mgiOn_map_iff] at h2
  rw [caiFu_iff_mgiOn]
  refine h2.congr fun S _ => ?_
  set ξ := blockPart S 0
  set η := blockPart S 1
  set eO := blockEmb (l := l) (oBlk n) (oBlk_mono n)
  rw [Finset.sum_comm]
  simp only [siteFunction, siteValue]
  refine (Fintype.sum_equiv (blockStringEquiv n l) _ _ fun ζ => ?_).symm
  refine Fintype.sum_equiv (blockStringEquiv n l) _ _ fun bb => ?_
  simp only [blockStringEquiv, Equiv.coe_fn_mk]
  set U := S.map eO.toEmbedding ∪ (blockSet n l bb).image (rbLo (4 * n + 2) (2 * n + 1) n l hK2) ∪
    (blockSet n l bb).image (rbHi (4 * n + 2) (2 * n + 1) n l hK2) ∪
    (blockSet n l ζ).image (rbLo (4 * n + 2) 1 n l hK1) ∪
    (blockSet n l ζ).image (rbHi (4 * n + 2) 1 n l hK1)
  have hS : S = blockSet 2 l (blockPart S) := (blockSet_blockPart S).symm
  have hU : ∀ (B : Fin (4 * n + 2)) (j : Fin l), bpos B j ∈ U ↔
      (((B : ℕ) = 0 ∧ j ∈ ξ) ∨ ((B : ℕ) = 4 * n + 1 ∧ j ∈ η)) ∨
      (∃ i : Fin n, 2 * n + 1 + (i : ℕ) = B ∧ j ∈ bb i) ∨
      (∃ i : Fin n, 2 * n + 1 + 2 * n - 1 - (i : ℕ) = B ∧ Fin.rev j ∈ bb i) ∨
      (∃ i : Fin n, 1 + (i : ℕ) = B ∧ j ∈ ζ i) ∨
      (∃ i : Fin n, 1 + 2 * n - 1 - (i : ℕ) = B ∧ Fin.rev j ∈ ζ i) := by
    intro B j
    simp only [U, mem_union]
    rw [mem_image_rbLo, mem_image_rbHi, mem_image_rbLo, mem_image_rbHi]
    conv_lhs => rw [hS]
    rw [mem_map_blockEmb, Fin.exists_fin_two]
    simp only [oBlk, Fin.ext_iff, Fin.isValue, Fin.val_zero, Fin.val_one, ite_true,
      one_ne_zero, ite_false]
    have e1 : ((0 : ℕ) = B ↔ (B : ℕ) = 0) := eq_comm
    have e2 : ((4 * n + 1 : ℕ) = B ↔ (B : ℕ) = 4 * n + 1) := eq_comm
    rw [e1, e2]
    simp only [or_assoc]
    exact Iff.rfl
  simp only [siteProd, pushOn, filter_blockEmb]
  rw [mul_assoc]
  have hn : ∀ i : Fin n, (i : ℕ) < n := fun i => i.isLt
  congr 2
  · -- the vertex
    congr 1
    funext i
    ext j
    simp only [mem_filter, mem_univ, true_and]
    refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i' => ?_) i) i
    · have hv : ((vBlk n 0 : Fin (4 * n + 2)) : ℕ) = 0 := by simp [vBlk]
      simp only [vertexBlocks, Fin.cons_zero]
      rw [hU, hv]
      refine Iff.symm ?_
      constructor
      · rintro ((⟨h, hj⟩ | ⟨h, hj⟩) | ⟨i, h, hj⟩ | ⟨i, h, hj⟩ | ⟨i, h, hj⟩ | ⟨i, h, hj⟩)
        · exact hj
        · exfalso; omega
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
      · intro hj; exact Or.inl (Or.inl ⟨rfl, hj⟩)
    · have hv : ((vBlk n (Fin.last n).succ : Fin (4 * n + 2)) : ℕ) = 4 * n + 1 := by
        simp [vBlk]
      simp only [vertexBlocks, Fin.cons_succ, Fin.snoc_last]
      rw [hU, hv]
      refine Iff.symm ?_
      constructor
      · rintro ((⟨h, hj⟩ | ⟨h, hj⟩) | ⟨i, h, hj⟩ | ⟨i, h, hj⟩ | ⟨i, h, hj⟩ | ⟨i, h, hj⟩)
        · exfalso; omega
        · exact hj
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
      · intro hj; exact Or.inl (Or.inr ⟨rfl, hj⟩)
    · have hv : ((vBlk n i'.castSucc.succ : Fin (4 * n + 2)) : ℕ) = 1 + i' := by
        have := hn i'
        simp only [vBlk, Fin.val_succ, Fin.val_castSucc]
        rw [ite_eq_left (by omega)]
        omega
      simp only [vertexBlocks, Fin.cons_succ, Fin.snoc_castSucc]
      rw [hU, hv]
      have := hn i'
      refine Iff.symm ?_
      constructor
      · rintro ((⟨h, hj⟩ | ⟨h, hj⟩) | ⟨i, h, hj⟩ | ⟨i, h, hj⟩ | ⟨i, h, hj⟩ | ⟨i, h, hj⟩)
        · exfalso; omega
        · exfalso; omega
        · exfalso; have := hn i; omega
        · exfalso; have := hn i; omega
        · obtain rfl : i = i' := Fin.ext (by omega)
          exact hj
        · exfalso; have := hn i; omega
      · intro hj; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i', rfl, hj⟩)))
  · -- the edges
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hn i
    simp only [twoBlockValue, facing, Bool.false_eq_true, ite_false]
    rw [← blockSet_two]
    congr 2
    funext t
    ext j
    simp only [mem_filter, mem_univ, true_and]
    fin_cases t
    · have hv : ((eBlk n i 0 : Fin (4 * n + 2)) : ℕ) = 2 * n - i := by simp [eBlk]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hU, hv, mem_revSet]
      refine Iff.symm ?_
      constructor
      · rintro ((⟨h, hj⟩ | ⟨h, hj⟩) | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩)
        · exfalso; omega
        · exfalso; omega
        · exfalso; have := hn i''; omega
        · exfalso; have := hn i''; omega
        · exfalso; have := hn i''; omega
        · obtain rfl : i'' = i := Fin.ext (by have := hn i''; omega)
          exact hj
      · intro hj
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, hj⟩)))
    · have hv : ((eBlk n i 1 : Fin (4 * n + 2)) : ℕ) = 2 * n + 1 + i := by simp [eBlk]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hU, hv]
      refine Iff.symm ?_
      constructor
      · rintro ((⟨h, hj⟩ | ⟨h, hj⟩) | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩)
        · exfalso; omega
        · exfalso; omega
        · obtain rfl : i'' = i := Fin.ext (by omega)
          exact hj
        · exfalso; have := hn i''; omega
        · exfalso; have := hn i''; omega
        · exfalso; have := hn i''; omega
      · intro hj
        exact Or.inr (Or.inl ⟨i, rfl, hj⟩)
  · -- the satellite
    congr 1
    congr 1
    funext i
    ext j
    simp only [mem_filter, mem_univ, true_and, facing, Bool.false_eq_true, ite_false]
    rw [mem_revSet, hU]
    have := hn i
    have hv : ((sBlk n i : Fin (4 * n + 2)) : ℕ) = 3 * n + 1 + i := rfl
    rw [hv]
    refine Iff.symm ?_
    constructor
    · rintro ((⟨h, hj⟩ | ⟨h, hj⟩) | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩ | ⟨i'', h, hj⟩)
      · exfalso; omega
      · exfalso; omega
      · exfalso; have := hn i''; omega
      · obtain rfl : i'' = Fin.rev i := Fin.ext (by rw [Fin.val_rev]; have := hn i''; omega)
        exact hj
      · exfalso; have := hn i''; omega
      · exfalso; have := hn i''; omega
    · intro hj
      exact Or.inr (Or.inr (Or.inl ⟨Fin.rev i, by rw [Fin.val_rev]; omega, hj⟩))


/-! ### The direct joining -/

/-- `Θ'(x, y) = Θ(rev x, rev y)`, the edge signature conjugated on both blocks by the reversal. -/
def revConj (l : ℕ) (Θ : Finset (Fin (2 * l)) → ℂ) : Finset (Fin (2 * l)) → ℂ :=
  matrixFunction (revOp l * gammaMatrix l Θ * revOp l)

theorem caiFu_revConj {Θ : Finset (Fin (2 * l)) → ℂ} (hΘ : CaiFuMatchgateIdentities Θ) :
    CaiFuMatchgateIdentities (revConj l Θ) := by
  rw [revConj, matchgateIdentities_iff_mem_matchgateClass, gammaMatrix_matrixFunction]
  exact matchgateClass_revOp_conj_mem ((matchgateIdentities_iff_mem_matchgateClass Θ).1 hΘ)

theorem twoBlockValue_eq_gammaMatrix (Γ : Finset (Fin (2 * l)) → ℂ) (x y : Finset (Fin l)) :
    twoBlockValue l Γ x y = gammaMatrix l Γ x (revSet l y) := by
  rw [gammaMatrix_apply_blockValue, revSet_revSet]

theorem twoBlockValue_revConj (Θ : Finset (Fin (2 * l)) → ℂ) (x y : Finset (Fin l)) :
    twoBlockValue l (revConj l Θ) x y = twoBlockValue l Θ (revSet l x) (revSet l y) := by
  rw [twoBlockValue_eq_gammaMatrix, revConj, gammaMatrix_matrixFunction, revOp_conj_apply,
    revSet_revSet, twoBlockValue_eq_gammaMatrix, revSet_revSet]

/-- The reversal of every block of a tuple. -/
def revEach (n l : ℕ) : (Fin n → Finset (Fin l)) ≃ (Fin n → Finset (Fin l)) where
  toFun b i := revSet l (b i)
  invFun b i := revSet l (b i)
  left_inv b := funext fun i => revSet_revSet (b i)
  right_inv b := funext fun i => revSet_revSet (b i)

/-- The site for the direct joining is the site for the plane joining with `Θ'`. -/
theorem siteFunction_direct (Θ : Finset (Fin (2 * l)) → ℂ) (Φv : Finset (Fin ((n + 2) * l)) → ℂ)
    (Φs : Finset (Fin (n * l)) → ℂ) :
    siteFunction l n true Θ Φv Φs = siteFunction l n false (revConj l Θ) Φv Φs := by
  funext S
  simp only [siteFunction, siteValue]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  refine Fintype.sum_equiv (revEach n l) _ _ fun b => ?_
  simp only [revEach, Equiv.coe_fn_mk, facing, ite_true, Bool.false_eq_true, ite_false,
    twoBlockValue_revConj, revSet_revSet]

/-- **The site is a matchgate signature on two blocks**, for either joining. -/
theorem caiFu_siteFunction (direct : Bool) {Θ : Finset (Fin (2 * l)) → ℂ}
    {Φv : Finset (Fin ((n + 2) * l)) → ℂ} {Φs : Finset (Fin (n * l)) → ℂ}
    (hΘ : CaiFuMatchgateIdentities Θ) (hΦv : CaiFuMatchgateIdentities Φv)
    (hΦs : CaiFuMatchgateIdentities Φs) :
    CaiFuMatchgateIdentities (siteFunction l n direct Θ Φv Φs) := by
  cases direct
  · exact caiFu_siteFunction_plane hΘ hΦv hΦs
  · rw [siteFunction_direct]
    exact caiFu_siteFunction_plane (caiFu_revConj hΘ) hΦv hΦs

/-- `Γ(ξ, η)` of the site is `siteValue … ξ η`. -/
theorem twoBlockValue_siteFunction (direct : Bool) (Θ : Finset (Fin (2 * l)) → ℂ)
    (Φv : Finset (Fin ((n + 2) * l)) → ℂ) (Φs : Finset (Fin (n * l)) → ℂ) (ξ η : Finset (Fin l)) :
    twoBlockValue l (siteFunction l n direct Θ Φv Φs) ξ η = siteValue l n direct Θ Φv Φs ξ η := by
  rw [twoBlockValue, ← blockSet_two, siteFunction, blockPart_blockSet, blockPart_blockSet]
  rfl

end Site

/-- **Lemma 46.9.** (i) The matchgate identities are preserved by the cyclic shift and by the
reversal; (ii) by the plane joining `χ(x, y) = Σ_z ψ(x, z) φ(rev z, y)`; hence a site (a vertex of
degree ten, its satellite of degree eight, the eight edges) is a matchgate signature on two
blocks, for either joining. -/
theorem lemma_matchgate_joining :
    (∀ {m : ℕ} (ψ : Finset (Fin m) → ℂ), CaiFuMatchgateIdentities ψ →
        CaiFuMatchgateIdentities (cyclicShift ψ) ∧ CaiFuMatchgateIdentities (reversal ψ)) ∧
    (∀ {a k b : ℕ} (ψ : Finset (Fin (a + k)) → ℂ) (φ : Finset (Fin (k + b)) → ℂ),
        CaiFuMatchgateIdentities ψ → CaiFuMatchgateIdentities φ →
        CaiFuMatchgateIdentities (planeJoin ψ φ)) ∧
    (∀ (l : ℕ) (direct : Bool) (Θ : Finset (Fin (2 * l)) → ℂ)
        (Φ₁₀ : Finset (Fin (10 * l)) → ℂ) (Φ₈ : Finset (Fin (8 * l)) → ℂ),
        CaiFuMatchgateIdentities Θ → CaiFuMatchgateIdentities Φ₁₀ →
        CaiFuMatchgateIdentities Φ₈ →
        CaiFuMatchgateIdentities (siteFunction l 8 direct Θ Φ₁₀ Φ₈)) :=
  ⟨fun _ hψ => ⟨caiFu_cyclicShift hψ, caiFu_reversal hψ⟩,
    fun _ _ hψ hφ => caiFu_planeJoin hψ hφ,
    fun _ direct _ _ _ hΘ h₁₀ h₈ => caiFu_siteFunction direct hΘ h₁₀ h₈⟩

end SymPlGH.Paper.MatchgateCycles
