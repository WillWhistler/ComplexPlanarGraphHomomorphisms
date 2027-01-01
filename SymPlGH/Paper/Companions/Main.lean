module

public import SymPlGH.Paper.Companions.Values
public import SymPlGH.Paper.RealHadamard.PaleyMatrix
public import Mathlib.GroupTheory.PGroup

/-!
# Lemma 46.3: the companions of group type of the real Hadamard matrices

Let `H` be a real Hadamard matrix of order `m`, and `bip(H^±)` the twinned double of
Section 8 (`twinnedDouble H`). There is a twinned Hadamard matrix, of the nonbipartite kind
(`TwinnedHadamard`) or of the bipartite kind (`TwinnedHadamardBlock`, whose problem is that of
the symmetric matrix `bip(B)`, `blockTable B`), whose Hadamard factor is the character table of
a finite abelian group and whose problem has the value of `bip(H^±)` on every plane multigraph,
if and only if `m` is a power of two (`hasCharacterTableCompanion_iff`). Nothing is asked of
the phases or of the moments of the companion. In particular `bip(H₁₂^±)`, for the Paley matrix
`H₁₂` of order twelve, has no such companion (`not_hasCharacterTableCompanion_paley`).

The proof follows the paper. If `m = 2ᵏ`, the twinned double of the Sylvester matrix `H₂^{⊗k}`,
the character table of `𝔽₂ᵏ`, is a companion of the bipartite kind: by Corollary 8.5(ii) the
values of `bip(H^±)` on plane graphs depend on `m` alone. Conversely, let `D` be a multiple of
four and of the orders of all phases and of all entries of the Hadamard factor of a companion.
By Corollary 8.5(ii), `bip(H^±)` has the value `8 m²` on two vertices joined by `D` or by `2 D`
edges, `32 m³` on the cycle of length four with the multiplicities `1, D - 1, 1, D - 1`, and
`32 m⁴` on the cycle with the multiplicities `2, D - 2, 2, D - 2`. A companion of the
nonbipartite kind has `4 m` colours and the value `16 m² c^D` on `D` edges and `16 m² c^(2D)`
on `2 D` edges, which is impossible. For the bipartite kind, with classes of `t` and `t'` twins
and a group of order `m'`, the two bundles give `c^D = 1`, `t = t'` and `m' t = 2 m`; the first
cycle gives `t = 2` and `m' = m`; and the second cycle shows that every character `χ` has
`χ² = 1`. So the group of characters, which has `m` elements, has exponent two, and `m` is a
power of two.
-/

@[expose] public section

namespace SymPlGH.Paper.Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.OrderEight

/-! ### The statement -/

/-- `N` has, on every plane multigraph (loops and parallel edges allowed), the value of the
twinned double `bip(H^±)` of `H`. -/
def HasPlanarValuesOfTwinnedDouble {C : Type} [Fintype C] (N : Matrix C C Qbar) {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
    partitionFunction G N = ((partitionFunction G (twinnedDouble H) : ℤ) : Qbar)

/-- **A companion of character-table type** of `bip(H^±)`: a twinned Hadamard matrix of the
nonbipartite kind, or of the bipartite kind with its problem that of `bip(B)`, whose Hadamard
factor is, for some choice of the factor and of the phases (the presentation `T`), the character
table of a finite abelian group, and whose problem has the value of `bip(H^±)` on every plane
multigraph. -/
def HasCharacterTableCompanion {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (∃ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M),
      IsAbelianCharacterTable T.core ∧ HasPlanarValuesOfTwinnedDouble (Matrix.of M) H) ∨
    ∃ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B),
      IsAbelianCharacterTable T.core ∧ HasPlanarValuesOfTwinnedDouble (blockTable (Matrix.of B)) H

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}

/-- One vertex: `bip(H^±)` has `4 m` colours. -/
theorem partitionFunction_twinnedDouble_pointGraph :
    partitionFunction pointGraph (twinnedDouble H) = 4 * m := by
  rw [partitionFunction_pointGraph]
  simp [Colour]
  ring

/-! ### The nonbipartite kind -/

/-- **No twinned Hadamard matrix of the nonbipartite kind** has the values of `bip(H^±)` on
plane multigraphs: on `D` and on `2 D` parallel edges they would give `16 m² c^D = 8 m²` and
`16 m² c^(2D) = 8 m²`. -/
theorem not_hasPlanarValuesOfTwinnedDouble_twinnedHadamard (hH : IsRealHadamard H) {q : ℕ}
    {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) :
    ¬ HasPlanarValuesOfTwinnedDouble (Matrix.of M) H := by
  intro hv
  obtain ⟨N₁, hN₁, h₁⟩ := exists_pow_eq_one T.phase T.phase_root
  obtain ⟨N₂, hN₂, h₂⟩ := exists_pow_eq_one (fun p : Fin T.order × Fin T.order => T.core p.1 p.2)
    fun p => T.core_hadamard.1 p.1 p.2
  set D := 4 * N₁ * N₂ with hDdef
  have hθ : ∀ x, T.phase x ^ D = 1 := fun x => pow_eq_one_of_dvd (h₁ x) ⟨4 * N₂, by ring⟩
  have hcore : ∀ a b, T.core a b ^ D = 1 := fun a b =>
    pow_eq_one_of_dvd (h₂ (a, b)) ⟨4 * N₁, by ring⟩
  have hentry : ∀ n x y, M x y ^ (n * D) = (T.scale ^ D) ^ n := by
    intro n x y
    rw [T.entry, pow_mul']
    simp only [mul_pow, hθ, hcore, mul_one]
  have hq : (q : Qbar) = 4 * m := by
    have h := hv _ _ pointGraph pointGraph_isPlane
    rw [partitionFunction_pointGraph, partitionFunction_twinnedDouble_pointGraph] at h
    simpa using h
  have hbundle : ∀ n, 0 < n → (q : Qbar) ^ 2 * (T.scale ^ D) ^ n = 8 * m ^ 2 := by
    intro n hn
    have hk : Even (n * D) := ⟨2 * n * N₁ * N₂, by rw [hDdef]; ring⟩
    have h := hv _ _ (bundleGraph (n * D)) (bundleGraph_isPlane _)
    rw [partitionFunction_bundleGraph', partitionFunction_twinnedDouble_bundleGraph hH hk
      (by positivity)] at h
    simp only [Matrix.of_apply, hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  have hq0 : 0 < q := by
    have h := T.twinClass_card ⟨0, T.order_pos⟩
    have hpos : 0 < Fintype.card {x // T.twinClass x = ⟨0, T.order_pos⟩} := by
      rw [h]; exact T.twinSize_pos
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
    exact Fin.pos x.1
  have hm : (m : Qbar) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact (Nat.cast_ne_zero.mpr hq0.ne') hq
  have h8 : (8 * m ^ 2 : Qbar) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm)
  set u := T.scale ^ D
  have e1 : 2 * u = 1 := by
    apply mul_left_cancel₀ h8
    linear_combination hbundle 1 one_pos - (u * (q + 4 * m)) * hq
  have e2 : 2 * u ^ 2 = 1 := by
    apply mul_left_cancel₀ h8
    linear_combination hbundle 2 two_pos - (u ^ 2 * (q + 4 * m)) * hq
  have h10 : (1 : Qbar) = 0 := by linear_combination (1 + 2 * u) * e1 - 2 * e2
  exact one_ne_zero h10

/-! ### The bipartite kind -/

open Classical in
/-- **A companion of the bipartite kind forces a power of two**: if a twinned Hadamard block
whose Hadamard factor is the character table of a finite abelian group has, as `bip(B)`, the
values of `bip(H^±)` on plane multigraphs, then the order `m` of `H` is a power of two. -/
theorem exists_eq_two_pow_of_twinnedHadamardBlock (hH : IsRealHadamard H) {l r : ℕ}
    {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) (hT : IsAbelianCharacterTable T.core)
    (hv : HasPlanarValuesOfTwinnedDouble (blockTable (Matrix.of B)) H) : ∃ k, m = 2 ^ k := by
  obtain ⟨Ξ, _, σ, χ, hχ⟩ := hT
  obtain ⟨N₁, hN₁, h₁⟩ := exists_pow_eq_one T.rowPhase T.rowPhase_root
  obtain ⟨N₂, hN₂, h₂⟩ := exists_pow_eq_one T.colPhase T.colPhase_root
  obtain ⟨N₃, hN₃, h₃⟩ := exists_pow_eq_one (fun p : Fin T.order × Fin T.order => T.core p.1 p.2)
    fun p => T.core_hadamard.1 p.1 p.2
  set D := 4 * N₁ * N₂ * N₃ with hDdef
  have hD4 : 4 ≤ D := by
    have : 1 ≤ N₁ * N₂ * N₃ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hDdef, mul_assoc, mul_assoc]
    rw [mul_assoc] at this
    omega
  have hDeven : Even D := ⟨2 * N₁ * N₂ * N₃, by rw [hDdef]; ring⟩
  have hα : ∀ x, T.rowPhase x ^ D = 1 := fun x =>
    pow_eq_one_of_dvd (h₁ x) ⟨4 * N₂ * N₃, by rw [hDdef]; ring⟩
  have hβ : ∀ y, T.colPhase y ^ D = 1 := fun y =>
    pow_eq_one_of_dvd (h₂ y) ⟨4 * N₁ * N₃, by rw [hDdef]; ring⟩
  have hcore : ∀ a b, T.core a b ^ D = 1 := fun a b =>
    pow_eq_one_of_dvd (h₃ (a, b)) ⟨4 * N₁ * N₂, by rw [hDdef]; ring⟩
  have hl : l = T.rowSize * T.order := card_eq_of_class T.rowClass T.rowClass_card
  have hr : r = T.colSize * T.order := card_eq_of_class T.colClass T.colClass_card
  have hm'0 : 0 < T.order := T.order_pos
  have ht0 : 0 < T.rowSize := T.rowSize_pos
  have ht'0 : 0 < T.colSize := T.colSize_pos
  -- one vertex
  have hp : l + r = 4 * m := by
    have h := hv _ _ pointGraph pointGraph_isPlane
    rw [partitionFunction_pointGraph, partitionFunction_twinnedDouble_pointGraph] at h
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h
    exact_mod_cast h
  -- two vertices joined by `D` and by `2 D` edges
  have hentry : ∀ n x y, B x y ^ (n * D) = (T.scale ^ D) ^ n := by
    intro n x y
    rw [T.entry, pow_mul']
    simp only [mul_pow, hα, hβ, hcore, mul_one]
  have hbundle : ∀ n, 0 < n → 2 * (l : Qbar) * r * (T.scale ^ D) ^ n = 8 * m ^ 2 := by
    intro n hn
    have hk : Even (n * D) := hDeven.mul_left n
    have h := hv _ _ (bundleGraph (n * D)) (bundleGraph_isPlane _)
    rw [partitionFunction_blockTable_bundleGraph _ (by positivity),
      partitionFunction_twinnedDouble_bundleGraph hH hk (by positivity)] at h
    simp only [Matrix.of_apply, hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  have hl0 : (l : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hl]; positivity)
  have hr0 : (r : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hr]; positivity)
  have hu : T.scale ^ D = 1 := by
    have h1 := hbundle 1 one_pos
    have h2 := hbundle 2 two_pos
    have hlr : (2 * (l : Qbar) * r) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hl0) hr0
    have hc : T.scale ^ D ≠ 0 := pow_ne_zero _ T.scale_ne_zero
    have : T.scale ^ D * (T.scale ^ D - 1) = 0 := by
      apply mul_left_cancel₀ hlr
      linear_combination h2 - h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · linear_combination h
  have hlr : l * r = 4 * m ^ 2 := by
    have h := hbundle 1 one_pos
    rw [hu, one_pow, mul_one] at h
    have h' : ((l * r : ℕ) : Qbar) = ((4 * m ^ 2 : ℕ) : Qbar) := by
      push_cast
      linear_combination (1 / 2 : Qbar) * h
    exact_mod_cast h'
  -- the cycles
  have hcycle : ∀ j, 0 < j → j < D →
      partitionFunction (cycleGraph j D) (blockTable (Matrix.of B)) =
        2 * ((T.rowSize * T.rowSize * T.colSize * T.colSize : Qbar) *
          (T.order * ∑ a, if χ a ^ j = 1 then (T.order : Qbar) ^ 2 else 0)) := by
    intro j hj hjD
    obtain ⟨d, hd⟩ : ∃ d, D = j + d := ⟨D - j, by omega⟩
    have hDj : D - j = d := by omega
    have hcore' : ∀ a b, T.core a b ^ (j + d) = 1 := fun a b => hd ▸ hcore a b
    rw [partitionFunction_blockTable_cycleGraph _ hj.ne' (by omega), hDj]
    have hterm₁ : ∀ x₀ x₁ y₀ y₁, Matrix.of B x₀ y₀ ^ j * Matrix.of B x₁ y₀ ^ d *
        Matrix.of B x₁ y₁ ^ j * Matrix.of B x₀ y₁ ^ d =
        cycleCore T.core j d (T.rowClass x₀) (T.rowClass x₁) (T.colClass y₀) (T.colClass y₁) := by
      intro x₀ x₁ y₀ y₁
      simp only [Matrix.of_apply]
      rw [T.entry, T.entry, T.entry, T.entry, cycle_term, ← hd, hu, hα, hα, hβ, hβ, cycleCore]
      ring
    have hterm₂ : ∀ x₀ x₁ y₀ y₁, Matrix.of B y₀ x₀ ^ j * Matrix.of B y₀ x₁ ^ d *
        Matrix.of B y₁ x₁ ^ j * Matrix.of B y₁ x₀ ^ d =
        cycleCore T.core j d (T.rowClass y₀) (T.rowClass y₁) (T.colClass x₀) (T.colClass x₁) := by
      intro x₀ x₁ y₀ y₁
      simp only [Matrix.of_apply]
      rw [T.entry, T.entry, T.entry, T.entry, cycle_term', ← hd, hu, hα, hα, hβ, hβ, cycleCore]
      ring
    simp_rw [hterm₁, hterm₂]
    rw [sum_comm₂₂ (fun x₀ x₁ y₀ y₁ => cycleCore T.core j d (T.rowClass y₀) (T.rowClass y₁)
      (T.colClass x₀) (T.colClass x₁))]
    rw [sum_comp_class₄ T.rowClass T.colClass T.rowClass_card T.colClass_card]
    simp_rw [sum_cycle_characters T.core_hadamard hχ hcore']
    rw [sum_pairs_characters]
    ring
  -- `j = 1`
  have hC₁ : 2 * (T.rowSize * T.rowSize * T.colSize * T.colSize) * (T.order * T.order ^ 2) =
      32 * m ^ 3 := by
    have h := hv _ _ (cycleGraph 1 D) (cycleGraph_isPlane 1 D)
    rw [hcycle 1 one_pos (by omega),
      partitionFunction_twinnedDouble_cycleGraph_one hH hDeven (by omega)] at h
    have hsum : (∑ a, if χ a ^ 1 = 1 then (T.order : Qbar) ^ 2 else 0) = (T.order : Qbar) ^ 2 := by
      simp only [pow_one, ← Equiv.eq_symm_apply]
      simp
    rw [hsum] at h
    have h' : ((2 * (T.rowSize * T.rowSize * T.colSize * T.colSize) * (T.order * T.order ^ 2) :
        ℕ) : Qbar) = ((32 * m ^ 3 : ℕ) : Qbar) := by
      push_cast at h ⊢
      linear_combination h
    exact_mod_cast h'
  -- `j = 2`
  set e := (Finset.univ.filter fun a => χ a ^ 2 = 1).card with he
  have hC₂ : 2 * (T.rowSize * T.rowSize * T.colSize * T.colSize) * (T.order * (e * T.order ^ 2)) =
      32 * m ^ 4 := by
    have h := hv _ _ (cycleGraph 2 D) (cycleGraph_isPlane 2 D)
    rw [hcycle 2 two_pos (by omega),
      partitionFunction_twinnedDouble_cycleGraph_two hH hDeven (by omega)] at h
    have hsum : (∑ a, if χ a ^ 2 = 1 then (T.order : Qbar) ^ 2 else 0) =
        (e : Qbar) * (T.order : Qbar) ^ 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at h
    have h' : ((2 * (T.rowSize * T.rowSize * T.colSize * T.colSize) *
        (T.order * (e * T.order ^ 2)) : ℕ) : Qbar) = ((32 * m ^ 4 : ℕ) : Qbar) := by
      push_cast at h ⊢
      linear_combination h
    exact_mod_cast h'
  -- arithmetic
  have hlr_eq : l = r := by
    have h1 : (l : ℤ) + r = 4 * m := by exact_mod_cast hp
    have h2 : (l : ℤ) * r = 4 * m ^ 2 := by exact_mod_cast hlr
    have h : ((l : ℤ) - r) ^ 2 = 0 := by
      linear_combination ((l : ℤ) + r + 4 * m) * h1 - 4 * h2
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h
    omega
  have htt : T.rowSize = T.colSize := by
    have h : T.rowSize * T.order = T.colSize * T.order := hl ▸ hr ▸ hlr_eq
    exact Nat.eq_of_mul_eq_mul_right hm'0 h
  have h2m : T.rowSize * T.order = 2 * m := by
    have : l = 2 * m := by omega
    exact hl ▸ this
  have ht2 : T.rowSize = 2 := by
    have hX : 0 < (T.rowSize * T.order) ^ 3 := by positivity
    have : 2 * T.rowSize * (T.rowSize * T.order) ^ 3 = 4 * (T.rowSize * T.order) ^ 3 := by
      calc 2 * T.rowSize * (T.rowSize * T.order) ^ 3
          = 2 * (T.rowSize * T.rowSize * T.colSize * T.colSize) * (T.order * T.order ^ 2) := by
            rw [← htt]; ring
        _ = 32 * m ^ 3 := hC₁
        _ = 4 * (2 * m) ^ 3 := by ring
        _ = 4 * (T.rowSize * T.order) ^ 3 := by rw [h2m]
    have := Nat.eq_of_mul_eq_mul_right hX this
    omega
  have hm' : T.order = m := by
    rw [ht2] at h2m
    omega
  have hm0 : 0 < m := hm' ▸ hm'0
  have hem : e = m := by
    have hX : 0 < 32 * m ^ 3 := by positivity
    have : 32 * m ^ 3 * e = 32 * m ^ 3 * m := by
      calc 32 * m ^ 3 * e
          = 2 * (T.rowSize * T.rowSize * T.colSize * T.colSize) * (T.order * (e * T.order ^ 2)) := by
            rw [← htt, ht2, hm']; ring
        _ = 32 * m ^ 4 := hC₂
        _ = 32 * m ^ 3 * m := by ring
    exact Nat.eq_of_mul_eq_mul_left hX this
  -- every character has order at most two
  have hall : ∀ a, χ a ^ 2 = 1 := by
    have hcard : (Finset.univ.filter fun a => χ a ^ 2 = 1).card =
        (Finset.univ : Finset (Fin T.order)).card := by
      rw [Finset.card_univ, Fintype.card_fin, ← he, hem, hm']
    intro a
    exact Finset.card_filter_eq_iff.mp hcard a (Finset.mem_univ a)
  have : Finite (Ξ →* Qbarˣ) := Finite.of_equiv _ χ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : IsPGroup 2 (Ξ →* Qbarˣ) := fun g =>
    ⟨1, by rw [pow_one, ← χ.apply_symm_apply g]; exact hall _⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp2
  refine ⟨n, ?_⟩
  rw [← hm', ← hn, Nat.card_congr χ.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The converse: the twinned double of the Sylvester matrix -/

/-- Corollary 8.5(ii): on plane multigraphs the values of `bip(H^±)` depend on the order of the
real Hadamard matrix `H` alone. -/
theorem partitionFunction_twinnedDouble_eq_of_isRealHadamard {S : Matrix (Fin m) (Fin m) ℤ}
    (hH : IsRealHadamard H) (hS : IsRealHadamard S) {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] {G : MultiGraph V E} (hG : G.IsPlane) :
    partitionFunction G (twinnedDouble H) = partitionFunction G (twinnedDouble S) := by
  rw [partitionFunction_twinnedDouble, partitionFunction_twinnedDouble]
  split_ifs with heven
  · congr 1
    refine Finset.sum_congr rfl fun side _ => ?_
    split_ifs with hs
    · rw [sidedValue_eq_pow_card_sub_rank hH hG hs heven,
        sidedValue_eq_pow_card_sub_rank hS hG hs heven]
    · rfl
  · simp

/-- Equal values under a renumbering of the colours, read over the algebraic numbers. -/
theorem partitionFunction_eq_of_equiv {C C' : Type} [Fintype C] [Fintype C'] {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E) {N : Matrix C C Qbar}
    {M : Matrix C' C' ℤ} (φ : C ≃ C') (hN : ∀ u v, N u v = ((M (φ u) (φ v) : ℤ) : Qbar)) :
    partitionFunction G N = ((partitionFunction G M : ℤ) : Qbar) := by
  unfold partitionFunction
  rw [Int.cast_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) φ) _ _ fun σ => ?_
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp [hN]

/-- The colours `(a, u)` of one side of the twinned double: an index and a twin bit. -/
noncomputable def twinIndex (q : ℕ) : Fin (q * 2) ≃ Fin q × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

theorem card_twinIndex_class (q : ℕ) (k : Fin q) :
    Fintype.card {x : Fin (q * 2) // (twinIndex q x).1 = k} = 2 := by
  rw [Fintype.card_congr ((twinIndex q).subtypeEquiv (p := fun x => (twinIndex q x).1 = k)
    (q := fun p : Fin q × Bool => p.1 = k) fun _ => Iff.rfl)]
  have e : {p : Fin q × Bool // p.1 = k} ≃ Bool :=
    { toFun := fun p => p.1.2
      invFun := fun b => ⟨(k, b), rfl⟩
      left_inv := by rintro ⟨⟨a, b⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- The block `B((a, u), (b, v)) = (-1)^(u + v) H₂^{⊗k}(a, b)` of the twinned double of the
Sylvester matrix. -/
noncomputable def sylvesterBlock (k : ℕ) : Fin (2 ^ k * 2) → Fin (2 ^ k * 2) → Qbar :=
  fun x y => ((twinnedDouble (sylvester k) (false, twinIndex _ x) (true, twinIndex _ y) : ℤ) : Qbar)

theorem neg_one_pow_isRootOfUnity (n : ℕ) : IsRootOfUnity ((-1 : Qbar) ^ n) :=
  ⟨2, two_pos, by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]⟩

/-- **`(H₂^{⊗k})^±` as a twinned Hadamard matrix of the bipartite kind**: Hadamard factor the
Sylvester matrix, two twins of opposite signs in every class on each side. -/
noncomputable def sylvesterTwinned (k : ℕ) : TwinnedHadamardBlock (sylvesterBlock k) where
  order := 2 ^ k
  order_pos := by positivity
  core := (sylvester k).map (Int.cast : ℤ → Qbar)
  core_hadamard := isButsonHadamard_of_isRealHadamard (isRealHadamard_sylvester k)
  rowClass x := (twinIndex _ x).1
  colClass y := (twinIndex _ y).1
  rowSize := 2
  colSize := 2
  rowSize_pos := two_pos
  colSize_pos := two_pos
  rowClass_card := card_twinIndex_class _
  colClass_card := card_twinIndex_class _
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase x := (-1) ^ (twinIndex _ x).2.toNat
  colPhase y := (-1) ^ (twinIndex _ y).2.toNat
  rowPhase_root _ := neg_one_pow_isRootOfUnity _
  colPhase_root _ := neg_one_pow_isRootOfUnity _
  entry x y := by
    simp [sylvesterBlock, twinnedDouble, pow_add]

/-- The colours of `bip(B)` for the Sylvester block are those of `bip(H^±)`. -/
noncomputable def sylvesterColours (k : ℕ) : Fin (2 ^ k * 2) ⊕ Fin (2 ^ k * 2) ≃ Colour (2 ^ k) :=
  (Equiv.sumCongr (twinIndex _) (twinIndex _)).trans (Equiv.boolProdEquivSum _).symm

theorem blockTable_sylvesterBlock (k : ℕ) (u v : Fin (2 ^ k * 2) ⊕ Fin (2 ^ k * 2)) :
    blockTable (Matrix.of (sylvesterBlock k)) u v =
      ((twinnedDouble (sylvester k) (sylvesterColours k u) (sylvesterColours k v) : ℤ) : Qbar) := by
  rcases u with x | y <;> rcases v with x' | y' <;>
    simp [blockTable, sylvesterBlock, sylvesterColours, twinnedDouble, Equiv.boolProdEquivSum,
      add_comm]

/-- **The companion of a real Hadamard matrix of order `2ᵏ`**: `(H₂^{⊗k})^±`, of the bipartite
kind, whose Hadamard factor is the character table of `𝔽₂ᵏ`, has the values of `bip(H^±)` on
plane multigraphs. -/
theorem hasCharacterTableCompanion_of_eq_two_pow (hH : IsRealHadamard H) {k : ℕ}
    (hk : m = 2 ^ k) : HasCharacterTableCompanion H := by
  subst hk
  refine Or.inr ⟨2 ^ k * 2, 2 ^ k * 2, sylvesterBlock k, sylvesterTwinned k,
    isAbelianCharacterTable_sylvester k, ?_⟩
  intro V E _ _ _ G hG
  rw [partitionFunction_eq_of_equiv G (sylvesterColours k) (blockTable_sylvesterBlock k),
    partitionFunction_twinnedDouble_eq_of_isRealHadamard hH (isRealHadamard_sylvester k) hG]

/-! ### Lemma 46.3 -/

/-- **Lemma 46.3** (companions of the real Hadamard matrices). Let `H` be a real Hadamard
matrix of order `m`. There is a twinned Hadamard matrix, of the nonbipartite or of the bipartite
kind, whose Hadamard factor is, for some choice of the factor and of the phases, the character
table of a finite abelian group and whose problem
has the value `Z_{bip(H^±)}(G)` on every plane multigraph `G`, parallel edges and loops allowed,
if and only if `m` is a power of two. -/
theorem hasCharacterTableCompanion_iff (hH : IsRealHadamard H) :
    HasCharacterTableCompanion H ↔ ∃ k, m = 2 ^ k := by
  constructor
  · rintro (⟨q, M, T, -, hv⟩ | ⟨l, r, B, T, hT, hv⟩)
    · exact absurd hv (not_hasPlanarValuesOfTwinnedDouble_twinnedHadamard hH T)
    · exact exists_eq_two_pow_of_twinnedHadamardBlock hH T hT hv
  · rintro ⟨k, hk⟩
    exact hasCharacterTableCompanion_of_eq_two_pow hH hk

/-- **Lemma 46.3, in particular**: for the Paley matrix `H₁₂` of order twelve, no twinned
Hadamard matrix whose Hadamard factor is the character table of a finite abelian group has the
values of `bip(H₁₂^±)` on all plane multigraphs. -/
theorem not_hasCharacterTableCompanion_paley :
    ¬ HasCharacterTableCompanion SymPlGH.Paper.RealHadamard.paley := by
  intro h
  obtain ⟨k, hk⟩ := (hasCharacterTableCompanion_iff SymPlGH.Paper.RealHadamard.paley_isRealHadamard).mp h
  have hk4 : k < 4 := by
    by_contra hc
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
    omega
  interval_cases k <;> simp at hk

end SymPlGH.Paper.Companions
