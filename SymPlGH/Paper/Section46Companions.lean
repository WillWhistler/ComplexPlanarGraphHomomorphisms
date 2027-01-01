module

public import SymPlGH.Paper.Companions.Main

/-!
# Lemma 46.3 in its two clauses

Let `H` be a real Hadamard matrix of order `m` and `bip(H^±)` its twinned double (Section 8).

* Clause (i) (`lemma_46_3_i`): let a twinned Hadamard matrix `D'`, of the nonbipartite or of the
  bipartite kind, have as Hadamard factor the character table of a finite abelian group `Ξ`
  (`σ` names the columns by the elements, `χ` the rows by the characters), and let `ℓ` be
  an even multiple, at least four, of the orders of the phases and of the orders of the elements of `Ξ`.
  If `D'` has the values of `bip(H^±)` on five plane multigraphs (one vertex; two vertices joined
  by `ℓ` and by `2ℓ` parallel edges; the cycle of length four with the multiplicities
  `j, ℓ - j, j, ℓ - j` for `j = 1, 2`), then `D'` is of the bipartite kind, its scalar `c` has
  `c^ℓ = 1`, every twin class of its rows and of its columns has two twins, its Hadamard factor
  has order `m`, and every element of `Ξ` has order at most two; and `m` is a power of two.
* Clause (ii) (`lemma_46_3_ii`): if `m = 2ᵏ`, the twinned double of `H₂^{⊗k}` is a twinned
  Hadamard matrix of the bipartite kind whose Hadamard factor is the character table of `𝔽₂ᵏ`,
  and it has the values of `bip(H^±)` on every plane multigraph.
* The consequence (`lemma_46_3`): a companion of character-table type exists if and only if `m`
  is a power of two.
-/

@[expose] public section

namespace SymPlGH.Paper.Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example SymPlGH.Paper.OrderEight

/-- `N` has the values of `bip(H^±)` on the five plane multigraphs of Lemma 46.3(i): one vertex,
two vertices joined by `ℓ` and by `2ℓ` parallel edges, and the cycles of length four with the
multiplicities `j, ℓ - j, j, ℓ - j` for `j = 1` and `j = 2`. -/
def HasFiveValuesOfTwinnedDouble {C : Type} [Fintype C] (N : Matrix C C Qbar) {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℤ) (ℓ : ℕ) : Prop :=
  partitionFunction pointGraph N = ((partitionFunction pointGraph (twinnedDouble H) : ℤ) : Qbar) ∧
  partitionFunction (bundleGraph ℓ) N =
    ((partitionFunction (bundleGraph ℓ) (twinnedDouble H) : ℤ) : Qbar) ∧
  partitionFunction (bundleGraph (2 * ℓ)) N =
    ((partitionFunction (bundleGraph (2 * ℓ)) (twinnedDouble H) : ℤ) : Qbar) ∧
  partitionFunction (cycleGraph 1 ℓ) N =
    ((partitionFunction (cycleGraph 1 ℓ) (twinnedDouble H) : ℤ) : Qbar) ∧
  partitionFunction (cycleGraph 2 ℓ) N =
    ((partitionFunction (cycleGraph 2 ℓ) (twinnedDouble H) : ℤ) : Qbar)

/-- The values on all plane multigraphs include those on the five graphs. -/
theorem HasPlanarValuesOfTwinnedDouble.hasFiveValues {C : Type} [Fintype C]
    {N : Matrix C C Qbar} {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}
    (hv : HasPlanarValuesOfTwinnedDouble N H) (ℓ : ℕ) : HasFiveValuesOfTwinnedDouble N H ℓ :=
  ⟨hv _ _ _ pointGraph_isPlane, hv _ _ _ (bundleGraph_isPlane _),
    hv _ _ _ (bundleGraph_isPlane _), hv _ _ _ (cycleGraph_isPlane _ _),
    hv _ _ _ (cycleGraph_isPlane _ _)⟩

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}

/-- An entry of a character table has its `ℓ`-th power `1` when `ℓ` is a multiple of the
orders of the elements. -/
theorem character_pow_eq_one {Ξ : Type} [CommGroup Ξ] (ψ : Ξ →* Qbarˣ) (g : Ξ) {ℓ : ℕ}
    (hℓ : orderOf g ∣ ℓ) : (ψ g : Qbar) ^ ℓ = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, orderOf_dvd_iff_pow_eq_one.mp hℓ, map_one,
    Units.val_one]

/-- In a Hadamard character table, a character that is trivial at `g` for every character
forces `g = 1`: the columns of a Hadamard matrix are distinct. -/
theorem eq_one_of_forall_character {n : ℕ} {T : Matrix (Fin n) (Fin n) Qbar}
    (hT : IsButsonHadamard T) {Ξ : Type} [CommGroup Ξ] (σ : Fin n ≃ Ξ)
    (χ : Fin n ≃ (Ξ →* Qbarˣ)) (hχ : ∀ i k, T i k = (χ i (σ k) : Qbar)) {g : Ξ}
    (hg : ∀ i, χ i g = 1) : g = 1 := by
  by_contra hne
  let K : Matrix (Fin n) (Fin n) Qbar := Matrix.of fun a k => (T k a)⁻¹
  have hTK : T * K = (n : Qbar) • (1 : Matrix (Fin n) (Fin n) Qbar) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [K, Matrix.of_apply]
    rw [hT.2 a b, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hdet : T.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := σ.symm g) (j := σ.symm 1) ?_ ?_
    · intro h
      exact hne (σ.symm.injective (h.trans rfl))
    · intro k
      rw [hχ, hχ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hg, map_one]
  have hn : (n : Qbar) ≠ 0 := by
    have : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact (σ.symm g).elim0
      · exact h0
    exact Nat.cast_ne_zero.mpr this.ne'
  have h := congrArg Matrix.det hTK
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
  exact pow_ne_zero _ hn h.symm

/-- **Lemma 46.3(i), the nonbipartite kind.** A twinned Hadamard matrix of the nonbipartite kind
whose Hadamard factor is the character table of a finite abelian group `Ξ` does not have the
values of `bip(H^±)` on the five graphs, for any even multiple `ℓ ≥ 4` of the orders of
its phases and of the orders of the elements of `Ξ`. -/
theorem not_hasFiveValues_twinnedHadamard (hH : IsRealHadamard H) {q : ℕ}
    {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {Ξ : Type} [CommGroup Ξ]
    (σ : Fin T.order ≃ Ξ) (χ : Fin T.order ≃ (Ξ →* Qbarˣ))
    (hχ : ∀ i k, T.core i k = (χ i (σ k) : Qbar)) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hev : Even ℓ)
    (hphase : ∀ x, orderOf (T.phase x) ∣ ℓ) (hΞ : ∀ g : Ξ, orderOf g ∣ ℓ) :
    ¬ HasFiveValuesOfTwinnedDouble (Matrix.of M) H ℓ := by
  rintro ⟨hpt, hb₁, hb₂, -, -⟩
  have hθ : ∀ x, T.phase x ^ ℓ = 1 := fun x => orderOf_dvd_iff_pow_eq_one.mp (hphase x)
  have hcore : ∀ a b, T.core a b ^ ℓ = 1 := fun a b => by
    rw [hχ]; exact character_pow_eq_one _ _ (hΞ _)
  have hentry : ∀ n x y, M x y ^ (n * ℓ) = (T.scale ^ ℓ) ^ n := by
    intro n x y
    rw [T.entry, mul_comm n, pow_mul]
    simp only [mul_pow, hθ, hcore, mul_one]
  have hq : (q : Qbar) = 4 * m := by
    rw [partitionFunction_pointGraph, partitionFunction_twinnedDouble_pointGraph] at hpt
    simpa using hpt
  have hbundle : ∀ n, 0 < n →
      partitionFunction (bundleGraph (n * ℓ)) (Matrix.of M) =
        ((partitionFunction (bundleGraph (n * ℓ)) (twinnedDouble H) : ℤ) : Qbar) →
      (q : Qbar) ^ 2 * (T.scale ^ ℓ) ^ n = 8 * m ^ 2 := by
    intro n hn h
    have hk : Even (n * ℓ) := hev.mul_left n
    rw [partitionFunction_bundleGraph', partitionFunction_twinnedDouble_bundleGraph hH hk
      (by positivity)] at h
    simp only [Matrix.of_apply, hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  have e₁ := hbundle 1 one_pos (by rw [one_mul]; exact hb₁)
  have e₂ := hbundle 2 two_pos hb₂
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
  set u := T.scale ^ ℓ
  have f1 : 2 * u = 1 := by
    apply mul_left_cancel₀ h8
    linear_combination e₁ - (u ^ 1 * (q + 4 * m)) * hq
  have f2 : 2 * u ^ 2 = 1 := by
    apply mul_left_cancel₀ h8
    linear_combination e₂ - (u ^ 2 * (q + 4 * m)) * hq
  have h10 : (1 : Qbar) = 0 := by linear_combination (1 + 2 * u) * f1 - 2 * f2
  exact one_ne_zero h10

/-- **Lemma 46.3(i), the bipartite kind.** Let a twinned Hadamard matrix of the bipartite kind,
whose Hadamard factor is the character table of a finite abelian group `Ξ`, have (as `bip(B)`)
the values of `bip(H^±)` on the five graphs, for an even multiple `ℓ ≥ 4` of the orders
of its phases and of the orders of the elements of `Ξ`. Then its scalar `c` has `c^ℓ = 1`, every
twin class of its rows and of its columns has two twins, its Hadamard factor has order `m`,
every element of `Ξ` has order at most two, and `m` is a power of two. -/
theorem of_hasFiveValues_twinnedHadamardBlock (hH : IsRealHadamard H) {l r : ℕ}
    {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {Ξ : Type} [CommGroup Ξ]
    (σ : Fin T.order ≃ Ξ) (χ : Fin T.order ≃ (Ξ →* Qbarˣ))
    (hχ : ∀ i k, T.core i k = (χ i (σ k) : Qbar)) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hev : Even ℓ)
    (hrow : ∀ x, orderOf (T.rowPhase x) ∣ ℓ) (hcol : ∀ y, orderOf (T.colPhase y) ∣ ℓ)
    (hΞ : ∀ g : Ξ, orderOf g ∣ ℓ)
    (hv : HasFiveValuesOfTwinnedDouble (blockTable (Matrix.of B)) H ℓ) :
    T.scale ^ ℓ = 1 ∧ T.rowSize = 2 ∧ T.colSize = 2 ∧ T.order = m ∧ (∀ g : Ξ, g ^ 2 = 1) ∧
      ∃ k, m = 2 ^ k := by
  classical
  obtain ⟨hpt, hb₁, hb₂, hc₁, hc₂⟩ := hv
  have hD4 : 4 ≤ ℓ := hℓ
  have hDeven : Even ℓ := hev
  have hα : ∀ x, T.rowPhase x ^ ℓ = 1 := fun x => orderOf_dvd_iff_pow_eq_one.mp (hrow x)
  have hβ : ∀ y, T.colPhase y ^ ℓ = 1 := fun y => orderOf_dvd_iff_pow_eq_one.mp (hcol y)
  have hcore : ∀ a b, T.core a b ^ ℓ = 1 := fun a b => by
    rw [hχ]; exact character_pow_eq_one _ _ (hΞ _)
  have hl : l = T.rowSize * T.order := card_eq_of_class T.rowClass T.rowClass_card
  have hr : r = T.colSize * T.order := card_eq_of_class T.colClass T.colClass_card
  have hm'0 : 0 < T.order := T.order_pos
  have ht0 : 0 < T.rowSize := T.rowSize_pos
  have ht'0 : 0 < T.colSize := T.colSize_pos
  -- one vertex
  have hp : l + r = 4 * m := by
    rw [partitionFunction_pointGraph, partitionFunction_twinnedDouble_pointGraph] at hpt
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hpt
    exact_mod_cast hpt
  -- two vertices joined by `ℓ` and by `2 ℓ` edges
  have hentry : ∀ n x y, B x y ^ (n * ℓ) = (T.scale ^ ℓ) ^ n := by
    intro n x y
    rw [T.entry, mul_comm n, pow_mul]
    simp only [mul_pow, hα, hβ, hcore, mul_one]
  have hbundle : ∀ n, 0 < n →
      partitionFunction (bundleGraph (n * ℓ)) (blockTable (Matrix.of B)) =
        ((partitionFunction (bundleGraph (n * ℓ)) (twinnedDouble H) : ℤ) : Qbar) →
      2 * (l : Qbar) * r * (T.scale ^ ℓ) ^ n = 8 * m ^ 2 := by
    intro n hn h
    have hk : Even (n * ℓ) := hDeven.mul_left n
    rw [partitionFunction_blockTable_bundleGraph _ (by positivity),
      partitionFunction_twinnedDouble_bundleGraph hH hk (by positivity)] at h
    simp only [Matrix.of_apply, hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  have e₁ := hbundle 1 one_pos (by rw [one_mul]; exact hb₁)
  have e₂ := hbundle 2 two_pos hb₂
  have hl0 : (l : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hl]; positivity)
  have hr0 : (r : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hr]; positivity)
  have hu : T.scale ^ ℓ = 1 := by
    have hlr : (2 * (l : Qbar) * r) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hl0) hr0
    have hc : T.scale ^ ℓ ≠ 0 := pow_ne_zero _ T.scale_ne_zero
    have : T.scale ^ ℓ * (T.scale ^ ℓ - 1) = 0 := by
      apply mul_left_cancel₀ hlr
      linear_combination e₂ - e₁
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · linear_combination h
  have hlr : l * r = 4 * m ^ 2 := by
    have h := e₁
    rw [hu, one_pow, mul_one] at h
    have h' : ((l * r : ℕ) : Qbar) = ((4 * m ^ 2 : ℕ) : Qbar) := by
      push_cast
      linear_combination (1 / 2 : Qbar) * h
    exact_mod_cast h'
  -- the cycles
  have hcycle : ∀ j, 0 < j → j < ℓ →
      partitionFunction (cycleGraph j ℓ) (blockTable (Matrix.of B)) =
        2 * ((T.rowSize * T.rowSize * T.colSize * T.colSize : Qbar) *
          (T.order * ∑ a, if χ a ^ j = 1 then (T.order : Qbar) ^ 2 else 0)) := by
    intro j hj hjD
    obtain ⟨d, hd⟩ : ∃ d, ℓ = j + d := ⟨ℓ - j, by omega⟩
    have hDj : ℓ - j = d := by omega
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
    have h := hc₁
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
    have h := hc₂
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
  have hem : e = m := by
    have hm0 : 0 < m := hm' ▸ hm'0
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
  -- so does every element of `Ξ`
  have hΞ2 : ∀ g : Ξ, g ^ 2 = 1 := by
    intro g
    refine eq_one_of_forall_character T.core_hadamard σ χ hχ fun i => ?_
    rw [map_pow, ← MonoidHom.pow_apply, hall i, MonoidHom.one_apply]
  refine ⟨hu, ht2, htt ▸ ht2, hm', hΞ2, ?_⟩
  have : Finite Ξ := Finite.of_equiv _ σ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : IsPGroup 2 Ξ := fun g => ⟨1, by rw [pow_one]; exact hΞ2 g⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp2
  refine ⟨n, ?_⟩
  rw [← hm', ← hn, ← Nat.card_congr σ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Lemma 46.3(i)** (companions of the real Hadamard matrices). Let `H` be a real Hadamard
matrix of order `m`, and let `ℓ ≥ 4` be even. A twinned Hadamard matrix of the
nonbipartite kind whose Hadamard factor is the character table of a finite abelian group `Ξ`,
with `ℓ` a multiple of the orders of its phases and of the elements of `Ξ`, does not have the
values of `bip(H^±)` on the five graphs; so a companion with these values is of the bipartite
kind. For one of the bipartite kind with these values, its scalar `c` has `c^ℓ = 1`, every twin
class of its rows and of its columns has two twins, its Hadamard factor has order `m`, every
element of `Ξ` has order at most two, and `m` is a power of two. -/
theorem lemma_46_3_i (hH : IsRealHadamard H) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hev : Even ℓ) :
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {Ξ : Type} [CommGroup Ξ]
      (σ : Fin T.order ≃ Ξ) (χ : Fin T.order ≃ (Ξ →* Qbarˣ)),
      (∀ i k, T.core i k = (χ i (σ k) : Qbar)) → (∀ x, orderOf (T.phase x) ∣ ℓ) →
      (∀ g : Ξ, orderOf g ∣ ℓ) → ¬ HasFiveValuesOfTwinnedDouble (Matrix.of M) H ℓ) ∧
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {Ξ : Type}
      [CommGroup Ξ] (σ : Fin T.order ≃ Ξ) (χ : Fin T.order ≃ (Ξ →* Qbarˣ)),
      (∀ i k, T.core i k = (χ i (σ k) : Qbar)) → (∀ x, orderOf (T.rowPhase x) ∣ ℓ) →
      (∀ y, orderOf (T.colPhase y) ∣ ℓ) → (∀ g : Ξ, orderOf g ∣ ℓ) →
      HasFiveValuesOfTwinnedDouble (blockTable (Matrix.of B)) H ℓ →
      T.scale ^ ℓ = 1 ∧ T.rowSize = 2 ∧ T.colSize = 2 ∧ T.order = m ∧ (∀ g : Ξ, g ^ 2 = 1) ∧
        ∃ k, m = 2 ^ k) :=
  ⟨fun T _ _ σ χ hχ hph hΞ => not_hasFiveValues_twinnedHadamard hH T σ χ hχ hℓ hev hph hΞ,
    fun T _ _ σ χ hχ hrow hcol hΞ hv =>
      of_hasFiveValues_twinnedHadamardBlock hH T σ χ hχ hℓ hev hrow hcol hΞ hv⟩

/-- **Lemma 46.3(ii).** If `m = 2ᵏ`, the matrix `(H₂^{⊗k})^±` is a twinned Hadamard matrix of the
bipartite kind (`sylvesterTwinned k`), its Hadamard factor is the character table of `𝔽₂ᵏ`, and
it has the values of `bip(H^±)` on every plane multigraph. -/
theorem lemma_46_3_ii (hH : IsRealHadamard H) {k : ℕ} (hk : m = 2 ^ k) :
    (∃ (σ : Fin (sylvesterTwinned k).order ≃ Multiplicative (Fin k → ZMod 2))
      (χ : Fin (sylvesterTwinned k).order ≃ (Multiplicative (Fin k → ZMod 2) →* Qbarˣ)),
      ∀ i j, (sylvesterTwinned k).core i j = (χ i (σ j) : Qbar)) ∧
    HasPlanarValuesOfTwinnedDouble (blockTable (Matrix.of (sylvesterBlock k))) H := by
  subst hk
  refine ⟨⟨(cubeEquiv k).trans Multiplicative.ofAdd,
    (cubeEquiv k).trans (Equiv.ofBijective _ dotCharacter_bijective), fun _ _ => rfl⟩, ?_⟩
  intro V E _ _ _ G hG
  rw [partitionFunction_eq_of_equiv G (sylvesterColours k) (blockTable_sylvesterBlock k),
    partitionFunction_twinnedDouble_eq_of_isRealHadamard hH (isRealHadamard_sylvester k) hG]

/-- A common even multiple, at least four, of the orders of finitely many roots of unity and of the
orders of the elements of a finite group. -/
theorem exists_common_multiple {ι : Type} [Fintype ι] (f : ι → Qbar)
    (hf : ∀ i, IsRootOfUnity (f i)) (Ξ : Type) [CommGroup Ξ] [Finite Ξ] :
    ∃ ℓ, 4 ≤ ℓ ∧ Even ℓ ∧ (∀ i, orderOf (f i) ∣ ℓ) ∧ ∀ g : Ξ, orderOf g ∣ ℓ := by
  obtain ⟨N, hN, hNf⟩ := exists_pow_eq_one f hf
  have hexp := Monoid.exponent_pos_of_exists (G := Ξ) (Nat.card Ξ) Nat.card_pos
    fun g => pow_card_eq_one'
  refine ⟨4 * N * Monoid.exponent Ξ, ?_, ⟨2 * N * Monoid.exponent Ξ, by ring⟩, fun i => ?_,
    fun g => ?_⟩
  · have : 1 ≤ N * Monoid.exponent Ξ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [mul_assoc]; omega
  · exact dvd_trans (orderOf_dvd_of_pow_eq_one (hNf i)) ⟨4 * Monoid.exponent Ξ, by ring⟩
  · exact dvd_trans (Monoid.order_dvd_exponent g) ⟨4 * N, by ring⟩

/-- **Lemma 46.3, the consequence**, derived from (i) and (ii): there is a twinned Hadamard
matrix whose Hadamard factor is, for some choice, the character table of a finite abelian group
and which has the values of `bip(H^±)` on every plane multigraph, parallel edges allowed, if and
only if `m` is a power of two. -/
theorem lemma_46_3 (hH : IsRealHadamard H) : HasCharacterTableCompanion H ↔ ∃ k, m = 2 ^ k := by
  constructor
  · rintro (⟨q, M, T, ⟨Ξ, _, σ, χ, hχ⟩, hv⟩ | ⟨l, r, B, T, ⟨Ξ, _, σ, χ, hχ⟩, hv⟩)
    · have : Finite Ξ := Finite.of_equiv _ σ
      obtain ⟨ℓ, hℓ, hev, hph, hΞ⟩ := exists_common_multiple T.phase T.phase_root Ξ
      exact absurd (hv.hasFiveValues ℓ) ((lemma_46_3_i hH hℓ hev).1 T σ χ hχ hph hΞ)
    · have : Finite Ξ := Finite.of_equiv _ σ
      obtain ⟨ℓ, hℓ, hev, hph, hΞ⟩ := exists_common_multiple
        (Sum.elim T.rowPhase T.colPhase) (fun i => by cases i <;> simp [T.rowPhase_root,
          T.colPhase_root]) Ξ
      exact ((lemma_46_3_i hH hℓ hev).2 T σ χ hχ (fun x => hph (Sum.inl x))
        (fun y => hph (Sum.inr y)) hΞ (hv.hasFiveValues ℓ)).2.2.2.2.2
  · rintro ⟨k, hk⟩
    exact Or.inr ⟨_, _, sylvesterBlock k, sylvesterTwinned k,
      isAbelianCharacterTable_sylvester k, (lemma_46_3_ii hH hk).2⟩

end SymPlGH.Paper.Companions
