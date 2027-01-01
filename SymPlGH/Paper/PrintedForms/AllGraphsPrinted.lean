module

public import SymPlGH.Paper.AllGraphs.BipartisationHardness
public import SymPlGH.Paper.AllGraphs.GroupConditionTriples
public import SymPlGH.Paper.AllGraphs.RootsOfUnityHardness

/-!
# Theorem 8.8 with the hypothesis on equivalent matrices

Theorem 8.8 of the paper assumes that the real Hadamard matrix `H` is not
equivalent to a matrix that satisfies the group condition, where the group
condition is stated for matrices whose first row and first column consist of
ones: the entrywise product of two rows is a row. Under this hypothesis the
problems of `bip(H^±)` (the twinned double) and of `bip(H)` (without twins) are
hard on all graphs and already on bipartite graphs; in particular for the
Paley matrix `H₁₂`, with `bip(H₁₂^±)` of order `48` and `bip(H₁₂)` of order `24`.

The remark "Entries that are roots of unity" after the theorem makes the same
statement for Hadamard matrices whose entries are roots of unity, with
equivalence by permutations of rows and columns and multiplication of rows and
columns by roots of unity. Its first step derives, from the hypothesis on
equivalent matrices, three rows `a`, `a'`, `c` for which
`H_a ∘ conj H_{a'} ∘ H_c` is not a multiple of a row
(`rowFailure_of_not_rootEquivalent_groupCondition`); the hardness theorems
then apply to `bip(H)` and to `H` itself.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.Example
  SymPlGH.Paper.RealHadamard
open scoped BigOperators

/-! ## Real Hadamard matrices -/

section Real

variable {q : ℕ}

/-- A real Hadamard matrix is **equivalent to a matrix that satisfies the group
condition**: it is equivalent to a matrix whose first row and first column consist
of ones and in which the entrywise product of any two rows is a row. -/
def EquivalentToGroupCondition [NeZero q] (H : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  ∃ N : Matrix (Fin q) (Fin q) ℤ, HadamardEquivalent H N ∧ (∀ c, N 0 c = 1) ∧
    (∀ r, N r 0 = 1) ∧ ∀ i j, ∃ k, (fun c => N i c * N j c) = (fun c => N k c)

theorem not_groupCondition_of_not_equivalent [NeZero q] {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hne : ¬ EquivalentToGroupCondition H) : ¬ GroupCondition H :=
  fun h => hne ((groupCondition_iff_exists_normalized hH).mpr h)

/-- The Paley matrix of order twelve is not equivalent to a matrix that satisfies
the group condition. -/
theorem paley_not_equivalentToGroupCondition : ¬ EquivalentToGroupCondition paley :=
  fun h => not_groupCondition_paley ((groupCondition_iff_exists_normalized paley_isRealHadamard).mp h)

/-- **Theorem 8.8.** Let `H` be a real Hadamard matrix of order `q ≥ 1` that is not
equivalent to a matrix that satisfies the group condition. Then, over every exact
presentation and in any numbering of the colours, the problem of the twinned
double `bip(H^±)` is hard on all graphs and on bipartite graphs, and so is the
problem of the bipartisation `bip(H)`, the matrix without twins. -/
theorem realHadamard_allGraphs_hard_core [NeZero q] {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hne : ¬ EquivalentToGroupCondition H) {d n n' : ℕ}
    (P : Presentation d) (e : Fin n ≃ Colour q) (e' : Fin n' ≃ Bool × Fin q) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
        (fun i j => (twinnedDouble H (e i) (e j) : P.K)) ∧
      BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
        (fun i j => (twinnedDouble H (e i) (e j) : P.K)) ∧
      GraphMatrixStructuredTuringHard (P.graphDomain n')
        (fun i j => (bipartisation H (e' i) (e' j) : P.K)) ∧
      BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n')
        (fun i j => (bipartisation H (e' i) (e' j) : P.K)) := by
  have hgc := not_groupCondition_of_not_equivalent hH hne
  exact ⟨twinnedDouble_graphMatrixHard hH hgc P e,
    twinnedDouble_bipartiteGraphMatrixHard hH hgc P e,
    bipartisation_graphMatrixHard hH hgc P e',
    bipartisation_bipartiteGraphMatrixHard hH hgc P e'⟩

/-- **Theorem 8.8 for `H₁₂`.** The problems of `bip(H₁₂^±)`, of order `48`, and of
`bip(H₁₂)`, of order `24`, are hard on all graphs and on bipartite graphs, over
every exact presentation and in any numbering of the colours. -/
theorem paley_allGraphs_hard {d : ℕ} (P : Presentation d) (e : Fin 48 ≃ Colour 12)
    (e' : Fin 24 ≃ Bool × Fin 12) :
    GraphMatrixStructuredTuringHard (P.graphDomain 48)
        (fun i j => (twinnedDouble paley (e i) (e j) : P.K)) ∧
      BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 48)
        (fun i j => (twinnedDouble paley (e i) (e j) : P.K)) ∧
      GraphMatrixStructuredTuringHard (P.graphDomain 24)
        (fun i j => (bipartisation paley (e' i) (e' j) : P.K)) ∧
      BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 24)
        (fun i j => (bipartisation paley (e' i) (e' j) : P.K)) :=
  realHadamard_allGraphs_hard_core paley_isRealHadamard paley_not_equivalentToGroupCondition P e e'

end Real

/-! ## Entries that are roots of unity -/

section Roots

variable {K : Type*} [Field K] {m : ℕ}

/-- Two matrices of order `m` are **equivalent** if one is obtained from the other
by permuting rows, permuting columns, and multiplying rows and columns by roots
of unity: `M(r, c) = s(r) t(c) H(σ r, τ c)`. -/
def RootEquivalent (H M : Matrix (Fin m) (Fin m) K) : Prop :=
  ∃ (σ τ : Equiv.Perm (Fin m)) (s t : Fin m → K), (∀ r, ∃ k, 0 < k ∧ s r ^ k = 1) ∧
    (∀ c, ∃ k, 0 < k ∧ t c ^ k = 1) ∧ ∀ r c, M r c = s r * t c * H (σ r) (τ c)

/-- The **group condition** for a matrix whose first row and first column consist
of ones: the entrywise product of any two rows is a row. -/
def SatisfiesGroupCondition [NeZero m] (M : Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ c, M 0 c = 1) ∧ (∀ r, M r 0 = 1) ∧ ∀ i j, ∃ k, ∀ c, M i c * M j c = M k c

/-- **The hypothesis in terms of three rows.** Let `H` have entries that are roots
of unity of order dividing `N`. If `H` is not equivalent to a matrix that
satisfies the group condition, there are rows `a`, `a'`, `c` such that
`H_a ∘ H_{a'}^{N-1} ∘ H_c` (with `H^{N-1}` the conjugate of `H`) is not a multiple of
any row. -/
theorem rowFailure_of_not_rootEquivalent_groupCondition [NeZero m] {N : ℕ}
    (H : Matrix (Fin m) (Fin m) K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hne : ¬ ∃ M, RootEquivalent H M ∧ SatisfiesGroupCondition M) :
    ∃ a b x : Fin m, ∀ (y : Fin m) (l : K),
      ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c := by
  obtain ⟨p, rfl⟩ : ∃ p, N = p + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hu (a b : Fin m) : H a b ^ p * H a b = 1 := by rw [← pow_succ]; exact hroot a b
  by_contra hall
  push Not at hall
  apply hne
  let M : Matrix (Fin m) (Fin m) K := fun r c => H r c * H r 0 ^ p * H 0 c ^ p * H 0 0
  have hrow0 (r : Fin m) : M r 0 = 1 := by
    show H r 0 * H r 0 ^ p * H 0 0 ^ p * H 0 0 = 1
    linear_combination (H 0 0 ^ p * H 0 0) * hu r 0 + hu 0 0
  have hcol0 (c : Fin m) : M 0 c = 1 := by
    show H 0 c * H 0 0 ^ p * H 0 c ^ p * H 0 0 = 1
    linear_combination (H 0 0 ^ p * H 0 0) * hu 0 c + hu 0 0
  refine ⟨M, ⟨Equiv.refl _, Equiv.refl _, fun r => H r 0 ^ p, fun c => H 0 c ^ p * H 0 0,
    fun r => ⟨p + 1, by omega, by rw [← pow_mul, mul_comm, pow_mul, hroot, one_pow]⟩,
    fun c => ⟨p + 1, by omega, by
      rw [mul_pow, ← pow_mul, mul_comm p, pow_mul, hroot, hroot, one_pow, one_mul]⟩,
    fun r c => by simp only [M, Equiv.refl_apply]; ring⟩, hcol0, hrow0, fun i j => ?_⟩
  obtain ⟨y, l, hyl⟩ := hall i 0 j
  have hk (c : Fin m) : M i c * M j c =
      (H i 0 ^ p * H j 0 ^ p * H 0 0 * l * H y 0) * M y c := by
    simp only [M]
    linear_combination (H i 0 ^ p * H j 0 ^ p * H 0 0 ^ 2 * H 0 c ^ p) * hyl c -
      (H i 0 ^ p * H j 0 ^ p * H 0 0 ^ 2 * H 0 c ^ p * l * H y c) * hu y 0
  have hκ : H i 0 ^ p * H j 0 ^ p * H 0 0 * l * H y 0 = 1 := by
    have h0 := hk 0
    rw [hrow0, hrow0, hrow0] at h0
    linear_combination -h0
  exact ⟨y, fun c => by rw [hk c, hκ, one_mul]⟩

/-- **Entries that are roots of unity, the bipartisation.** Let `H` be a Hadamard
matrix of order `m ≥ 1` over an exact presented field whose entries are roots of
unity of order dividing `N` (so `Σ_c H(a,c) H(a',c)^{N-1} = m [a = a']`). If `H` is
not equivalent to a matrix that satisfies the group condition, then, in any
numbering of its colours, the problem of `bip(H)` is hard on all graphs and on
bipartite graphs. -/
theorem rootHadamard_bipMatrix_hard_of_not_equivalent [NeZero m] {N d n : ℕ}
    (P : Presentation d) (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N)
    (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hne : ¬ ∃ M, RootEquivalent H M ∧ SatisfiesGroupCondition M)
    (e : Fin n ≃ Bool × Fin m) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
        (fun i i' => bipMatrix H (e i) (e i')) ∧
      BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
        (fun i i' => bipMatrix H (e i) (e i')) := by
  have hfail := rowFailure_of_not_rootEquivalent_groupCondition H hN hroot hne
  exact ⟨rootHadamard_bipMatrix_graphMatrixHard P H hN hroot hhad (Or.inl hfail) e,
    rootHadamard_bipMatrix_bipartiteGraphMatrixHard P H hN hroot hhad (Or.inl hfail) e⟩

/-- **Entries that are roots of unity, the matrix itself.** Let `H` be a Hadamard
matrix of order `d ≥ 1` whose entries are roots of unity of order dividing `N`. If
`H` is not equivalent to a matrix that satisfies the group condition, the problem
of `H` is hard on all graphs. The paper states this for symmetric `H`; symmetry is
not used. -/
theorem rootHadamard_hard_of_not_equivalent {d N : ℕ} [NeZero d] (P : Presentation d)
    (H : Matrix (Fin d) (Fin d) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (d : P.K) else 0)
    (hne : ¬ ∃ M, RootEquivalent H M ∧ SatisfiesGroupCondition M) :
    GraphMatrixStructuredTuringHard P H :=
  rootHadamard_graphMatrixHard P H hN hroot hhad
    (rowFailure_of_not_rootEquivalent_groupCondition H hN hroot hne)

end Roots

end SymPlGH.Paper.AllGraphs
