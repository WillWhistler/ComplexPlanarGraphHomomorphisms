module

public import SymPlGH.Paper.PrintedForms.AllGraphsPrinted

/-!
# Theorem 8.8 in full

Theorem 8.8 (real Hadamard matrices on all graphs) as printed: the statement for every real
Hadamard matrix that is not equivalent to a matrix satisfying the group condition, and its
case of the Paley matrix `H₁₂`, with `bip(H₁₂^±)` of order `48` and `bip(H₁₂)` of order `24`.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.Example
  SymPlGH.Paper.RealHadamard

/-- **Theorem 8.8** (real Hadamard matrices on all graphs). Let `H` be a real Hadamard matrix
that is not equivalent to a matrix that satisfies the group condition. Then computing the value
of `bip(H^±)` on all graphs is hard, and so is computing the value of `bip(H)`, the matrix
without twins; each of the two is hard already on the bipartite graphs (over every exact
presentation and in any numbering of the colours). In particular this holds for the matrices
`bip(H₁₂^±)` of order `48` and `bip(H₁₂)` of order `24`. -/
theorem realHadamard_allGraphs_hard_full :
    (∀ {q : ℕ} [NeZero q] {H : Matrix (Fin q) (Fin q) ℤ}, IsRealHadamard H →
      ¬ EquivalentToGroupCondition H → ∀ {d n n' : ℕ} (P : Presentation d)
      (e : Fin n ≃ Colour q) (e' : Fin n' ≃ Bool × Fin q),
      GraphMatrixStructuredTuringHard (P.graphDomain n)
          (fun i j => (twinnedDouble H (e i) (e j) : P.K)) ∧
        BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
          (fun i j => (twinnedDouble H (e i) (e j) : P.K)) ∧
        GraphMatrixStructuredTuringHard (P.graphDomain n')
          (fun i j => (bipartisation H (e' i) (e' j) : P.K)) ∧
        BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n')
          (fun i j => (bipartisation H (e' i) (e' j) : P.K))) ∧
    (∀ {d : ℕ} (P : Presentation d) (e : Fin 48 ≃ Colour 12) (e' : Fin 24 ≃ Bool × Fin 12),
      GraphMatrixStructuredTuringHard (P.graphDomain 48)
          (fun i j => (twinnedDouble paley (e i) (e j) : P.K)) ∧
        BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 48)
          (fun i j => (twinnedDouble paley (e i) (e j) : P.K)) ∧
        GraphMatrixStructuredTuringHard (P.graphDomain 24)
          (fun i j => (bipartisation paley (e' i) (e' j) : P.K)) ∧
        BipartiteGraphMatrixStructuredTuringHard (P.graphDomain 24)
          (fun i j => (bipartisation paley (e' i) (e' j) : P.K))) :=
  ⟨fun hH hne _ _ _ P e e' => realHadamard_allGraphs_hard_core hH hne P e e',
    fun P e e' => paley_allGraphs_hard P e e'⟩

/-- **Theorem 8.8 (real Hadamard matrices on all graphs).** The printed statement: `realHadamard_allGraphs_hard_full`. -/
alias realHadamard_allGraphs_hard := realHadamard_allGraphs_hard_full

end SymPlGH.Paper.AllGraphs
