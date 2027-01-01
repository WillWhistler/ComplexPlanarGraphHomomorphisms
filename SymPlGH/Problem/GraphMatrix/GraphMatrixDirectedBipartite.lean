module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents

/-!
# Directed bipartite matrix expansion

This is the exact algebraic part of the directed `bip(A)` construction
in Bulatov–Grohe, Lemmas 10–11. The matrix has only an upper-right
block. A declared orientation of an edge list induces a colour-copy
assignment whose edge weight is exactly the original weight.

The unrestricted sum also counts both colour copies at isolated
vertices. Its normalization and a public reduction are separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

universe u

/-- The directed upper-right block expansion of a square matrix. -/
def directedBipartiteMatrix {R : Type u} [Zero R] {d : ℕ}
    (M : Fin d → Fin d → R) :
    Fin (d + d) → Fin (d + d) → R :=
  fun i j =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl a, Sum.inr b => M a b
    | _, _ => 0

/-- The directed bipartite matrix has the entries of `M` from left to right. -/
@[simp] theorem directedBipartiteMatrix_left_right
    {R : Type u} [Zero R] {d : ℕ}
    (M : Fin d → Fin d → R) (i j : Fin d) :
    directedBipartiteMatrix M (Fin.castAdd d i)
      (Fin.natAdd d j) = M i j := by
  change directedBipartiteMatrix M
    (finSumFinEquiv (Sum.inl i))
    (finSumFinEquiv (Sum.inr j)) = M i j
  simp only [directedBipartiteMatrix, Equiv.symm_apply_apply]

/-- The directed bipartite matrix vanishes between two left states. -/
@[simp] theorem directedBipartiteMatrix_left_left
    {R : Type u} [Zero R] {d : ℕ}
    (M : Fin d → Fin d → R) (i j : Fin d) :
    directedBipartiteMatrix M (Fin.castAdd d i)
      (Fin.castAdd d j) = 0 := by
  change directedBipartiteMatrix M
    (finSumFinEquiv (Sum.inl i))
    (finSumFinEquiv (Sum.inl j)) = 0
  simp only [directedBipartiteMatrix, Equiv.symm_apply_apply]

/-- The directed bipartite matrix vanishes from right to left. -/
@[simp] theorem directedBipartiteMatrix_right_left
    {R : Type u} [Zero R] {d : ℕ}
    (M : Fin d → Fin d → R) (i j : Fin d) :
    directedBipartiteMatrix M (Fin.natAdd d i)
      (Fin.castAdd d j) = 0 := by
  change directedBipartiteMatrix M
    (finSumFinEquiv (Sum.inr i))
    (finSumFinEquiv (Sum.inl j)) = 0
  simp only [directedBipartiteMatrix, Equiv.symm_apply_apply]

/-- The directed bipartite matrix vanishes between two right states. -/
@[simp] theorem directedBipartiteMatrix_right_right
    {R : Type u} [Zero R] {d : ℕ}
    (M : Fin d → Fin d → R) (i j : Fin d) :
    directedBipartiteMatrix M (Fin.natAdd d i)
      (Fin.natAdd d j) = 0 := by
  change directedBipartiteMatrix M
    (finSumFinEquiv (Sum.inr i))
    (finSumFinEquiv (Sum.inr j)) = 0
  simp only [directedBipartiteMatrix, Equiv.symm_apply_apply]

end SymPlGH.Problem.GraphMatrix
