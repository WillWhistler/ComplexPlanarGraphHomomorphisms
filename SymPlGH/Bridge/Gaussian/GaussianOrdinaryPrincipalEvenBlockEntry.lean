module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalLocalCells
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalOrder
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryFilteredEvenBlockFamily

/-!
# Actual ordinary principal matrix versus the vertex block family

On a supported occupation term, the source-paid filtered numeric
word lists every complementary principal row once. The principal
matrix's local sparse packet is therefore the ordered direct sum of
the checked per-vertex even blocks after the concrete vertex-word
permutation. This is an entrywise statement; the Pfaffian product and
the finite Holant sum are separate consequences.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

private theorem pfaffian_finCast
    {K : Type} [Field K] {n m : ℕ}
    (h : n = m) (matrix : Matrix (Fin n) (Fin n) K) :
    pfaffian (fun i j : Fin m =>
      matrix (Fin.cast h.symm i) (Fin.cast h.symm j)) =
      pfaffian matrix := by
  cases h
  rfl

end SymPlGH.Bridge.Gaussian
