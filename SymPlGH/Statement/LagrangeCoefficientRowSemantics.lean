module

public import SymPlGH.Statement.LagrangeCoefficientRowProgram
public import SymPlGH.Core.ListEraseIdxProduct
public import SymPlGH.Core.Finite.FiniteLagrangeFactorization

/-!
# Correctness of the indexed Lagrange coefficient machine

The machine deletes the requested position from a physical node list.
For an in-range index, the resulting row has exactly one coefficient
for every node and agrees entrywise with the corresponding Lagrange
basis polynomial.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical BigOperators
open Polynomial

variable {d : ℕ} (P : Presentation d)

/-- The linear factor product of the other nodes is the Lagrange linear factor product. -/
theorem Presentation.linearFactorProduct_eraseIdx_eq_lagrange
    (nodes : List P.K) (i : Fin nodes.length) :
    P.linearFactorProduct (nodes.eraseIdx i.val) =
      SymPlGH.lagrangeLinearFactorProduct nodes.get i := by
  unfold Presentation.linearFactorProduct
    SymPlGH.lagrangeLinearFactorProduct
  exact SymPlGH.list_eraseIdx_map_prod_eq_finset nodes i
    (fun other => X - C other)

/-- Each Lagrange coefficient row has one entry per node. -/
theorem Presentation.lagrangeCoefficientRowProgram_length
    (nodes : List P.K) (i : Fin nodes.length) :
    (P.lagrangeCoefficientRowProgram.run (i.val, nodes)).length =
      nodes.length := by
  rw [P.lagrangeCoefficientRowProgram_run,
    List.length_map, P.linearFactorCoefficientRow_length]
  exact List.length_eraseIdx_add_one i.isLt

/-- The costed machine's entry at `k` is precisely the `k`th
coefficient of the Lagrange basis at the selected node. -/
theorem Presentation.lagrangeCoefficientRowProgram_getElem
    (nodes : List P.K) (i k : Fin nodes.length) :
    (P.lagrangeCoefficientRowProgram.run (i.val, nodes))[k.val]'(by
      rw [P.lagrangeCoefficientRowProgram_length nodes i]
      exact k.isLt) =
      (Lagrange.basis Finset.univ nodes.get i).coeff k.val := by
  have hrest : (nodes.eraseIdx i.val).length + 1 = nodes.length :=
    List.length_eraseIdx_add_one i.isLt
  have hget : nodes[i.val]?.getD 0 = nodes.get i := by
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  have hden : ((nodes.eraseIdx i.val).map fun other =>
        nodes.get i - other).prod =
      SymPlGH.lagrangeDifferenceProduct nodes.get i :=
    SymPlGH.list_eraseIdx_map_prod_eq_finset nodes i
      (fun other => nodes.get i - other)
  have hpoly := P.linearFactorProduct_eraseIdx_eq_lagrange nodes i
  simp only [P.lagrangeCoefficientRowProgram_run]
  simp only [List.getElem_map]
  simp only [Presentation.linearFactorCoefficientRow,
    List.getElem_ofFn]
  rw [hget, hden, hpoly]
  exact (SymPlGH.lagrangeBasis_coeff_eq_normalizedLinearFactorCoeff
    nodes.get i k.val).symm

end SymPlGH.Statement
