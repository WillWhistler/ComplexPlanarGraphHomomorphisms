module

public import SymPlGH.Problem.CaiChen.CaiChenDescendingMarginalSemanticBridge
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCaiChenCommonOperation
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRayLabelOracle

/-!
# Common-operation preservation of original marginal rows

Each weighted original CSP marginal belongs to the fixed language's
nonplanar closure. Its nonzero support is preserved by the common
operation; projection of the final row coordinate preserves the
corresponding nonzero row-vector support.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem

/-- Every valid original marginal row-support relation is preserved
by the fixed operation that preserves the full PP-support closure. -/
theorem originalMarginalRowSupported_preserves_of_commonOperation
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount) :
    PreservesRelation operation
      (OriginalMarginalRowSupported P L base) := by
  let arity := originalMarginalPrefixArity P L base
  let f := base.1.val.nonplanarMarginal L base.1.property
    (arity + 1) base.2 hcount
  have hreal : NonplanarRealizable L (arity + 1) f :=
    base.1.val.nonplanarMarginal_realizable L
      base.1.property (arity + 1) base.2 hcount
  have hfull : PreservesRelation operation
      (fun tuple : Fin (arity + 1) → Fin d =>
        f tuple ≠ 0) :=
    hcommon (arity + 1) _
      (NonplanarPPRelation.support hreal)
  have hprojected :=
    PreservesRelation.lastCoordinateProjection operation
      hfull
  have heq : OriginalMarginalRowSupported P L base =
      lastCoordinateProjection
        (fun tuple : Fin (arity + 1) → Fin d =>
          f tuple ≠ 0) := by
    funext pre
    exact propext (by
      change originalMarginalRowValue P L base pre ≠ 0 ↔ _
      simp only [originalMarginalRowValue, hcount,
        dite_true]
      exact nonplanarRowVector_ne_zero_iff_lastProjection
        f pre)
  rw [heq]
  exact hprojected

/-- The middle relation of a descending packet step is the support
of the next original marginal, so the same common operation
preserves it. -/
theorem originalMarginalSumLast_preserves_of_commonOperation
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount) :
    PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh) pre ≠ 0) := by
  have hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount := by omega
  let next := input.val.nonplanarMarginal L input.property
    (rowArity + 1) (suffix + 1) hlow
  have hreal : NonplanarRealizable L (rowArity + 1)
      next :=
    input.val.nonplanarMarginal_realizable L input.property
      (rowArity + 1) (suffix + 1) hlow
  have hsupport : PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        next pre ≠ 0) :=
    hcommon (rowArity + 1) _
      (NonplanarPPRelation.support hreal)
  have heq :
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh) pre ≠ 0) =
      (fun pre => next pre ≠ 0) := by
    funext pre
    exact propext (by
      rw [originalMarginal_sumLast_eq_next P L input
        rowArity suffix hhigh hlow pre])
  rw [heq]
  exact hsupport

end SymPlGH.Problem.CaiChen
