module

public import SymPlGH.Problem.CaiChen.CaiChenMarginalRowSupportPreservation
public import SymPlGH.Problem.CaiChen.CaiChenLocalRayClassPreservation

/-!
# Common-operation preservation of a named marginal ray class

The phase-Gram realization of the row-ray relation applies at any
fixed original marginal split. A complete numeric table and a
locally exact scalar identify its labels with those rays.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- A common operation preserves the marginal ray class fibres. -/
theorem originalMarginalRayClassFiber_preserves_of_commonOperation
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 =
          source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar
      source.val.1)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (classId : Fin d) :
    PreservesRelation operation
      (OriginalMarginalRayClassFiber P L scalar fallback
        source classId) := by
  let base := source.val.1
  let arity := originalMarginalPrefixArity P L base
  let f := base.1.val.nonplanarMarginal L base.1.property
    (arity + 1) base.2 hcount
  have hreal : NonplanarRealizable L (arity + 1) f :=
    base.1.val.nonplanarMarginal_realizable L
      base.1.property (arity + 1) base.2 hcount
  have hphase : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f) :=
    hcommon (arity + arity) _
      (hreal.nonzeroRowRayRelation_pp P L hfinite)
  exact originalMarginalRayClassFiber_preserves_of_phaseGram_at
    P L scalar fallback source hcount hscalar operation
      hmalTsev hphase classId

end SymPlGH.Problem.CaiChen
