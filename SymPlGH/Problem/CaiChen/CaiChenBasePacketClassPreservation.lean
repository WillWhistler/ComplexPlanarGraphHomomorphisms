module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketRecordProgram
public import SymPlGH.Problem.CaiChen.CaiChenLocalRayClassPreservation
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayPPRelation

/-!
# Common-operation closure for the public root packet

Finite type supplies a Mal'tsev operation preserving all nonplanar
primitive-positive relations. The nonzero row-ray relation of the
zero-suffix marginal is one such relation. Exactness of the terminal
scalar at this split identifies the table's numeric classes with
those preserved rays.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A common operation preserves the base packet ray classes. -/
theorem basePacketRayClassPreserved_of_commonOperation
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (input : BasePacketInput L) :
    BasePacketRayClassPreserved P L hfinite fallback
      operation hmalTsev tables scalarConstant exponent
        houtput rayReset input := by
  let source := (basePhysicalSourceProgram P L operation
    hmalTsev tables fallback).run input
  let table :=
    (certifiedPhysicalRayTableSourceProgramAt P L
      hfinite fallback operation hmalTsev
      (terminalMarginalScalarProgram P L fallback)
      scalarConstant exponent houtput rayReset).run source
  obtain ⟨hcount, hscalar⟩ := table.property
  let base := table.val.val.1
  let arity := originalMarginalPrefixArity P L base
  let f := base.1.val.nonplanarMarginal L base.1.property
    (arity + 1) base.2 hcount
  have hrealizable : NonplanarRealizable L (arity + 1) f :=
    base.1.val.nonplanarMarginal_realizable L
      base.1.property (arity + 1) base.2 hcount
  have hphaseGram : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f) :=
    hcommon (arity + arity)
      (NonplanarNonzeroRowRayRelation P f)
      (hrealizable.nonzeroRowRayRelation_pp P L hfinite)
  intro classId
  exact originalMarginalRayClassFiber_preserves_of_phaseGram_at
    P L (terminalMarginalScalarProgram P L fallback)
    fallback table.val hcount hscalar operation hmalTsev
    hphaseGram classId

end SymPlGH.Problem.CaiChen
