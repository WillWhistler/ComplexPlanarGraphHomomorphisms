module

public import SymPlGH.Problem.CaiChen.CaiChenValidPacketRecord
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-built append of an exact packet record

The completed split and the existing packet stack are encoded input.
The printer appends one physical record. Its packet contract is
proved from the source and class-family certificates.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print one completed packet record and append it to the physical
stack. -/
noncomputable def appendCompletedHigherPacketRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (OriginalMarginalPacketStack P L ×
        SplitLocalClassRetained P L scalar)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding
        (originalMarginalPacketStackEncoding P L)
        (splitLocalClassRetainedEncoding P L scalar))
      (originalMarginalPacketStackEncoding P L) := by
  let R := originalMarginalPacketRecordEncoding P L
  let S := splitLocalClassRetainedEncoding P L scalar
  let ListR := originalMarginalPacketStackEncoding P L
  let stack : Program _ _ (prodBitEncoding ListR S) ListR :=
    projectFirst ListR S
  let retained : Program _ _ (prodBitEncoding ListR S) S :=
    projectSecond ListR S
  let newRecord :=
    (completedHigherPacketRecordProgram P L scalar fallback
      operation reset).comp retained
  let one := (singletonFramedList R).comp newRecord
  exact (appendFramedList R).comp (stack.fanout one)

/-- The append program appends the completed packet record. -/
@[simp] theorem appendCompletedHigherPacketRecordProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (stack : OriginalMarginalPacketStack P L)
    (retained : SplitLocalClassRetained P L scalar) :
    (appendCompletedHigherPacketRecordProgram P L scalar
      fallback operation reset).run (stack, retained) =
      stack ++
        [(completedHigherPacketRecordProgram P L scalar
          fallback operation reset).run retained] := by
  rfl

end SymPlGH.Problem.CaiChen
