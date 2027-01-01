module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltLowerMarkers
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorSearchContext
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRootCached

/-!
# Runtime successor type search from a stored packet

The lower physical frame and its markers come from the literal top
packet. A generic costed class-label oracle, supplied independently
for the source-paid successor context, drives the generic
type-search controller. The source word remains the checked CSP and
stored packet stack. Construction of an independent label oracle is
an explicit separate resource.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

private theorem checkedMarginal_congr_suffix
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (front first second : ℕ)
    (heq : first = second)
    (hfirst : front + first = input.val.variableCount)
    (hsecond : front + second = input.val.variableCount) :
    input.val.nonplanarMarginal L input.property front first
        hfirst =
      input.val.nonplanarMarginal L input.property front second
        hsecond := by
  subst second
  rfl

/-- Attach the literal lower frame of the stored top packet to its
source-paid runtime stack. -/
noncomputable def sourcePaidBuiltLowerTypeSearchSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : OriginalMarginalPacketRecord P L) :
    Program (SourcePaidPacketStackSource P L fallback
      operation)
      (SourcePaidPacketStackSource P L fallback operation ×
        SplitLocalClassState d)
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (splitLocalClassStateEncoding d)) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Source := sourcePaidPacketStackSourceEncoding P L
    fallback operation
  let Base := prodBitEncoding C natBitEncoding
  let Frame := splitLocalClassStateEncoding d
  let raw : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) Source
      (prodBitEncoding C Stack) :=
    Program.eraseSubtype (prodBitEncoding C Stack)
      (fun source =>
        IsSourcePaidOriginalMarginalPacketStack P L
          fallback operation source.1 source.2)
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation default).comp raw
  let frame : Program _ (SplitLocalClassState d) Source
      Frame := (projectSecond Base Frame).comp lower
  exact (Program.identity Source).fanout frame

/-- The lower type search source program pairs the source with the frame part of its raw lower
    frame. -/
@[simp] theorem sourcePaidBuiltLowerTypeSearchSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback
      operation) :
    (sourcePaidBuiltLowerTypeSearchSourceProgram P L
      fallback operation default).run source =
      (source,
        ((sourcePaidStackRawLowerFrameProgram P L fallback
          operation default).run source.val).2) := by
  rfl

end SymPlGH.Problem.CaiChen
