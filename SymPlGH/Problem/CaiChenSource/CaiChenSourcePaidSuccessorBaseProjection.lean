module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPrefixQuery

/-!
# Runtime stack to public marginal base

The old physical cache resolvers only need the checked CSP, suffix
number, support frame, cache, and registry. This projection computes
their base `(checked, stack.length)` from the source-paid stack as a
polynomial-time word transformation. It permits reuse of their
physical branch logic with the new source-paid numeric query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Read the checked input and runtime successor suffix from the
stored packet stack. -/
noncomputable def sourcePaidSuccessorBaseProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (SourcePaidPacketStackSource P L fallback operation)
      (CheckedRawCSP L × ℕ)
      (sourcePaidPacketStackSourceEncoding P L fallback operation)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding) := by
  let Checked := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Raw := prodBitEncoding Checked Stack
  let Source := sourcePaidPacketStackSourceEncoding P L
    fallback operation
  let raw : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) Source Raw :=
    Program.eraseSubtype Raw (fun source =>
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation source.1 source.2)
  let checked : Program _ (CheckedRawCSP L) Source Checked :=
    (projectFirst Checked Stack).comp raw
  let stack : Program _ (OriginalMarginalPacketStack P L)
      Source Stack :=
    (projectSecond Checked Stack).comp raw
  let suffix : Program _ ℕ Source natBitEncoding :=
    (lengthFramedList
      (originalMarginalPacketRecordEncoding P L)).comp stack
  exact checked.fanout suffix

/-- The base program reads the base and the stack length. -/
@[simp] theorem sourcePaidSuccessorBaseProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation) :
    (sourcePaidSuccessorBaseProgram P L fallback operation).run
      source = (source.val.1, source.val.2.length) := by
  rfl

end SymPlGH.Problem.CaiChen
