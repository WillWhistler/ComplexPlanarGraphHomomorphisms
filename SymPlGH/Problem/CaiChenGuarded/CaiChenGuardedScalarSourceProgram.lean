module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarPhysicalController
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed source and marker printer for one scalar controller run

A unary public cap pays for the finite controller budget. The source
program copies the checked CSP and completed packet stack into a fresh
controller state and prints exactly the required unit markers whenever
the cap dominates twice the active suffix depth plus two.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Read the scalar call's active suffix level from its encoded
source-bearing runtime context. -/
noncomputable def guardedScalarRuntimeLevelProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (StackScalarRuntimeContext P L) ℕ
      (stackScalarRuntimeContextEncoding P L)
      natBitEncoding := by
  let StackCall := stackIndexedSuccessorContextEncoding P L
  let Row := prodBitEncoding
    (listBitEncoding (finBitEncoding d)) (finBitEncoding d)
  let Query := prodBitEncoding natBitEncoding Row
  let stackCall : Program _ _ (stackScalarRuntimeContextEncoding P L)
      StackCall :=
    projectSecond (checkedRawCSPBitEncoding L) StackCall
  let query : Program _ _ (stackScalarRuntimeContextEncoding P L)
      Query :=
    (projectSecond
      (originalMarginalPacketStackEncoding P L) Query).comp
        stackCall
  exact (projectFirst natBitEncoding Row).comp query

/-- `guardedScalarRuntimeLevelProgram` computes `level`. -/
@[simp] theorem guardedScalarRuntimeLevelProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d)) (colour : Fin d) :
    (guardedScalarRuntimeLevelProgram P L).run
      (input, (stack, (level, (pre, colour)))) =
        level := rfl

/-- Print a list of at most the supplied unary cap markers. The
binary count is twice the active level plus two. -/
noncomputable def cappedGuardedScalarMarkers :
    Program (ℕ × ℕ) (List Unit)
      (prodBitEncoding natBitEncoding unaryNatBitEncoding)
      (listBitEncoding unitBitEncoding) := by
  let Input := prodBitEncoding natBitEncoding unaryNatBitEncoding
  let level : Program _ ℕ Input natBitEncoding :=
    projectFirst natBitEncoding unaryNatBitEncoding
  let cap : Program _ ℕ Input unaryNatBitEncoding :=
    projectSecond natBitEncoding unaryNatBitEncoding
  let incremented : Program _ ℕ Input natBitEncoding :=
    successor.comp level
  let double : Program ℕ ℕ natBitEncoding natBitEncoding :=
    add.comp
      ((Program.identity natBitEncoding).fanout
        (Program.identity natBitEncoding))
  let count := double.comp incremented
  let unit : Program _ Unit Input unitBitEncoding :=
    constant Input unitBitEncoding ()
  exact (boundedReplicateValue unitBitEncoding).comp
    (unit.fanout (count.fanout cap))

/-- The capped markers program lists `min (2 (level + 1)) cap` markers. -/
@[simp] theorem cappedGuardedScalarMarkers_run
    (level cap : ℕ) :
    cappedGuardedScalarMarkers.run (level, cap) =
      List.replicate (min (2 * (level + 1)) cap) () := by
  simp [cappedGuardedScalarMarkers]
  omega

/-- Turn one source-bearing scalar call into a fresh controller
state with no pending return frame and no answer. -/
noncomputable def guardedScalarControllerStartProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (StackScalarRuntimeContext P L)
      (GuardedScalarControllerState P L)
      (stackScalarRuntimeContextEncoding P L)
      (guardedScalarControllerStateEncoding P L) := by
  let C := stackScalarRuntimeContextEncoding P L
  let FL := listBitEncoding (stackScalarReturnFrameEncoding P)
  let O := optionBitEncoding P.bitEncoding
  let frames : Program _ _ C FL := constant C FL []
  let answer : Program _ _ C O := constant C O none
  exact frames.fanout ((Program.identity C).fanout answer)

/-- The controller starts with an empty stack and no answer. -/
@[simp] theorem guardedScalarControllerStartProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (call : StackScalarRuntimeContext P L) :
    (guardedScalarControllerStartProgram P L).run call =
      ([], (call, none)) := rfl

/-- Print the entire capped-fold source from the public unary cap
and one complete runtime scalar call. -/
noncomputable def guardedScalarControllerSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program (ℕ × StackScalarRuntimeContext P L)
      ((ℕ × GuardedScalarControllerState P L) × List Unit)
      (prodBitEncoding unaryNatBitEncoding
        (stackScalarRuntimeContextEncoding P L))
      (inputEncoding
        (cappedThreadStateEncoding
          (guardedScalarControllerStateEncoding P L))
        unitBitEncoding) := by
  let C := stackScalarRuntimeContextEncoding P L
  let In := prodBitEncoding unaryNatBitEncoding C
  let cap : Program _ ℕ In unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding C
  let call : Program _ _ In C :=
    projectSecond unaryNatBitEncoding C
  let level : Program _ ℕ In natBitEncoding :=
    (guardedScalarRuntimeLevelProgram P L).comp call
  let start : Program _ _ In
      (guardedScalarControllerStateEncoding P L) :=
    (guardedScalarControllerStartProgram P L).comp call
  let markers : Program _ _ In
      (listBitEncoding unitBitEncoding) :=
    cappedGuardedScalarMarkers.comp (level.fanout cap)
  exact (cap.fanout start).fanout markers

/-- The controller source program pairs the cap and the start state of the call with `min (2 *
    (level + 1)) cap` markers. -/
@[simp] theorem guardedScalarControllerSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level cap : ℕ)
    (pre : List (Fin d)) (colour : Fin d) :
    (guardedScalarControllerSourceProgram P L).run
      (cap, (input, (stack, (level, (pre, colour))))) =
    ((cap,
      ([], ((input, (stack, (level, (pre, colour)))), none))),
      List.replicate (min (2 * (level + 1)) cap) ()) := by
  simp [guardedScalarControllerSourceProgram]

end SymPlGH.Problem.CaiChen
