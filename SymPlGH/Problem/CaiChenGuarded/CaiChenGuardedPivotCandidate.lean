module

public import SymPlGH.Problem.CaiChen.CaiChenScalarReturnFrame

/-!
# Encoded candidate child call and return frame

The candidate reads the completed packet at the predecessor index,
retains the checked CSP source, and prints a child scalar context
plus its return frame. A separate guard rejects level zero and an
absent packet; the candidate's default data are never used on a
positive present-packet branch.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Form the physical child-call/return-frame pair from one active
runtime context. -/
noncomputable def stackScalarPivotCandidateProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (StackScalarRuntimeContext P L)
      (StackScalarRuntimeContext P L ×
        StackScalarReturnFrame P)
      (stackScalarRuntimeContextEncoding P L)
      (prodBitEncoding (stackScalarRuntimeContextEncoding P L)
        (stackScalarReturnFrameEncoding P)) := by
  let C := checkedRawCSPBitEncoding L
  let S := originalMarginalPacketStackEncoding P L
  let N := natBitEncoding
  let D := finBitEncoding d
  let A := listBitEncoding D
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding D V
  let Row := stackIndexedPacketRowContextEncoding P L
  let In := stackScalarRuntimeContextEncoding P L
  let predecessor := runtimeStackScalarPredecessorProgram P L
  let source : Program _ _ In C :=
    (projectFirst C Row).comp predecessor
  let row : Program _ _ In Row :=
    (projectSecond C Row).comp predecessor
  let packet : Program _ _ In
      (optionBitEncoding Pair) :=
    (stackIndexedNormalizedPacketProgram P L fallback
      operation).comp row
  let filled : Program _ _ In Pair :=
    (optionGetD Pair (fallback, [])).comp packet
  let pivot : Program _ _ In D :=
    (projectFirst D V).comp filled
  let frame : Program _ _ In
      (stackScalarReturnFrameEncoding P) :=
    (stackScalarReturnFrameProgram P).comp filled
  let stack : Program _ _ In S :=
    (projectFirst S (prodBitEncoding N A)).comp row
  let rowTail : Program _ _ In (prodBitEncoding N A) :=
    (projectSecond S (prodBitEncoding N A)).comp row
  let level : Program _ _ In N :=
    (projectFirst N A).comp rowTail
  let pre : Program _ _ In A :=
    (projectSecond N A).comp rowTail
  let child : Program _ _ In
      (stackScalarRuntimeContextEncoding P L) :=
    source.fanout
      (stack.fanout (level.fanout (pre.fanout pivot)))
  exact child.fanout frame

/-- The pivot candidate program computes the pivot candidate. -/
@[simp] theorem stackScalarPivotCandidateProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (stackScalarPivotCandidateProgram P L fallback
      operation).run
        (input, (stack, (level, (pre, colour)))) =
      let packet :=
        (stackIndexedNormalizedPacketProgram P L fallback
          operation).run
            (stack, (level - 1, pre ++ [colour]))
      let selected := packet.getD (fallback, [])
      ((input, (stack, (level - 1,
          (pre ++ [colour], selected.1)))),
        (selected, selected.2.sum)) := by
  rfl

end SymPlGH.Problem.CaiChen
