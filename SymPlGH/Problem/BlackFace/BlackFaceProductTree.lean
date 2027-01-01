module

public import SymPlGH.Core.LabelledCycleMatrixProduct
public import SymPlGH.Problem.Record.RecordMatchedRows

/-!
# Product trees for the host trace of a black face

The leaves follow the given occurrence walk. Each binary node
multiplies its left and right messages in that order. The final
unary coupon closes the host by the matrix trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH
open scoped BigOperators

variable {Letter : Type}

/-- The product trees of a black face. -/
abbrev BlackFaceProductTree (Letter : Type) := FixedRecordTree Unit Letter Unit Unit

abbrev faceLeaf (letter : Letter) : FixedRecordInstruction Unit Letter Unit Unit :=
  .inl (letter,[()])

abbrev faceJoin : FixedRecordInstruction Unit Letter Unit Unit :=
  .inr (.inr ((),[()]))

abbrev BlackFaceBlackFaceProductTree.faceTrace : FixedRecordInstruction Unit Letter Unit Unit :=
  .inr (.inl ((),[()]))
open BlackFaceBlackFaceProductTree

/-- One leaf instruction per occurrence and one product per
additional occurrence, followed by the trace. -/
def blackFaceProductPostorder (word : List Letter) : List (FixedRecordInstruction Unit Letter Unit Unit) :=
  (word.map faceLeaf) ++ (word.tail.map (fun _ => faceJoin)) ++ (word.take 1).map (fun _ => faceTrace)

section ExactRead

variable {K D Label : Type} [Field K] [Fintype D] [DecidableEq D] {width : ℕ}
  (chart : (Label → Matrix D D K) ≃ₗ[K] (Fin width → K))
  (read : Letter → Label → Matrix D D K)

end ExactRead
end SymPlGH.Record
