module

public import SymPlGH.Bridge.Challenge.ChallengeClosedArityUniform
public import SymPlGH.Complexity.Structured.Natural

/-!
# Uniform machines for closed-shape counts

The flag count is twice the input edge count. The vertex count is the
length of the certified arity table, so it includes isolated
nullary rows. Both programs work under the dependent raw-code encoding
with a single TM2 witness across all input sizes.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedCountsUniform

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open ClosedPortTableUniform

/-- The polynomial-time program sending `(flattenCode code)` to `(closedRawShape code).flag_count`. -/
noncomputable def flatFlagCountProgram :
    Program (ℕ × (List FlatRow × List FlatRow)) ℕ
      flatCodeEncoding natBitEncoding :=
  TM2NatShift.doubleProgram.comp
    (projectFirst natBitEncoding flatSidesEncoding)

/-- The flag count program computes the number of flags of the closed raw shape. -/
theorem flatFlagCountProgram_run (code : RawCode) :
    flatFlagCountProgram.run (flattenCode code) =
      (closedRawShape code).flag_count := by
  change 2 * code.edgeCount = code.edgeCount * 2
  omega

/-- Count the two flags of each input edge. -/
noncomputable def flagCountProgram :
    Program RawCode ℕ rawCodeBitEncoding natBitEncoding where
  run := fun code => (closedRawShape code).flag_count
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).flag_count)
      flattenCode_encode_eq
      (fun code => by rw [flatFlagCountProgram_run code])
      flatFlagCountProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).flag_count)
      flattenCode_encode_eq
      (fun code => by rw [flatFlagCountProgram_run code])
      flatFlagCountProgram.polytime

/-- Counting the certified arity list counts all input vertices, including
rows with no incident edges. -/
noncomputable def vertexCountProgram :
    Program RawCode ℕ rawCodeBitEncoding natBitEncoding :=
  ((lengthFramedList natBitEncoding).comp
    ClosedArityUniform.program).transport
      (fun code => (closedRawShape code).vertexCount)
      (fun code => by
        change ((closedRawShape code).arity).length =
          (closedRawShape code).vertexCount
        simp [closedRawShape])

end SymPlGH.Bridge.ClosedCountsUniform
