module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivRawPacketProgram
public import SymPlGH.Encoding.Subtype
public import SymPlGH.Complexity.EncodingTransport

/-!
# Checked public graph query from two equality graph words

The four source-paid root rows feed the tagged packet printer.
Validation is proof-erased: the total raw graph printer already
guarantees that every emitted endpoint is in range. The public graph
query is therefore a standard-TM2 polynomial-time function of the
two checked equality words. Value alignment with the canonical
weighted CSP is proved separately under equal vertex counts.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoEquivPublicCodeProgram.N := natBitEncoding
open GraphMatrixTwoEquivPublicCodeProgram
abbrev GraphMatrixTwoEquivPublicCodeProgram.L := listBitEncoding N
abbrev GraphMatrixTwoEquivPublicCodeProgram.Pair := prodBitEncoding L L
abbrev GraphMatrixTwoEquivPublicCodeProgram.Packet := prodBitEncoding Pair Pair

/-- A checked graph code for every physical packet, even a malformed
one with unequal label-row lengths or missing roots. -/
noncomputable def twoEquivCheckedPacketCode
    (packet : (List ℕ × List ℕ) ×
      (List ℕ × List ℕ)) : Code :=
  compactCheckedCode
    (taggedClassOriginsProgram.run packet.1)
    (taggedClassEdgesProgram.run packet.2)

/-- The checked output uses exactly the raw packet program's bits. -/
noncomputable def twoEquivCheckedPacketProgram :
    Program ((List ℕ × List ℕ) ×
        (List ℕ × List ℕ)) Code Packet bitEncoding := by
  have hpoly : PolytimeComputable Packet bitEncoding
      twoEquivCheckedPacketCode := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := twoEquivCheckedPacketCode)
      (raw := twoEquivRawPacketProgram.polytime)
    · intro _
      rfl
    · intro packet
      rfl
  exact Program.ofPolytime Packet bitEncoding
    twoEquivCheckedPacketCode hpoly

/-- `twoEquivCheckedPacketProgram` computes `twoEquivCheckedPacketCode`. -/
@[simp] theorem twoEquivCheckedPacketProgram_run
    (packet : (List ℕ × List ℕ) ×
      (List ℕ × List ℕ)) :
    twoEquivCheckedPacketProgram.run packet =
      twoEquivCheckedPacketCode packet := rfl

/-- Complete costed public query writer from two checked equality
graph words. It is total; its exact value law is stated when both
words declare the same variable count. -/
noncomputable def twoEquivPublicCodeProgram :
    Program (Code × Code) Code
      (prodBitEncoding bitEncoding bitEncoding)
      bitEncoding :=
  twoEquivCheckedPacketProgram.comp twoEquivRootRowsProgram

/-- The public code program writes the two-equivalence code. -/
@[simp] theorem twoEquivPublicCodeProgram_run
    (first second : Code) :
    twoEquivPublicCodeProgram.run (first, second) =
      twoEquivCheckedPacketCode
        (twoEquivRootRowsProgram.run (first, second)) := rfl

end SymPlGH.Problem.GraphMatrix
