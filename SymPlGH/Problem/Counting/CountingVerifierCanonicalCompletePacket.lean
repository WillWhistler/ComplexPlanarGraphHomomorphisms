module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalGlobalStreamPrograms
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalTransitionRelationPostfix

/-!
# Complete physical verifier-to-exact-three-CNF packet

All three canonical local relations have source-paid postfix
printers. The transition printer is lifted to each flat row offset,
then the physical packet and exact-three-CNF compilers are composed.
The resulting official word is parsimonious for every source word.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalCompletePacket


open SymPlGH.Statement
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Complexity.Structured

abbrev CountingVerifierCanonicalCompletePacket.B := bitstringEncoding
open CountingVerifierCanonicalCompletePacket
abbrev N_countingVerifierCanonicalCompletePacket := natBitEncoding
abbrev T_countingVerifierCanonicalCompletePacket := prodBitEncoding N_countingVerifierCanonicalCompletePacket N_countingVerifierCanonicalCompletePacket
abbrev L_countingVerifierCanonicalCompletePacket := listBitEncoding T_countingVerifierCanonicalCompletePacket
abbrev PacketBits_countingVerifierCanonicalCompletePacket := prodBitEncoding
  (prodBitEncoding L_countingVerifierCanonicalCompletePacket (listBitEncoding L_countingVerifierCanonicalCompletePacket)) L_countingVerifierCanonicalCompletePacket

/-- One standard TM2 constructs every initial, transition and final
postfix stream directly from the public source word. -/
noncomputable def packet
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) WholeTableauPostfixAssembler.Packet
      B PacketBits_countingVerifierCanonicalCompletePacket :=
  VerifierCanonicalGlobalStreamPrograms.packet problem palette
    (VerifierCanonicalTransitionRelationPostfix.sourceStepProgram
      problem palette)

/-- Complete source-paid program for the exact official three-CNF
word of the direct canonical verifier tableau. -/
noncomputable def word
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List Alphabet)
      B SymPlGH.Bridge.alphabetWordBitEncoding :=
  VerifierSuppliedPacketExactThreeCNF.word problem
    (packet problem palette)

/-- The printed official word is exactly the parsimonious exact-width
formula, and that formula counts the original public #P witnesses. -/
theorem word_and_count
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (word problem palette).run source =
        (BooleanExpression.closedCircuit
          (VerifierCanonicalWholeFormulaSemantics.formula
            problem palette source)).2.toThreeCNF.exactify.encode ∧
      problem.count source =
        (BooleanExpression.closedCircuit
          (VerifierCanonicalWholeFormulaSemantics.formula
            problem palette source)).2.toThreeCNF.exactify.count := by
  exact VerifierCanonicalGlobalStreamPrograms.packet_word_and_count
    problem palette
    (VerifierCanonicalTransitionRelationPostfix.sourceStepProgram
      problem palette) source
    (by
      intro step hstep
      exact VerifierCanonicalTransitionRelationPostfix.sourceStepProgram_formula
        problem palette source step)

end SymPlGH.Problem.VerifierCanonicalCompletePacket
