module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.OverlapClosing
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.StepFour
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Statement
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteSplitProof
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TransportProof

/-!
# Theorem 15.22 as programs, closed

Theorem 15.22, with Lemma 12.7.

The terminal structure of Theorem 15.22 is assembled from its parts: the factorization of the
sites (`Structure.siteFactorizationStatement`), the pair claim (`PairWord.pairStatement`), the labelled groups
with the block moduli (`Structure.labelledStatement`), the coordinates (`Structure.coordinateStatement`), the
split of the sites into slots (`Structure.siteSplitStatement`), the transport of the block spinors to the slots
(`Structure.SlotAlg.transportStatement`), the slot coordinates and the pull-back. With Step 1
(`Step1.step1Reduction`) this gives both programs of Theorem 15.22 for all data.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- **The terminal structure of Lemma 15.21–5.** -/
theorem terminalStructure : TerminalStructure :=
  Structure.terminalStructure_of Structure.siteFactorizationStatement PairWord.pairStatement
    Structure.labelledStatement Structure.coordinateStatement
    (Structure.assembly_of (Structure.complexAssembly_of Structure.siteSplitStatement
      Structure.SlotAlg.transportStatement Structure.slotCoordinateStatement) Structure.pullback_statement)

/-- **(Theorem 15.22), parts (a) and (b), as programs for all data.** -/
theorem overlapProgramsExist : OverlapProgramsExist :=
  overlapProgramsExist_of_structure terminalStructure

/-- **Theorem 15.22 as a program for all data.** -/
theorem overlapPartExists : OverlapPartExists :=
  overlapProgramsExist.part

end SymPlGH.Evaluation.Odd.Overlap
