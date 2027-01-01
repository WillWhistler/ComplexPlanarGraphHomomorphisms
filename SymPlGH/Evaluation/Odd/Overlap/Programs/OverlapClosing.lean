module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessFinal
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Reduction
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TerminalEvaluation
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteFactorizationProof
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblyDesign
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Pullback
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotCoordinates
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Statement
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.InputsOne
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.Reduction
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineBasis

/-!
# Theorem 15.22 as programs from the structure of the terminal case

See Section 15.

* `overlapProgramsExist_of_structure`: Theorem 15.22 as programs from the structure of the terminal case
  (`TerminalStructure`), with Step 1 (`Step1.step1Reduction`), the resolution steps
  (`Resolved.exists_witness`) and the computation of the terminal case (`terminalCase_of_structure`).
* `overlapProgramsExist_of_inputs`: the same from the four inputs of the structure: the remaining
  inputs of the pair claim on every block word (`PairWord.PairRestStatement`), the block moduli of the
  labelled factors (`LabelledProd.BlockModulusStatement`), the split of every site into slots
  (`Structure.SiteSplitStatement`) and the transport of the block spinors to the slots
  (`Structure.TransportStatement`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- **(Theorem 15.22) as programs from the structure of the terminal case.** -/
theorem overlapProgramsExist_of_structure (hs : TerminalStructure) : OverlapProgramsExist :=
  overlapProgramsExist_of_steps1 Step1.step1Reduction (terminalCase_of_structure hs)

end SymPlGH.Evaluation.Odd.Overlap
