module

public import SymPlGH.Decision.Run.SheetStage
public import SymPlGH.Decision.Run.SpecModuli
public import SymPlGH.Decision.Run.LiftStage
public import SymPlGH.Structure.Rectangular.RankTest
public import SymPlGH.Structure.Rectangular.ProfileNecessity
public import SymPlGH.Structure.Sheet.ForwardTheorem
public import SymPlGH.Structure.Sheet.ReverseSorted
public import SymPlGH.Structure.Cross.OrdinaryTranslation

/-!
# The block algorithm

Section 40, the three stages, as a computed run: specialization with the
rational moduli of the entries (Lemma 18.4), class tests and integer lift (Section 20), and the search for a
labelling,
composed by `Stage.blockAlgorithmOfStages`, at the proved rank test, profile necessity,
Grid theorem and both zero-sheet transfers.

Every output of the block algorithm, on any input code, passes the
admissibility test `sheetCodeAdmissible` (`blockAlgorithm_admissible`), and
so denotes a sheet (`blockAlgorithm_out`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Assembly

/-- **The block algorithm.** -/
noncomputable def blockAlgorithm : BlockAlgorithm :=
  Stage.blockAlgorithmOfStages specializeStageM
    (liftStage rectangularRank SymPlGH.Structure.Rectangular.profileNecessity)
    (sheetStage gridStructure zeroSheetForward zeroSheetReverse)

/-- Every output of the block algorithm is admissible. -/
theorem blockAlgorithm_admissible :
    ∀ b c, blockAlgorithm.run b = some c → sheetCodeAdmissible c = true := by
  intro b c h
  change (specializeStageM.run b).bind (fun x =>
    ((liftStage rectangularRank SymPlGH.Structure.Rectangular.profileNecessity).run x).bind
      (sheetStage gridStructure zeroSheetForward zeroSheetReverse).run) = some c at h
  obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.1 hx
  exact sheetStage_admissible _ _ _ y c hy

end SymPlGH.Decision.Run
