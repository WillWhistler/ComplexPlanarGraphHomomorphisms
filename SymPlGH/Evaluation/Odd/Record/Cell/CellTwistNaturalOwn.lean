module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistTheta
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockWordNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassBaseNat

/-!
# The realized native twist is natural at the cell's own codes (Section 15)

Section 15.

The native twist of the two vacua of the host is the passage of the vacuum `false` through the word of the vacuum
`true`, which is the passage of the strand of its lift; the anchors of its unscaled units carry their slot conjugates
(`conjLift_strandPass_block`). At codes that are the codes of the cell the realizations of the codes are bridged, so the
realized native twist is natural for the passages of the extra words (`RNatCell.cellNatural_twist_own`), and its
realization is an opened bimodule map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
    (openedNewCodes (cellCodes Y Lc) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

include hLc in
set_option maxHeartbeats 400000 in
/-- **The realized native twist is natural at the cell's own codes** (Section 15): B2 at the passage of the strand of
the vacuum `false` through the word of the vacuum `true`, with the bridges of the codes of the cell. -/
theorem cellNatural_twist_own :
    CellNatural Y (openedNewCodes (cellCodes Y Lc) L) R' X E (cellTwistMap Y) := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  exact Y.cellNatural_diag_conjLift hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E
    (codeBridge_cellSorts Y Hg Hz comp hp hB) (cellTwistMap_actual Y)
    (conjLift_vacPass Y false (blockWord Y true) (conjLift_strandPass_block Y false true))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
