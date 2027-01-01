module


public import SymPlGH.Paper.Section15CutsTestStrandCellCable
public import SymPlGH.Paper.Section15CutsTestStrandCell
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# Section 15.12, clause (T0) at the cell: the record strand of a test through the words of the wire

The test of a side `b` at the cell is the realization of the total-zero pair `P_DD` on the square of the probe, and
its passage through a letter of the wire is the realization of the cut power passage (`testWirePass`). The cable of
these passages through the record word of a list of letters of the wire is the realization of the cell cable of the
cut power passages (`RNatCell.letterCable_testCab`, from `letterCable_cutCab`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.cwW

without_info_trees
open scoped Notation.srcI

without_info_trees
open scoped Notation.tgtI

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The cell cable of the test of a side through a tree of letters**: the cut power passages of the square of the
probe, cabled. -/
abbrev testCab (b : Bool) (x : WireTree) :=
  cutCab Y (Y.twoLetterPartHom b) (Y.testPassMap b) x

/-- **The record strand of the test of a side through the record word of a list of letters of the wire is the
realization of the cell cable of the test** (clause (T0), Lemma 15.17). -/
theorem letterCable_testCab (b : Bool)
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ [c]) ([c] ++ cellWord Y N R' X E (Y.twoLetterWord b)))
    (hpass : ∀ c, pass (cw c) = Y.testWirePass N R' X E hK hO b c) (l : List Bool) :
    RecordDatum.letterCable (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) pass
        (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (Y.testCab b (WireTree.ofList l))
        (cutCab_actual Y (Y.twoLetterPartHom b) (Y.twoLetterPartHom_actual b) (Y.testPassMap b)
          (Y.testPassMap_actual b) l)
        (jSrc Y N R' X E (Y.twoLetterWord b) (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (Y.twoLetterWord b)) :=
  letterCable_cutCab Y N R' X E hK hO (Y.twoLetterPartHom b) (Y.twoLetterPartHom_actual b) (Y.testPassMap b)
    (Y.testPassMap_actual b) pass hpass l

end RNatCell

end SymPlGH.Evaluation.Odd.Record
