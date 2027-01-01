module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftBoth
public import SymPlGH.Evaluation.Odd.Record.FamBothPairTwist
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistKL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistKR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacTwistR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBothSymm
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossings of the lift words of the grade and centre codes of the cell (Section 15)

Lemmas 13.27, 15.16 and 15.17.

The grade code realizes the word of the two total-zero lifts of the family at the slots of the cell, the centre code
the word of the two vacuum lifts. Given the agreement of the range of the lift word of each code and of its passages
with the realized range and passages of its pair of lifts in the detector family of all the lifts (`FB`, the
hypotheses `hQ`, `hl`, `hls`), the slot action on the lifts of the family (`famLiftTwistKL/KR`,
`famVacLiftTwistL/R`)
carries them to the image lifts (`famBothRange_twistZ/V`, `famBothPass_twistZ/V`), these give the slot conjugates at
the cell (`slotConj_of_fam`), and the symmetry of the crossings of all the lifts (`famBothLifts_symm`,
`DetectorFamily.pairRealPass_symm`) gives the double crossing of the lift words of every pair of these two codes
(`pairLiftCore_gradeGrade`, `pairLiftCore_gradeCentre`, `pairLiftCore_centreGrade`, `pairLiftCore_centreCentre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

without_info_trees
open scoped Notation.ExtCY
without_info_trees
open scoped Notation.EDagY_2
without_info_trees
open scoped Notation.EActY_2
without_info_trees
open scoped Notation.AlphY_2
without_info_trees
open scoped Notation.RngY_2
without_info_trees
open scoped Notation.GP
without_info_trees
open scoped Notation.GEY
without_info_trees
open scoped Notation.CEY
without_info_trees
set_option hygiene false in
local macro "LP " k:term:max b:term:max : term => `((((ExtCY).side $k).letterPassage $b))
without_info_trees
open scoped Notation.UReal_2
without_info_trees
open scoped Notation.LObjY_2
without_info_trees
open scoped Notation.RY_2
without_info_trees
open scoped Notation.EWY_2
without_info_trees
open scoped Notation.FullCY_2
without_info_trees
open scoped Notation.YB_2
without_info_trees
open scoped Notation.PcY_2
without_info_trees
open scoped Notation.passcY_3
without_info_trees
open scoped Notation.BBY_2
without_info_trees
set_option hygiene false in
local macro "UC" c:term:max : term => `(Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList $c)).obj)
without_info_trees
set_option hygiene false in
local macro "WC" c:term:max : term => `((RY).wire (Y.sortList $c))
without_info_trees
open scoped Notation.FmY_2
without_info_trees
open scoped Notation.c0Y_2
without_info_trees
open scoped Notation.ExtF_2
without_info_trees
open scoped Notation.hLY_2
without_info_trees
open scoped Notation.hWY_2
without_info_trees
set_option hygiene false in
local macro "TC" c:term:max : term => `((AlphY).rword (WC $c).obj)
without_info_trees
open scoped Notation.uLY_2
without_info_trees
open scoped Notation.WTF_2
without_info_trees
open scoped Notation.ActF_2
without_info_trees
open scoped Notation.SidesF_2
without_info_trees
open scoped Notation.FRealF_2
without_info_trees
open scoped Notation.LiftF_2
without_info_trees
open scoped Notation.VacF_2
without_info_trees
open scoped Notation.BothF_2
without_info_trees
open scoped Notation.FB_2
without_info_trees
open scoped Notation.symmB
without_info_trees
open scoped Notation.GC_2
without_info_trees
open scoped Notation.ZC_2
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)











/-! ### The realizations of the probes and of the total-zero lifts -/














/-! ### The images of the slots of the cell -/

section Images

without_info_trees
variable (g : SlotPerm (S.outer.slotCount Y.O.sort))

without_info_trees
/-- The image of a slot of a sort under a slot permutation has the same sort. -/
theorem slotPerm_slotAt_sort' (b : Bool) (j : Fin (Y.M.outerFamily.slotCount Y.O.sort b)) :
    Y.O.sort (slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort b j)) = b :=
  (sort_slotPerm Y.O.sort g _).trans (Y.M.outerFamily.sort_slotAt b j)

without_info_trees
/-- **The index of the image of a slot under a slot permutation** among the slots of its sort. -/
def cellSlotImage (b : Bool) (j : Fin (Y.M.outerFamily.slotCount Y.O.sort b)) :
    Fin (Y.M.outerFamily.slotCount Y.O.sort b) :=
  Classical.choose (exists_slotAt_eq Y.M.outerFamily Y.O.sort _ (Y.slotPerm_slotAt_sort' g b j))

without_info_trees
/-- The slot at the slot image of `j` is the slot permutation by `g` of the slot at `j`. -/
theorem cellSlotImage_spec (b : Bool) (j : Fin (Y.M.outerFamily.slotCount Y.O.sort b)) :
    Y.M.outerFamily.slotAt Y.O.sort b (Y.cellSlotImage g b j) =
      slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort b j) :=
  Classical.choose_spec (exists_slotAt_eq Y.M.outerFamily Y.O.sort _ (Y.slotPerm_slotAt_sort' g b j))

end Images

without_info_trees
open scoped Notation.lI
without_info_trees
open scoped Notation.rI
without_info_trees
open scoped Notation.hlI
without_info_trees
open scoped Notation.hrI
without_info_trees
open scoped Notation.TZR
without_info_trees
open scoped Notation.TZL
without_info_trees
open scoped Notation.TVR
without_info_trees
open scoped Notation.TVL


end RNatCell

end SymPlGH.Evaluation.Odd.Record
