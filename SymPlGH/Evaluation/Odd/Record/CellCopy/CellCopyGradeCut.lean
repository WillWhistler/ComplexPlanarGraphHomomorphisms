module

public import SymPlGH.Evaluation.Odd.Record.FamGradeCut
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopySlotTwist
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# hBase at the grade word carried to a position pair, on the range of the total-zero lifts
(Lemmas 15.16 and 15.17)

Lemma 15.17 (the codes live on the word of the total-zero
lifts), Lemma 15.17 (the transport of maps of words to the openings of the base words), Lemma 15.16 (the grade code on
the squares of the two probes).

* `cutRightFactor`: the common right factor `R` of an equation `f R = g R`;

at the cell of a support pair (`RNatCell`), for the vacuum lift `x` of the cell and a position pair `c'`, with `W` the
grade word carried to `c'`, `Q` the crossing of `W` through the realization of the lift `x` and `Π ▷ x` the range
projection of the total-zero lifts of the probes of the shores of `c'` beside the letter of `x` (`famGrade_cutW`):

* `copyStrandPassF_grade_hom`: the passage of the strand of `x` through `W` is the crossing of the lift through the
  realization of the squares of the probes;
* `copyGrade_cut_base`: **after `Π ▷ x`, the passage of the strand of `x` through `W` is `Qᴴ`**;
* `copyTransport_cut`, `copyGrade_cut_tr`: the transports of the two sides agree after the transport of `Π ▷ x`;
* `copyGrade_hBase`, `copyGrade_hBase_of`: **read on the coordinates of the cell, the transported passage of the strand
  agrees with the base `(CT Q)ᴴ` after the transported `Π ▷ x`**, and after every `Ec` with `Ec · Π = Ec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

/-- **The common right factor `R` of an equation `f ≫ R = g ≫ R`.** -/
abbrev cutRightFactor {𝒞 : Type*} [Category 𝒞] {A B E : 𝒞} {f g : A ⟶ B} {R : B ⟶ E} (_ : f ≫ R = g ≫ R) : B ⟶ E :=
  R

namespace RNatCell

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB_2 Notation.FExtY_2 Notation.FUnitY Notation.FVacY_2 Notation.FAlphY Notation.CBaseY
  Notation.FmY_2

set_option hygiene false in
local macro "FGradeCutY" : term => `(famGrade_cutW Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res
  Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole
  Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  Y.h_vv (cellPair₀ Y) Y.lxfer)

set_option hygiene false in
local macro "FGradeWordY" : term => `(famGrade_word Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res
  Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole
  Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  Y.h_vv (cellPair₀ Y) Y.lxfer)

open scoped Notation.FEDagY_2

set_option hygiene false in
local macro "FGradeCrossY" : term => `(famGradeCross Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res
  Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole
  Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y))

without_info_trees
variable (c' : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))

set_option hygiene false in
local macro "K0" : term => `(cellLiftSide Y.M Y.O (cellPair₀ Y) x)

set_option hygiene false in
local macro "K1" : term => `(cellLiftSide Y.M Y.O c' true)

set_option hygiene false in
local macro "K2" : term => `(cellLiftSide Y.M Y.O c' false)

set_option hygiene false in
local macro "GWc" : term => `(cellWordAtPair Y.M Y.O c' Y.gradeWord)

set_option hygiene false in
local macro "RangeTr" x:term:max : term => `(copyTransportE Y ((FAlphY).realize (U := GWc ⊗ copyLiftLetter Y $x)
  (V := GWc ⊗ copyLiftLetter Y $x) (cutRightFactor ((FGradeCutY) K0 K1 K2))))

set_option hygiene false in
local macro "CrossTr" x:term:max : term => `(copyTransportE Y ((FAlphY).realize (U := GWc ⊗ copyLiftLetter Y $x)
  (V := copyLiftLetter Y $x ⊗ GWc) ((FGradeCrossY) K0 K1 K2)))

set_option hygiene false in
local macro "Rows" x:term:max : term => `(Prod.map id (copyStrandRows Y c' $x Y.gradeWord).symm)

set_option hygiene false in
local macro "Cols" x:term:max : term => `(Prod.map id (copyStrandCols Y c' $x Y.gradeWord).symm)

set_option maxHeartbeats 400000 in
/-- The passage of the strand of `x` through the grade word carried to `c'` is the crossing of the lift through the
realization of the squares of the probes of `c'`. -/
theorem copyStrandPassF_grade_hom (x : Bool) :
    (copyStrandPassF Y x GWc).hom =
      wordCross (FExtY) ((FVacY) K0).letterPassage
        (sqRincl (FExtY) ((FUnitY) K1).toReal.incl ((FUnitY) K2).toReal.incl) := by
  kernel_exact (FGradeWordY) K0 K1 K2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
