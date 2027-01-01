module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftGradeCentre
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The double crossing of the lift words of the grade code and the centre code (Section 15)

`pairLiftCore_gradeCentre`, from the agreement of the ranges and passages of the two lift
words with those of their lifts in the detector family of all the lifts (see `CellPairLiftGradeCentre`).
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
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)











/-! ### The realizations of the probes and of the total-zero lifts -/


















without_info_trees
set_option maxHeartbeats 1370000 in
set_option linter.unusedVariables false in
/-- **The double crossing of the lift words of the grade code and the centre code** (for Lemma 15.17),
from the agreement of their ranges and passages with those of their lifts in the family. -/
theorem pairLiftCore_gradeCentre (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (Lt : Y.CellLiftData (GC))
    (Ls : Y.CellLiftData (ZC))
    (hQt : HomTr ((hWY) (TC (GC))) ((hWY) (TC (GC))) ((FB).pairRange (.inl (.inr Y.lastSlotL)) (.inl (.inl
      Y.lastSlotR))).hom
      ((AlphY).realize Lt.Q.hom.hom).hom)
    (hlt : HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (GC))) ((hWY) (TC (ZC))))
      (congrArg₂ (· ⊗ ·) ((hWY) (TC (ZC))) ((hWY) (TC (GC)))) ((FB).pairRealPass (.inl (.inr Y.lastSlotL)) (.inl
        (.inl Y.lastSlotR)) (TC (ZC))).hom
      (((ExtCY).appendIso (TC (GC)) (TC (ZC))).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (GC)).obj (WC (ZC)).obj)
          (V := FreeMonoidalCategory.tensor (WC (ZC)).obj (WC (GC)).obj)
          (Lt.U (WireTree.ofList (Y.sortList (ZC)))).hom.hom ≫ ((ExtCY).appendIso (TC (ZC)) (TC (GC))).hom).hom)
    (hQs : HomTr ((hWY) (TC (ZC))) ((hWY) (TC (ZC))) ((FB).pairRange (.inr (.inr Y.lastSlotL)) (.inr (.inl
      Y.lastSlotR))).hom
      ((AlphY).realize Ls.Q.hom.hom).hom)
    (hls : HomTr ((hWY) (TC (ZC) ++ TC (GC))) ((hWY) (TC (GC) ++ TC (ZC)))
      (((ExtF).appendIso (TC (ZC)) (TC (GC))).hom ≫ (FB).pairRealPass (.inr (.inr Y.lastSlotL)) (.inr (.inl
        Y.lastSlotR)) (TC (GC)) ≫
        ((ExtF).appendIso (TC (GC)) (TC (ZC))).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WC (ZC)).obj (WC (GC)).obj)
        (V := FreeMonoidalCategory.tensor (WC (GC)).obj (WC (ZC)).obj)
        (Ls.U (WireTree.ofList (Y.sortList (GC)))).hom.hom).hom) :
    Y.PairLiftCore Lt Ls :=
  Y.pairLiftCore_of_fam Lt Ls _ hQt _ hlt fun g =>
    (Y.slotConj_of_fam g Ls _ ((FB).pairRange (.inr (.inr (lI))) (.inr (.inl (rI)))) _ ((FB).pairRealPass (.inr (.inr
      (lI))) (.inr (.inl (rI))) (TC (GC))) hQs hls
      (famBothRange_twistV Y.M Y.xfer Y.d Y.O
          (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL (lI) Y.lastSlotR (rI) (TVR)
      (TVL))
      (famBothPass_twistV Y.M Y.xfer Y.d Y.O
          (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL (lI) Y.lastSlotR (rI) (TVR)
      (TVL)
        (TC (GC)))).elim fun Qg h => h.elim fun lg h' =>
      ⟨Qg, lg, _, _, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2,
        by kernel_exact
          (FB).pairRealPass_symm (fun x y => (symmB) x y) (.inl (.inr Y.lastSlotL)) (.inl (.inl Y.lastSlotR)) (.inr
          (.inr (lI))) (.inr (.inl (rI)))⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
