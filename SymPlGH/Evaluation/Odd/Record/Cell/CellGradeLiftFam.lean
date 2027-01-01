module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairGrade
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyPairCross
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSymm
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellRange
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLifts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCrossBridge
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRealizedTr
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLiftPairs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Crux B of the grade code: the realized range and passages of its lift word, carried to the family

See Section 15. The realization of the range `Q = Kᴴ K`
of the lift word of the grade code and of its passages `l_U` through the word of the grade code agree, along the equal
readings of the words of the family and of the cell, with the realized range and passages of the word of the
total-zero lifts of the family at the slots of the cell (`gradeLiftQ_tr`, `gradeLiftU_tr`, and `gradeLiftU_tr'` on the
realization word of the product).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker



without_info_trees
/-- A sandwich `(Kᴴ ▷ W T) c_T (W T ◁ K)` agrees with that at an equal list. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.HomTr.sandwich_list {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    {U A : 𝒞} (W : List Bool → 𝒞) (cab : ∀ T, A ⊗ W T ⟶ W T ⊗ A) {T T' : List Bool} (hT : T = T') (Ka : U ⟶ A)
    (Kb : A ⟶ U) :
    HomTr (congrArg₂ (· ⊗ ·) (rfl : U = U) (congrArg W hT)) (congrArg₂ (· ⊗ ·) (congrArg W hT) (rfl : U = U))
      ((Ka ▷ W T) ≫ cab T ≫ (W T ◁ Kb)) ((Ka ▷ W T') ≫ cab T' ≫ (W T' ◁ Kb)) := by
  subst hT
  exact HomTr.refl _

without_info_trees
/-- Agreement is preserved by replacing the middle factor of the second map by an equal one. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.HomTr.comp_congr_mid {𝒞 : Type*} [Category 𝒞] {X₁ Y₁ X₂ Z₂ W₂ Y₂ : 𝒞}
    {p : X₁ = X₂} {q : Y₁ = Y₂} {f : X₁ ⟶ Y₁} {A : X₂ ⟶ Z₂} {P P' : Z₂ ⟶ W₂} {B : W₂ ⟶ Y₂}
    (h : HomTr p q f (A ≫ P ≫ B)) (e : P = P') : HomTr p q f (A ≫ P' ≫ B) := by
  rw [← e]
  exact h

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
local macro "UA" : term => `(Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList (Y.gradeSortCode Hd))).obj)
without_info_trees
set_option hygiene false in
local macro "TA" : term => `(Y.treeObj (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))))
without_info_trees
set_option hygiene false in
local macro "EA" : term => `((Y.sortProj (Y.gradeSortCode Hd)).hom.hom)
without_info_trees
set_option hygiene false in
local macro "KA" : term => `(Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom)
without_info_trees
set_option hygiene false in
local macro "KhA" : term => `((EDagY).adjoint (Y.gradeLiftInclW Hd ≫ (Y.sortIota (Y.gradeSortCode Hd)).hom))
without_info_trees
set_option hygiene false in
local macro "PA" : term => `(Y.liftCab (Y.liftPairPass (.inr true) (.inr false))
  (WireTree.ofList (Y.sortList (Y.gradeSortCode Hd))))
without_info_trees
set_option hygiene false in
local macro "WG" : term => `((RY).wire (Y.sortList (Y.gradeSortCode Hd)))
without_info_trees
open scoped Notation.FmY_2
without_info_trees
open scoped Notation.ActF_2
without_info_trees
open scoped Notation.c0Y_2
without_info_trees
open scoped Notation.ExtF_2
without_info_trees
open scoped Notation.SidesF_2
without_info_trees
open scoped Notation.FRealF_2
without_info_trees
set_option hygiene false in
local macro "RealF" : term => `(fun k => ((FRealF) k).toReal)
without_info_trees
set_option hygiene false in
local macro "LiftsF" : term =>
  `(fun (x : Lex (Fin (FmY).hR ⊕ Fin (FmY).hL)) =>
  Y.M.famLift Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res
      Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (ActF) (famRangeM Y.M
        Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res
        Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole
        Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw)
    (famCup_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
        Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
    (famCap_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
        Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
    (famSeed_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
        Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
    (famZL_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
        Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw) (famZR_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
      Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res
      Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw) (fam_shore_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
      Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res
      Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw)
    (pairAct_finite Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
        Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots) (c0Y)
    (famHb Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole
        Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
        (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
      Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)) (ofLex x))
without_info_trees
set_option hygiene false in
local macro "LawF" : term => `(famLifts_anchorLaw Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
      Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer)
without_info_trees
set_option hygiene false in
local macro "FamF" : term => `(Detectors.Alpha.liftFamily (D := ExtF) (S := SidesF) (side := ofLex) (RealF)
  (fun k => ((FRealF) k).retract) (LiftsF) (fun k => ((FRealF) k).unit_retract)
  (famLifts_fix Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
      Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y))
  (famHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole
      Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
  Y.keep Y.roots Y.hw (c0Y)) (LawF))
without_info_trees
set_option hygiene false in
local macro "xA1" : term => `((toLex (Sum.inr Y.lastSlotL) : Lex (Fin (FmY).hR ⊕ Fin (FmY).hL)))
without_info_trees
set_option hygiene false in
local macro "xA2" : term => `((toLex (Sum.inl Y.lastSlotR) : Lex (Fin (FmY).hR ⊕ Fin (FmY).hL)))
without_info_trees
set_option hygiene false in
local macro "SLY" : term => `(Y.sortList (Y.gradeSortCode Hd))
without_info_trees
set_option hygiene false in
local macro "TW" : term => `(Detectors.Alpha.pw [true, false, true, false] 2)
without_info_trees
set_option hygiene false in
local macro "KcY" : term => `((Y.cellCodeAlphabet).rincl gradeLiftWord)
without_info_trees
set_option hygiene false in
local macro "hLWY" : term =>
  `(famCellLetter_real Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res
    Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y))
without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)











/-! ### The realizations of the probes and of the total-zero lifts -/







without_info_trees
variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
























without_info_trees
/-- The realization of the lift word in the word of the grade code is the realization of the word of the two
total-zero lifts over the alphabet of the lifts, up to the coherences of the words. -/
theorem gradeLiftK_eq : KA = KcY ≫ eqToHom (congrArg₂ (fun t t' => (ExtCY).wordObj (t ++ t')) (pw_two ((UReal)
    true).toReal.word)
      (pw_two ((UReal) false).toReal.word)) ≫ eqToHom (Y.sortWire_aread (Y.gradeSortCode Hd)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom (Y.sortWire_aread (Y.gradeSortCode Hd)))
    Y.gradeLiftIncl_rincl).trans (Category.assoc _ _ _))

without_info_trees
set_option hygiene false in
local macro "ReC" : term => `(SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O
    (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read))

without_info_trees
set_option hygiene false in
local macro "rWG" : term => `((AlphY).rword (WG).obj)

without_info_trees

end RNatCell

end SymPlGH.Evaluation.Odd.Record
