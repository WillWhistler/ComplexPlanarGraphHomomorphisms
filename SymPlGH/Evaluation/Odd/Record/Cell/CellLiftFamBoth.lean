module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftFam
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLiftPairsGen
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellVacLifts
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacRetract
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftCore
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Crux B of the grade code and of the centre code against the joint family of lifts

See Section 15. For lift data of a code of
the cell whose realization is that of the word of its two lifts up to coherences, the realization of its range and
of its passages through the word of any code agree with the range and the passages of the realized word of the two
lifts of the cell (`liftData_cellRange_tr`, `liftData_cellPass_tr`). The lift data of the grade code (the two
total-zero lifts) and of the centre code (the two vacuum lifts, whose word is the host word of the code) have this
form, and the lifts of the cell are those of the joint family of lifts at the slots of the cell. Hence the forms of
the ranges and the passages against the joint family (`gradeLiftQ_both`, `gradeLiftU_both`, `gradeLiftU_both'`,
`centreLiftQ_both`, `centreLiftU_both`, `centreLiftU_both'`).
-/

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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker



namespace RNatCell


without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.GP_2

without_info_trees
open scoped Notation.GEY_2

without_info_trees
open scoped Notation.CEY_2

without_info_trees
open scoped Notation.LP

without_info_trees
open scoped Notation.UReal

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.FullCY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.passcY

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.FmY

without_info_trees
open scoped Notation.ActF

without_info_trees
open scoped Notation.c0Y

without_info_trees
open scoped Notation.ExtF

without_info_trees
open scoped Notation.SidesF

without_info_trees
open scoped Notation.FRealF

without_info_trees
open scoped Notation.LiftF_3

without_info_trees
open scoped Notation.VacF

without_info_trees
open scoped Notation.BothF_3

without_info_trees
open scoped Notation.FixB

without_info_trees
open scoped Notation.HutB

without_info_trees
open scoped Notation.LawB

without_info_trees
open scoped Notation.FB_3

without_info_trees
open scoped Notation.hLY

without_info_trees
open scoped Notation.hWY

without_info_trees
open scoped Notation.ReC

without_info_trees
open scoped Notation.WC

without_info_trees
open scoped Notation.TC

without_info_trees
open scoped Notation.UC_2

without_info_trees
open scoped Notation.FamC

without_info_trees
open scoped Notation.KcP

without_info_trees
open scoped Notation.ga

without_info_trees
open scoped Notation.gb

without_info_trees
open scoped Notation.za

without_info_trees
open scoped Notation.zb

without_info_trees
open scoped Notation.HutC

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-! ### The realizations of the probes and of the total-zero lifts -/



/-! ### The cell side, for any lift data -/

/-- The range of the realized word of two lifts of the cell is `Kᴴ K` for its realization. -/
theorem cellPairRange_eq (a b : Bool ⊕ Bool) : ((FamC).pairRange a b).hom = BimCat.adj (KcP a b).hom ≫
    (KcP a b).hom := rfl

/-- The passage of the realized word of two lifts of the cell through a word. -/
theorem cellPairPass_eq (a b : Bool ⊕ Bool) (T : List Bool) : ((FamC).pairRealPass a b T).hom =
    (@MonoidalCategoryStruct.whiskerRight _ _ MonoidalCategory.toMonoidalCategoryStruct _ _
      (BimCat.adj (KcP a b).hom) _) ≫ ((ExtCY).cablePassage ((FamC).pairQ a b) T).map.hom ≫
      (@MonoidalCategoryStruct.whiskerLeft _ _ MonoidalCategory.toMonoidalCategoryStruct _ _ _ (KcP a b).hom) := rfl

/-- The cable of the passages of the letters of the word of two lifts of the cell is the cable of their passages. -/
theorem liftCab_pairLetters (a b : Bool ⊕ Bool) (x : WireTree) :
    Y.liftCab (W := Detectors.Alpha.aread (Y.cellCodeAlphabet).obj ((FamC).pairW a b))
      (fun β => (((FamC).pairLetters a b) (.inl β)).map) x = Y.liftCab (Y.liftPairPass a b) x := rfl

/-- The realization of the word of the lifts of a tree of letters of the word of a code is a coherence. -/
theorem liftTree_rincl (c' : Y.CellSortCode) : (Y.cellCodeAlphabet).rincl (liftTreeWord (WireTree.ofList
    (Y.sortList c'))) = eqToHom (((Y.treeObj_eq (WireTree.ofList (Y.sortList c'))).symm.trans
      (Y.sortWire_rword c')).trans (Y.wordObj_rword_eq (WireTree.ofList (Y.sortList c'))).symm) :=
  eqToHom_three _ _ _ (Y.rincl_code_eq (WireTree.ofList (Y.sortList c'))) (Y.rincl_sortWire c')

section LiftData

without_info_trees
variable {c : Y.CellSortCode} (L : Y.CellLiftData c)

/-- The range of the lift word in the word of a code, as a map of bimodules. -/
theorem liftData_Q_hhh : L.Q.hom.hom.hom = BimCat.adj L.K.hom ≫ L.K.hom := rfl

/-- The realization of the range of the lift word is the range carried along the coherence. -/
theorem liftData_Q_realize_tr : HomTr (Y.sortWire_rword c) (Y.sortWire_rword c) L.Q.hom.hom
    ((AlphY).realize L.Q.hom.hom) :=
  Detectors.Alpha.Realized.realize_homTr (AlphY) _ (Y.rincl_sortWire _) (Y.adjoint_rincl_sortWire _) _

/-- The passages of the lift word through a tree of letters, as a map of bimodules. -/
theorem liftData_U_hhh (x : WireTree) : (L.U x).hom.hom.hom = (BimCat.adj L.K.hom ▷ _) ≫
    (Y.liftCab (Y.liftPairPass L.a L.b) x).hom ≫ (_ ◁ L.K.hom) := rfl

/-- The passages of the lift word through a tree of letters, read on the product of the readings. -/
theorem liftData_U_tr (x : WireTree) :
    HomTr (congrArg₂ (· ⊗ ·) (rfl : (ReC) ((UC c : EWY)) = _) (rfl : (ReC) (Y.treeObj x) = (ReC) (Y.treeObj x)))
      (congrArg₂ (· ⊗ ·) (rfl : (ReC) (Y.treeObj x) = (ReC) (Y.treeObj x)) (rfl : (ReC) ((UC c : EWY)) = _))
      ((BimCat.adj L.K.hom ▷ (ReC) (Y.treeObj x)) ≫ (Y.liftCab (Y.liftPairPass L.a L.b) x).hom ≫
        ((ReC) (Y.treeObj x) ◁ L.K.hom))
      ((L.U x).hom.hom.hom : (ReC) ((UC c : EWY)) ⊗ (ReC) (Y.treeObj x) ⟶ (ReC) (Y.treeObj x) ⊗ (ReC) ((UC c : EWY))) :=
  HomTr.of_heq _ _ (heq_of_eq (Y.liftData_U_hhh L x).symm)

/-- **Crux B on the cell side for the range**: the realization of the range of a lift word whose realization is that
of the word of its two lifts, up to coherences, agrees with the range of the realized word of the two lifts. -/
theorem liftData_cellRange_tr
    {Z : EWY} (e₁ : (ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b)) = Z) (e₂ : Z = UC c)
    (hK : L.K = (KcP L.a L.b) ≫ eqToHom e₁ ≫ eqToHom e₂)
    (p : (ReC) ((ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b))) =
      (ReC) ((ExtCY).wordObj (TC c))) :
    HomTr p p ((FamC).pairRange L.a L.b).hom ((AlphY).realize L.Q.hom.hom).hom := by
  have hK' := HomTr.induced (HomTr.of_comp_eqToHom e₁ e₂ hK)
  have hQK := HomTr.comp (HomTr.adj hK') hK'
  exact HomTr.trans' (HomTr.trans' (HomTr.trans' (HomTr.of_eq (Y.cellPairRange_eq L.a L.b)) (HomTr.symm hQK))
    (HomTr.of_eq (Y.liftData_Q_hhh L).symm)) (HomTr.induced (Y.liftData_Q_realize_tr L))

/-- **Crux B on the cell side for the passages**: the realization of the passages of a lift word through the word of
a code `c'`, read through the comparisons of the words, agrees with the passage of the realized word of its two lifts
through the realization word of `c'`, when the realization of the lift word is that of the word of the two lifts up
to coherences. -/
theorem liftData_cellPass_tr
    {Z : EWY} (e₁ : (ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b)) = Z) (e₂ : Z = UC c)
    (hK : L.K = (KcP L.a L.b) ≫ eqToHom e₁ ≫ eqToHom e₂)
    (c' : Y.CellSortCode)
    (p : (ReC) ((ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b))) ⊗ (ReC) ((ExtCY).wordObj (TC c'))
      = (ReC) ((ExtCY).wordObj (TC c)) ⊗ (ReC) ((ExtCY).wordObj (TC c')))
    (q : (ReC) ((ExtCY).wordObj (TC c')) ⊗ (ReC) ((ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b)))
      = (ReC) ((ExtCY).wordObj (TC c')) ⊗ (ReC) ((ExtCY).wordObj (TC c))) :
    HomTr p q ((FamC).pairRealPass L.a L.b (TC c')).hom
      (((ExtCY).appendIso (TC c) (TC c')).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC c).obj (WC c').obj)
          (V := FreeMonoidalCategory.tensor (WC c').obj (WC c).obj)
          (L.U (WireTree.ofList (Y.sortList c'))).hom.hom ≫ ((ExtCY).appendIso (TC c') (TC c)).hom).hom := by
  have hPA := HomTr.cross (Y.treeObj_eq (WireTree.ofList (Y.sortList c'))) _
    (Y.liftCab_eq_word (w := (FamC).pairW L.a L.b) ((FamC).pairLetters L.a L.b) (WireTree.ofList (Y.sortList c')))
    ((FamC).pairLetters_word_eq L.a L.b (liftTreeWord (WireTree.ofList (Y.sortList c'))))
    (Y.liftTree_rincl c') (Detectors.Alpha.Realized.adjoint_of_eqToHom _ (Y.liftTree_rincl c'))
  have hK' := HomTr.induced (HomTr.of_comp_eqToHom e₁ e₂ hK)
  have hPB := HomTr.induced hPA
  have hl := HomTr.sandwich hK' (HomTr.adj hK') hPB
    (congrArg (SymPlGH.Decision.Spaces.Words.real _) ((Y.treeObj_eq (WireTree.ofList (Y.sortList c'))).trans
      (((Y.treeObj_eq (WireTree.ofList (Y.sortList c'))).symm.trans (Y.sortWire_rword c')).trans
        (Y.wordObj_rword_eq (WireTree.ofList (Y.sortList c'))).symm)))
  have hR := HomTr.induced_tensor (Y.sortWire_rword c) (Y.sortWire_rword c')
    (Detectors.Alpha.Realized.realize_tensor_homTr (AlphY) _ (Y.rincl_sortWire c) _ (Y.rincl_sortWire c')
      (L.U (WireTree.ofList (Y.sortList c'))).hom.hom)
  have c1 := HomTr.trans_eq_reading (HomTr.refl ((FamC).pairRealPass L.a L.b (TC c')).hom)
    (Y.cellPairPass_eq L.a L.b (TC c'))
  have c2 := HomTr.trans' (HomTr.trans' c1 (HomTr.sandwich_list
    (fun l => SymPlGH.Decision.Spaces.Words.real _ ((ExtCY).wordObj l))
    (fun l => ((ExtCY).cablePassage ((FamC).pairQ L.a L.b) l).map.hom)
    (Y.rword_eq (WireTree.ofList (Y.sortList c'))).symm (BimCat.adj (KcP L.a L.b).hom) (KcP L.a L.b).hom))
    (HomTr.symm hl)
  have c2' := HomTr.comp_congr_mid c2
    (congrArg InducedCategory.Hom.hom (Y.liftCab_pairLetters L.a L.b (WireTree.ofList (Y.sortList c'))))
  have c3 := HomTr.trans' c2' (Y.liftData_U_tr L (WireTree.ofList (Y.sortList c')))
  exact HomTr.trans' c3 hR

end LiftData

/-- Conjugating by two isomorphisms of words and reading back through them returns the reading of the map. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.iso_conj_hom₂ {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]
    {F : RefFrobenius K} {L : Type} {read : L → BimCat F} {P Q P' Q' : ReadWords.Words read} (i : P ≅ Q)
    (j : P' ≅ Q') (R : P ⟶ P') : i.hom.hom ≫ (i.inv ≫ R ≫ j.hom).hom ≫ j.inv.hom = R.hom :=
  congrArg InducedCategory.Hom.hom (show i.hom ≫ (i.inv ≫ R ≫ j.hom) ≫ j.inv = R by simp)

/-! ### The grade code -/

section Grade


without_info_trees
open scoped Notation.GC

without_info_trees
open scoped Notation.gE₁

without_info_trees
variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

set_option maxHeartbeats 270000 in
/-- **Crux B for the range of the grade code** (for Lemma 15.17): the realization of the range of its lift word
agrees, along the equal readings, with the range of the realized word of the total-zero lifts of the joint family of
lifts at the slots of the cell. -/
theorem gradeLiftQ_both : HomTr ((hWY) (TC (GC))) ((hWY) (TC (GC))) ((FB).pairRange (ga) (gb)).hom
    ((AlphY).realize (Y.gradeLiftData Hd).Q.hom.hom).hom := by
  have a₁ := famCellPairRangeG_tr
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d
    (BothF) (FixB) (HutB) (LawB) (ga) (gb) rfl rfl HEq.rfl HEq.rfl Y.codeLifts
    Y.codeLifts_fix (HutC) Y.codeLifts_anchorLaw (.inr true) (.inr false) rfl rfl HEq.rfl HEq.rfl
  have a₂ := Y.liftData_cellRange_tr (Y.gradeLiftData Hd) (gE₁) (Y.sortWire_aread (GC)) (Y.gradeLiftK_eq Hd) rfl
  exact HomTr.trans' a₁ a₂

set_option maxHeartbeats 290000 in
/-- **Crux B for the passages of the grade code** (for Lemma 15.17): the realization of the passages of its
lift word through the word of any code of the cell, read through the comparisons of the words, agrees along the equal
readings with the passage of the realized word of the total-zero lifts of the joint family at the slots of the cell
through the realization word of that code. -/
theorem gradeLiftU_both (c' : Y.CellSortCode) :
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (GC))) ((hWY) (TC c'))) (congrArg₂ (· ⊗ ·) ((hWY) (TC c')) ((hWY) (TC (GC))))
      ((FB).pairRealPass (ga) (gb) (TC c')).hom
      (((ExtCY).appendIso (TC (GC)) (TC c')).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (GC)).obj (WC c').obj)
          (V := FreeMonoidalCategory.tensor (WC c').obj (WC (GC)).obj)
          ((Y.gradeLiftData Hd).U (WireTree.ofList (Y.sortList c'))).hom.hom ≫
        ((ExtCY).appendIso (TC c') (TC (GC))).hom).hom := by
  have a₁ := famCellPairPassG_tr
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d
    (BothF) (FixB) (HutB) (LawB) (ga) (gb) rfl rfl HEq.rfl HEq.rfl Y.codeLifts
    Y.codeLifts_fix (HutC) Y.codeLifts_anchorLaw (.inr true) (.inr false) rfl rfl HEq.rfl HEq.rfl (TC c')
  have a₂ := Y.liftData_cellPass_tr (Y.gradeLiftData Hd) (gE₁) (Y.sortWire_aread (GC)) (Y.gradeLiftK_eq Hd) c' rfl
    rfl
  exact HomTr.trans' a₁ a₂

set_option maxHeartbeats 180000 in
/-- `gradeLiftU_both` on the realization words of the products of the two words. -/
theorem gradeLiftU_both' (c' : Y.CellSortCode) :
    HomTr ((hWY) (TC (GC) ++ TC c')) ((hWY) (TC c' ++ TC (GC)))
      (((ExtF).appendIso (TC (GC)) (TC c')).hom ≫ (FB).pairRealPass (ga) (gb) (TC c') ≫
        ((ExtF).appendIso (TC c') (TC (GC))).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WC (GC)).obj (WC c').obj)
        (V := FreeMonoidalCategory.tensor (WC c').obj (WC (GC)).obj)
        ((Y.gradeLiftData Hd).U (WireTree.ofList (Y.sortList c'))).hom.hom).hom :=
  HomTr.trans' ((appendHom_hom_tr (ExtF) (ExtCY) (hLY) (TC (GC)) (TC c')).comp ((Y.gradeLiftU_both Hd c').comp
    (appendInv_hom_tr (ExtF) (ExtCY) (hLY) (TC c') (TC (GC))))) (HomTr.of_eq (iso_conj_hom₂ _ _ _))

end Grade

/-! ### The code of the centre -/

section Centre


without_info_trees
open scoped Notation.ZC

without_info_trees
open scoped Notation.LZ

without_info_trees
variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))

set_option linter.unusedVariables false in
set_option maxHeartbeats 180000 in
/-- **The realization of the lift word of the centre code is the realization of the word of the two vacuum lifts of
the cell**, read in the word of the code. -/
theorem centreLiftK_eq
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))) :
    (LZ).K = (KcP (.inl true) (.inl false)) ≫ eqToHom rfl ≫ eqToHom (Y.sortWire_aread (ZC)) := by
  have h₁ : (KcP (.inl true) (.inl false)) ≫ eqToHom (Y.sortWire_aread (ZC)) = (Y.sortIota (ZC)).hom := rfl
  exact (Category.id_comp (Y.sortIota (ZC)).hom).trans (h₁.symm.trans
    (congrArg (fun f => (KcP (.inl true) (.inl false)) ≫ f) (Category.id_comp (eqToHom (Y.sortWire_aread (ZC))))).symm)

set_option maxHeartbeats 340000 in
/-- **Crux B for the range of the centre code** (for Lemma 15.17): the realization of the range
of its lift word agrees, along the equal readings, with the range of the realized word of the vacuum lifts of the
joint family of lifts at the slots of the cell. -/
theorem centreLiftQ_both
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))) :
    HomTr ((hWY) (TC (ZC))) ((hWY) (TC (ZC))) ((FB).pairRange (za) (zb)).hom ((AlphY).realize (LZ).Q.hom.hom).hom := by
  have a₁ := famVacCellPairRange_tr
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d
    (BothF) (FixB) (HutB) (LawB) (za) (zb) rfl rfl HEq.rfl HEq.rfl Y.codeLifts
    Y.codeLifts_fix (HutC) Y.codeLifts_anchorLaw (.inl true) (.inl false) rfl rfl HEq.rfl HEq.rfl
  have a₂ := Y.liftData_cellRange_tr (LZ) rfl (Y.sortWire_aread (ZC)) (Y.centreLiftK_eq Hz hn) rfl
  exact HomTr.trans' a₁ a₂

set_option maxHeartbeats 360000 in
/-- **Crux B for the passages of the centre code** (for Lemma 15.17): the realization of the
passages of its lift word through the word of any code of the cell, read through the comparisons of the words, agrees
along the equal readings with the passage of the realized word of the vacuum lifts of the joint family at the slots
of the cell through the realization word of that code. -/
theorem centreLiftU_both
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))) (c' : Y.CellSortCode) :
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (ZC))) ((hWY) (TC c'))) (congrArg₂ (· ⊗ ·) ((hWY) (TC c')) ((hWY) (TC (ZC))))
      ((FB).pairRealPass (za) (zb) (TC c')).hom
      (((ExtCY).appendIso (TC (ZC)) (TC c')).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (ZC)).obj (WC c').obj)
          (V := FreeMonoidalCategory.tensor (WC c').obj (WC (ZC)).obj)
          ((LZ).U (WireTree.ofList (Y.sortList c'))).hom.hom ≫ ((ExtCY).appendIso (TC c') (TC (ZC))).hom).hom := by
  have a₁ := famVacCellPairPass_tr
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d
    (BothF) (FixB) (HutB) (LawB) (za) (zb) rfl rfl HEq.rfl HEq.rfl Y.codeLifts
    Y.codeLifts_fix (HutC) Y.codeLifts_anchorLaw (.inl true) (.inl false) rfl rfl HEq.rfl HEq.rfl (TC c')
  have a₂ := Y.liftData_cellPass_tr (LZ) rfl (Y.sortWire_aread (ZC)) (Y.centreLiftK_eq Hz hn) c' rfl rfl
  exact HomTr.trans' a₁ a₂

set_option maxHeartbeats 240000 in
/-- `centreLiftU_both` on the realization words of the products of the two words. -/
theorem centreLiftU_both'
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))) (c' : Y.CellSortCode) :
    HomTr ((hWY) (TC (ZC) ++ TC c')) ((hWY) (TC c' ++ TC (ZC)))
      (((ExtF).appendIso (TC (ZC)) (TC c')).hom ≫ (FB).pairRealPass (za) (zb) (TC c') ≫
        ((ExtF).appendIso (TC c') (TC (ZC))).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WC (ZC)).obj (WC c').obj)
        (V := FreeMonoidalCategory.tensor (WC c').obj (WC (ZC)).obj)
        ((LZ).U (WireTree.ofList (Y.sortList c'))).hom.hom).hom :=
  HomTr.trans' ((appendHom_hom_tr (ExtF) (ExtCY) (hLY) (TC (ZC)) (TC c')).comp ((Y.centreLiftU_both Hz hn c').comp
    (appendInv_hom_tr (ExtF) (ExtCY) (hLY) (TC c') (TC (ZC))))) (HomTr.of_eq (iso_conj_hom₂ _ _ _))

end Centre

end RNatCell

end SymPlGH.Evaluation.Odd.Record
