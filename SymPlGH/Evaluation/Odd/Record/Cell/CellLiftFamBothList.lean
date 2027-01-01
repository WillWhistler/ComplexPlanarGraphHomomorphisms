module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftFamBoth
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Crux B of the grade code and of the centre code with a list of wires as spectator

Lemmas 15.16 and 15.17.

The forms of the passages of the lift words of the grade code and of the centre code against the joint family of
lifts (`gradeLiftU_both`, `centreLiftU_both`) take as spectator the realization word of another code. Their proofs use
only the realization list of the spectator. Here the spectator is any list `l` of wires:

* `wireL_obj`, `wireL_rword`, `rincl_wireL`, `liftTree_rincl_list`: the word of a list of wires, its realization;
* `liftData_cellPass_tr_list`: **the realization of the passages of a lift word through the word of a list of wires
  agrees with the passage of the realized word of its two lifts through the list**;
* `gradeLiftU_both_list`, `centreLiftU_both_list`: the same against the joint family of lifts at the slots of the
  cell, for the grade code and the centre code.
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.GP_2 Notation.GEY_2
  Notation.CEY_2 Notation.LP Notation.UReal

/-! ### The realizations of the probes and of the total-zero lifts -/


open scoped Notation.LObjY Notation.RY Notation.EWY Notation.FullCY Notation.YB Notation.PcY Notation.passcY
  Notation.BBY Notation.FmY Notation.ActF Notation.c0Y Notation.ExtF Notation.SidesF Notation.FRealF Notation.LiftF_3
  Notation.VacF Notation.BothF_3 Notation.FixB Notation.HutB Notation.LawB Notation.FB_3 Notation.hLY Notation.hWY
  Notation.ReC Notation.WC Notation.TC Notation.UC_2 Notation.FamC Notation.KcP Notation.ga Notation.gb Notation.za
  Notation.zb Notation.HutC

/-! ### The cell side, for any lift data -/
open scoped Notation.WL Notation.TL

/-- The word of a list of wires in the reading at the pair is the word of the list over the alphabet. -/
theorem wireL_obj (l : List Bool) : ((RY).wire l).obj = wire (LObjY) l :=
  wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _

/-- The reading of the word of a list of wires is the word of its own realization list. -/
theorem wireL_rword (l : List Bool) : Detectors.Alpha.aread (LObjY) ((RY).wire l).obj =
    (ExtCY).wordObj ((AlphY).rword ((RY).wire l).obj) := by
  rw [wireL_obj]
  exact Record.aread_wire_rword _ _ _ _ _ l

/-- The realization of the word of a list of wires is a coherence isomorphism. -/
theorem rincl_wireL (l : List Bool) : (AlphY).rincl ((RY).wire l).obj = eqToHom (Y.wireL_rword l) :=
  rincl_of_eq_wire Y _ _ (Y.wireL_obj l)

/-- The realization of the word of the lifts of the tree of a list of wires is a coherence. -/
theorem liftTree_rincl_list (l : List Bool) : (Y.cellCodeAlphabet).rincl (liftTreeWord (WireTree.ofList l)) =
    eqToHom (((Y.treeObj_eq (WireTree.ofList l)).symm.trans (Y.wireL_rword l)).trans
      (Y.wordObj_rword_eq (WireTree.ofList l)).symm) :=
  eqToHom_three _ _ _ (Y.rincl_code_eq (WireTree.ofList l)) (Y.rincl_wireL l)

section LiftData

variable {c : Y.CellSortCode} (L : Y.CellLiftData c)

/-- **Crux B on the cell side for the passages through a list of wires**: the realization of the passages of a lift
word through the word of a list `l` of wires, read through the comparisons of the words, agrees with the passage of
the realized word of its two lifts through the realization list of `l`, when the realization of the lift word is
that of the word of the two lifts up to coherences. -/
theorem liftData_cellPass_tr_list
    {Z : EWY} (e₁ : (ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b)) = Z) (e₂ : Z = UC c)
    (hK : L.K = (KcP L.a L.b) ≫ eqToHom e₁ ≫ eqToHom e₂)
    (l : List Bool)
    (p : (ReC) ((ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b))) ⊗ (ReC) ((ExtCY).wordObj (TL l))
      = (ReC) ((ExtCY).wordObj (TC c)) ⊗ (ReC) ((ExtCY).wordObj (TL l)))
    (q : (ReC) ((ExtCY).wordObj (TL l)) ⊗ (ReC) ((ExtCY).wordObj ((Y.cellCodeAlphabet).rword ((FamC).pairW L.a L.b)))
      = (ReC) ((ExtCY).wordObj (TL l)) ⊗ (ReC) ((ExtCY).wordObj (TC c))) :
    HomTr p q ((FamC).pairRealPass L.a L.b (TL l)).hom
      (((ExtCY).appendIso (TC c) (TL l)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC c).obj (WL l).obj)
          (V := FreeMonoidalCategory.tensor (WL l).obj (WC c).obj)
          (L.U (WireTree.ofList l)).hom.hom ≫ ((ExtCY).appendIso (TL l) (TC c)).hom).hom := by
  have hPA := HomTr.cross (Y.treeObj_eq (WireTree.ofList l)) _
    (Y.liftCab_eq_word (w := (FamC).pairW L.a L.b) ((FamC).pairLetters L.a L.b) (WireTree.ofList l))
    ((FamC).pairLetters_word_eq L.a L.b (liftTreeWord (WireTree.ofList l)))
    (Y.liftTree_rincl_list l) (Detectors.Alpha.Realized.adjoint_of_eqToHom _ (Y.liftTree_rincl_list l))
  have hK' := HomTr.induced (HomTr.of_comp_eqToHom e₁ e₂ hK)
  have hPB := HomTr.induced hPA
  have hl := HomTr.sandwich hK' (HomTr.adj hK') hPB
    (congrArg (SymPlGH.Decision.Spaces.Words.real _) ((Y.treeObj_eq (WireTree.ofList l)).trans
      (((Y.treeObj_eq (WireTree.ofList l)).symm.trans (Y.wireL_rword l)).trans
        (Y.wordObj_rword_eq (WireTree.ofList l)).symm)))
  have hR := HomTr.induced_tensor (Y.sortWire_rword c) (Y.wireL_rword l)
    (Detectors.Alpha.Realized.realize_tensor_homTr (AlphY) _ (Y.rincl_sortWire c) _ (Y.rincl_wireL l)
      (L.U (WireTree.ofList l)).hom.hom)
  have c1 := HomTr.trans_eq_reading (HomTr.refl ((FamC).pairRealPass L.a L.b (TL l)).hom)
    (Y.cellPairPass_eq L.a L.b (TL l))
  have c2 := HomTr.trans' (HomTr.trans' c1 (HomTr.sandwich_list
    (fun l => SymPlGH.Decision.Spaces.Words.real _ ((ExtCY).wordObj l))
    (fun l => ((ExtCY).cablePassage ((FamC).pairQ L.a L.b) l).map.hom)
    (Y.rword_eq (WireTree.ofList l)).symm (BimCat.adj (KcP L.a L.b).hom) (KcP L.a L.b).hom))
    (HomTr.symm hl)
  have c2' := HomTr.comp_congr_mid c2
    (congrArg InducedCategory.Hom.hom (Y.liftCab_pairLetters L.a L.b (WireTree.ofList l)))
  have c3 := HomTr.trans' c2' (Y.liftData_U_tr L (WireTree.ofList l))
  exact HomTr.trans' c3 hR

end LiftData

/-! ### The grade code -/

section Grade

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)

open scoped Notation.GC Notation.gE₁

set_option maxHeartbeats 290000 in
/-- **Crux B for the passages of the grade code through a list of wires** (Section 15): the realization
of the passages of its lift word through the word of a list `l` of wires agrees along the equal readings with the
passage of the realized word of the total-zero lifts of the joint family at the slots of the cell through `l`. -/
theorem gradeLiftU_both_list (l : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (GC))) ((hWY) (TL l))) (congrArg₂ (· ⊗ ·) ((hWY) (TL l)) ((hWY) (TC (GC))))
      ((FB).pairRealPass (ga) (gb) (TL l)).hom
      (((ExtCY).appendIso (TC (GC)) (TL l)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (GC)).obj (WL l).obj)
          (V := FreeMonoidalCategory.tensor (WL l).obj (WC (GC)).obj)
          ((Y.gradeLiftData Hd).U (WireTree.ofList (l))).hom.hom ≫
        ((ExtCY).appendIso (TL l) (TC (GC))).hom).hom := by
  have a₁ := famCellPairPassG_tr
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d
    (BothF) (FixB) (HutB) (LawB) (ga) (gb) rfl rfl HEq.rfl HEq.rfl Y.codeLifts
    Y.codeLifts_fix (HutC) Y.codeLifts_anchorLaw (.inr true) (.inr false) rfl rfl HEq.rfl HEq.rfl (TL l)
  have a₂ := Y.liftData_cellPass_tr_list (Y.gradeLiftData Hd) (gE₁) (Y.sortWire_aread (GC)) (Y.gradeLiftK_eq Hd) l rfl
    rfl
  exact HomTr.trans' a₁ a₂

end Grade

/-! ### The code of the centre -/

section Centre

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))

open scoped Notation.ZC Notation.LZ

set_option maxHeartbeats 360000 in
/-- **Crux B for the passages of the centre code through a list of wires** (Lemmas 15.16 and 15.17): the
realization of the passages of its lift word through the word of a list `l` of wires agrees along the equal readings
with the passage of the realized word of the vacuum lifts of the joint family at the slots of the cell through
`l`. -/
theorem centreLiftU_both_list
    (hn : ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false)))) (l : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (ZC))) ((hWY) (TL l))) (congrArg₂ (· ⊗ ·) ((hWY) (TL l)) ((hWY) (TC (ZC))))
      ((FB).pairRealPass (za) (zb) (TL l)).hom
      (((ExtCY).appendIso (TC (ZC)) (TL l)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (ZC)).obj (WL l).obj)
          (V := FreeMonoidalCategory.tensor (WL l).obj (WC (ZC)).obj)
          ((LZ).U (WireTree.ofList (l))).hom.hom ≫ ((ExtCY).appendIso (TL l) (TC (ZC))).hom).hom := by
  have a₁ := famVacCellPairPass_tr
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d
    (BothF) (FixB) (HutB) (LawB) (za) (zb) rfl rfl HEq.rfl HEq.rfl Y.codeLifts
    Y.codeLifts_fix (HutC) Y.codeLifts_anchorLaw (.inl true) (.inl false) rfl rfl HEq.rfl HEq.rfl (TL l)
  have a₂ := Y.liftData_cellPass_tr_list (LZ) rfl (Y.sortWire_aread (ZC)) (Y.centreLiftK_eq Hz hn) l rfl rfl
  exact HomTr.trans' a₁ a₂

end Centre

end RNatCell

end SymPlGH.Evaluation.Odd.Record
