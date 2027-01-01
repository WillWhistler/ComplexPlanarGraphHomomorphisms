module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSymmHost
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableLifts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftFam
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellVacLifts
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBothSymm
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection and the crossing of the uncut host against the vacuum lifts of the family (Lemma 15.17)

Lemma 15.17 (the crossings of the codes on their ranges are the crossings of the lifts), Lemma 15.16 (the
host of the two vacua and its self-passage), Section 15.

The uncut host of the cell is the word of the two one-letter vacuum lifts of the cell, with the identity as
projection. Carried to the word of its realization list, its projection is the range of the realization of the word of
the two lifts (`hostWholeProj_tr`) and its crossing is the realized passage of the word through its own realization
word (`hostWholeCross_tr`). These agree, along the equal readings of the words of the cell and of the family, with the
range and the passage of the word of the vacuum lifts of the family at the slots of the cell in the joint family of
the total-zero and the vacuum lifts (`hostWholeProj_fam`, `hostWholeCross_fam`, `hostWholeCross_famA`), by
`famVacCellPairRange_tr` and `famVacCellPairPass_tr`. A map of the words of the family gives a map of the reading at
the pair agreeing with it (`exists_wire_of_fam`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

without_info_trees
/-- A map followed by a coherence agrees with the map along the coherence. -/
theorem homTr_comp_eqToHom {C : Type*} [Category C] {X Y Z : C} (g : X ⟶ Y) (h : Y = Z) :
    HomTr rfl h.symm (g ≫ eqToHom h) g := by
  subst h
  simp [HomTr]

without_info_trees
/-- The adjoint of a coherence followed by the coherence is the identity. -/
theorem adjoint_comp_self_of_eqToHom {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {X Y : C} {f : X ⟶ Y} (h : X = Y)
    (hf : f = eqToHom h) : d.adjoint f ≫ f = 𝟙 Y := by
  rw [Detectors.Alpha.Realized.adjoint_of_eqToHom h hf, hf]
  simp

namespace RNatCell

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY

without_info_trees
open scoped Notation.EDagY_2

without_info_trees
open scoped Notation.LObjY_2

without_info_trees
open scoped Notation.AlphY_2

without_info_trees
open scoped Notation.RY_2

without_info_trees
open scoped Notation.LiftsY

without_info_trees
open scoped Notation.URealY

without_info_trees
open scoped Notation.FixY

without_info_trees
open scoped Notation.HutY

without_info_trees
open scoped Notation.HostY_3

without_info_trees
open scoped Notation.StrandY

without_info_trees
set_option hygiene false in
local macro "FC" : term =>
  `(Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id) (fun k => ((URealY)
    k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw)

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
open scoped Notation.LiftF_4

without_info_trees
open scoped Notation.VacF_2

without_info_trees
open scoped Notation.BothF_4

without_info_trees
open scoped Notation.FixB_2

without_info_trees
open scoped Notation.HutB_2

without_info_trees
open scoped Notation.LawB_2

without_info_trees
open scoped Notation.FB_4

without_info_trees
open scoped Notation.hLY_2

without_info_trees
open scoped Notation.hWY_2

without_info_trees
open scoped Notation.EDagF

without_info_trees
open scoped Notation.WR

without_info_trees
open scoped Notation.rH_2

without_info_trees
open scoped Notation.PH

without_info_trees
open scoped Notation.XH

without_info_trees
set_option hygiene false in
local macro "KH" : term => `((hostIncl Y (HostY).obj).hom)

without_info_trees
set_option hygiene false in
local macro "KcH" : term => `((AlphY).rincl (HostY).obj)

without_info_trees
open scoped Notation.xa

without_info_trees
open scoped Notation.xb

/-! ### The projection and the crossing of the uncut host as realized maps of the lifts of the cell -/

without_info_trees
/-- The reading of the word of the realization list of the uncut host is its realization word. -/
theorem hostWhole_aread : Detectors.Alpha.aread (AlphY).obj (WR).obj = (ExtCY).wordObj (rH) :=
  (Y.wire_aread _).trans (congrArg (ExtCY).wordObj (Y.rword_wireListWord _).symm)

without_info_trees
/-- **The realization of the word of the realization list of the uncut host is a coherence** (Section 15). -/
theorem rincl_hostWhole : (AlphY).rincl (WR).obj = eqToHom (Y.hostWhole_aread) :=
  rincl_eq_of_wire Y (WR).obj _ (wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _)

without_info_trees
/-- The realization of the word of the realization list of the uncut host is unitary. -/
theorem rincl_hostWhole_unitary : (EDagY).adjoint ((AlphY).rincl (WR).obj) ≫ (AlphY).rincl (WR).obj = 𝟙 _ :=
  adjoint_comp_self_of_eqToHom (EDagY) _ (Y.rincl_hostWhole)

without_info_trees
/-- The inclusion of the uncut host into the word of its realization list is its realization, read on the word. -/
theorem hostWholeIncl_tr : HomTr rfl (Y.wire_aread ((AlphY).rword (HostY).obj)) KH KcH :=
  homTr_comp_eqToHom _ _

without_info_trees
/-- The range of the realized word of the two vacuum lifts of the cell as a map of bimodules. -/
theorem hostWholeRange_eq : ((FC).pairRange true false).hom = BimCat.adj (KcH).hom ≫ (KcH).hom := rfl

without_info_trees
/-- **The carried projection of the uncut host agrees with its realization** along the coherence. -/
theorem hostWholeProj_realize_tr : HomTr (Y.hostWhole_aread) (Y.hostWhole_aread) (PH).hom.hom
    ((AlphY).realize (PH).hom.hom) :=
  Detectors.Alpha.Realized.realize_homTr (AlphY) _ (Y.rincl_hostWhole)
    (Detectors.Alpha.Realized.adjoint_of_eqToHom _ (Y.rincl_hostWhole)) _

without_info_trees
/-- **The realized carried projection of the uncut host is the range of the realized word of the two vacuum lifts of
the cell.** -/
theorem hostWholeProj_tr : HomTr rfl rfl
    ((FC).pairRange true false).hom ((AlphY).realize (PH).hom.hom).hom := by
  have hK := HomTr.induced (Y.hostWholeIncl_tr)
  have e₂ := HomTr.symm (HomTr.comp (HomTr.comp (HomTr.adj hK) (HomTr.id _)) hK)
  exact HomTr.trans' (HomTr.trans' (HomTr.of_eq ((Y.hostWholeRange_eq).trans (congrArg (· ≫ (KcH).hom) (Category.comp_id
      _)).symm)) e₂) (HomTr.induced (Y.hostWholeProj_realize_tr))

without_info_trees
/-- **The host cable of the uncut host through the word of its realization list is the cable of the passages of the
two vacuum lifts** (Lemma 15.16). -/
theorem hostWholeCab_eq : treeHostCab Y (hostLetterPassesWhole Y) (WireTree.ofList ((AlphY).rword (HostY).obj)) =
    DetectorPassage.cablePass (StrandY true) (StrandY false)
      ((RY).evalTree (WireTree.ofList ((AlphY).rword (HostY).obj))).obj :=
  (treeHostCab_eq_lifts Y (hostLetterPassesWhole Y) (Category.id_comp _) (hostLetterPassesWhole_map Y) _).trans
    ((congrArg (· ≫ DetectorPassage.cablePass (StrandY true) (StrandY false)
      ((RY).evalTree (WireTree.ofList ((AlphY).rword (HostY).obj))).obj)
      (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))

without_info_trees
/-- The host cable of the uncut host through the word of its realization list is the passage of the word of the two
vacuum lifts through it. -/
theorem hostWholeCab_hom : (treeHostCab Y (hostLetterPassesWhole Y)
    (WireTree.ofList ((AlphY).rword (HostY).obj))).hom =
      (((FC).pairLetters true false).word (WR).obj).map :=
  (congrArg InducedCategory.Hom.hom (Y.hostWholeCab_eq)).trans ((FC).pairLetters_word_map true false _).symm

without_info_trees
/-- The carried crossing of the uncut host as a map of bimodules. -/
theorem hostWholeCross_hhh : (XH).hom.hom.hom = (BimCat.adj (KH).hom ▷ _) ≫
    (treeHostCab Y (hostLetterPassesWhole Y) (WireTree.ofList ((AlphY).rword (HostY).obj))).hom.hom ≫
      (_ ◁ (KH).hom) := rfl

without_info_trees
/-- The realized passage of the word of the two vacuum lifts of the cell through a word, as a map of bimodules. -/
theorem hostWholePass_eq : ((FC).pairRealPass true false (rH)).hom = (BimCat.adj (KcH).hom ▷ _) ≫
    ((ExtCY).cablePassage ((FC).pairQ true false) (rH)).map.hom ≫ (_ ◁ (KcH).hom) := rfl

without_info_trees
/-- **The realized carried crossing of the uncut host is the realized passage of the word of the two vacuum lifts of
the cell through its realization word.** -/
theorem hostWholeCross_tr :
    HomTr rfl rfl ((FC).pairRealPass true false (rH)).hom
      (((ExtCY).appendIso (rH) (rH)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WR).obj (WR).obj)
          (V := FreeMonoidalCategory.tensor (WR).obj (WR).obj) (XH).hom.hom ≫
        ((ExtCY).appendIso (rH) (rH)).hom).hom := by
  have hPA := HomTr.cross rfl (Y.hostWhole_aread) (Y.hostWholeCab_hom.trans (by simp))
    (((FC).pairLetters_word_eq true false (WR).obj)) (Y.rincl_hostWhole)
    (Detectors.Alpha.Realized.adjoint_of_eqToHom _ (Y.rincl_hostWhole))
  have hK := HomTr.induced (Y.hostWholeIncl_tr)
  have hPB := HomTr.induced hPA
  have hl := HomTr.sandwich hK (HomTr.adj hK) hPB (congrArg (SymPlGH.Decision.Spaces.Words.real _) (Y.hostWhole_aread))
  have hR := HomTr.induced_tensor (Y.hostWhole_aread) (Y.hostWhole_aread)
    (Detectors.Alpha.Realized.realize_tensor_homTr (AlphY) _ (Y.rincl_hostWhole) _ (Y.rincl_hostWhole) (XH).hom.hom)
  have c1 := HomTr.trans' (HomTr.of_eq (Y.hostWholePass_eq)) (HomTr.symm hl)
  have c2 := HomTr.trans_reading_eq c1 (Y.hostWholeCross_hhh)
  exact HomTr.trans' c2 hR

/-! ### The projection and the crossing against the vacuum lifts of the family -/

without_info_trees
set_option maxHeartbeats 250000 in
/-- **The realized carried projection of the uncut host agrees with the range of the realized word of the vacuum
lifts of the family at the slots of the cell**, along the equal readings. -/
theorem hostWholeProj_fam : HomTr ((hWY) (rH)) ((hWY) (rH))
    ((FB).pairRange (xa) (xb) : (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH)).hom
    ((AlphY).realize (PH).hom.hom).hom := by
  kernel_exact HomTr.trans' (famVacCellPairRange_tr Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
      Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
      Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
      Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d (BothF) (FixB)
      (HutB) (LawB) (xa) (xb) rfl rfl HEq.rfl HEq.rfl (LiftsY) (FixY) (HutY) Y.vacLaw true false rfl rfl HEq.rfl
      HEq.rfl) (Y.hostWholeProj_tr)

without_info_trees
set_option maxHeartbeats 300000 in
/-- **The realized carried crossing of the uncut host agrees with the realized passage of the word of the vacuum lifts
of the family at the slots of the cell through its realization word**, along the equal readings. -/
theorem hostWholeCross_fam :
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (rH)) ((hWY) (rH))) (congrArg₂ (· ⊗ ·) ((hWY) (rH)) ((hWY) (rH)))
      ((FB).pairRealPass (xa) (xb) (rH) : (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)).hom
      (((ExtCY).appendIso (rH) (rH)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WR).obj (WR).obj)
          (V := FreeMonoidalCategory.tensor (WR).obj (WR).obj) (XH).hom.hom ≫
        ((ExtCY).appendIso (rH) (rH)).hom).hom := by
  kernel_exact HomTr.trans' (famVacCellPairPass_tr Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
      Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
      Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
      Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (c0Y) Y.d (BothF) (FixB)
      (HutB) (LawB) (xa) (xb) rfl rfl HEq.rfl HEq.rfl (LiftsY) (FixY) (HutY) Y.vacLaw true false rfl rfl HEq.rfl HEq.rfl
      (rH)) (Y.hostWholeCross_tr)

without_info_trees
set_option maxHeartbeats 250000 in
/-- The realized carried crossing of the uncut host on the realization word of the product agrees with the realized
passage of the word of the vacuum lifts of the family, read through the comparisons of the words. -/
theorem hostWholeCross_fam' :
    HomTr ((hWY) (rH ++ rH)) ((hWY) (rH ++ rH))
      (((ExtF).appendIso (rH) (rH)).hom.hom ≫ ((FB).pairRealPass (xa) (xb) (rH) :
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)).hom ≫
        ((ExtF).appendIso (rH) (rH)).inv.hom)
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WR).obj (WR).obj)
        (V := FreeMonoidalCategory.tensor (WR).obj (WR).obj) (XH).hom.hom).hom :=
  HomTr.trans' ((appendHom_hom_tr (ExtF) (ExtCY) (hLY) (rH) (rH)).comp ((Y.hostWholeCross_fam).comp
    (appendInv_hom_tr (ExtF) (ExtCY) (hLY) (rH) (rH)))) (HomTr.of_eq (iso_conj_hom _ _))

/-! ### Maps of the cell with given realizations -/

without_info_trees
set_option maxHeartbeats 1200000 in
/-- **A map of the words of the family gives a map of the reading at the pair agreeing with it**, along the equal
readings, between words whose realizations are unitary. -/
theorem exists_wire_of_fam {V V' : (RY).𝒜}
    (hV : (EDagY).adjoint ((AlphY).rincl V.obj) ≫ (AlphY).rincl V.obj = 𝟙 _)
    (hV' : (EDagY).adjoint ((AlphY).rincl V'.obj) ≫ (AlphY).rincl V'.obj = 𝟙 _)
    (Φ : (ExtF).wordObj ((AlphY).rword V.obj) ⟶ (ExtF).wordObj ((AlphY).rword V'.obj)) :
    ∃ φ : V ⟶ V', HomTr ((hWY) ((AlphY).rword V.obj)) ((hWY) ((AlphY).rword V'.obj)) Φ.hom
      ((AlphY).realize φ.hom.hom).hom := by
  let X : (ExtCY).wordObj ((AlphY).rword V.obj) ⟶ (ExtCY).wordObj ((AlphY).rword V'.obj) :=
    InducedCategory.homMk (eqToHom ((hWY) ((AlphY).rword V.obj)).symm ≫ Φ.hom ≫
      eqToHom ((hWY) ((AlphY).rword V'.obj)))
  refine ⟨ObjectProperty.homMk (InducedCategory.homMk ((AlphY).mapOfRealize X)), ?_⟩
  have e : (AlphY).realize ((AlphY).mapOfRealize X) = X := (AlphY).realize_mapOfRealize X hV hV'
  show HomTr _ _ Φ.hom ((AlphY).realize ((AlphY).mapOfRealize X)).hom
  rw [e]
  exact HomTr.conj _ _ _

without_info_trees
/-- The realization of the product of the word of the realization list of the uncut host with itself is unitary. -/
theorem rincl_hostWhole_tensor_unitary :
    (EDagY).adjoint ((AlphY).rincl ((WR) ⊗ (WR)).obj) ≫ (AlphY).rincl ((WR) ⊗ (WR)).obj = 𝟙 _ := by
  kernel_exact (AlphY).rincl_tensor_unitary (Y.rincl_hostWhole_unitary) (Y.rincl_hostWhole_unitary)

without_info_trees
/-- The comparison of the realization words read backwards is the adjoint of the comparison. -/
theorem hostWholeApp_adj :
    (EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv = ((ExtF).appendIso (rH) (rH)).hom := by
  kernel_exact (ExtF).appendIso_adjoint_inv (rH) (rH)

without_info_trees
set_option maxHeartbeats 400000 in
/-- `hostWholeCross_fam'` with the comparison read backwards as the adjoint of the comparison. -/
theorem hostWholeCross_famA :
    HomTr ((hWY) (rH ++ rH)) ((hWY) (rH ++ rH))
      ((EDagF).adjoint ((ExtF).appendIso (rH) (rH)).inv ≫ ((FB).pairRealPass (xa) (xb) (rH) :
        (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
        ((ExtF).appendIso (rH) (rH)).inv).hom
      ((AlphY).realize (U := FreeMonoidalCategory.tensor (WR).obj (WR).obj)
        (V := FreeMonoidalCategory.tensor (WR).obj (WR).obj) (XH).hom.hom).hom := by
  kernel_exact HomTr.trans' (HomTr.of_eq (congrArg (fun t => (t ≫ ((FB).pairRealPass (xa) (xb) (rH) :
    (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH) ⟶ (ExtF).wordObj (rH) ⊗ (ExtF).wordObj (rH)) ≫
      ((ExtF).appendIso (rH) (rH)).inv).hom) (Y.hostWholeApp_adj))) (Y.hostWholeCross_fam')

end RNatCell

end SymPlGH.Evaluation.Odd.Record
