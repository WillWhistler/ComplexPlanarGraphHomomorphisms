module

public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyFamTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftBothList
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftGradeCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjVector
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugate of the transported passages of the lift word of the grade or centre code, in the chart of all
the shores Lemmas 15.17 and 13.27

Lemma 15.17 (the crossings of the codes on their ranges are the crossings of the lifts),
Lemma 15.17
(the transported `X^c`), Lemma 13.27 (`α_g` moving factor `i` to `g_s(i)`; the cables intertwine it).

At the cell of a support pair (`RNatCell`), for lift data `L` of a code and a slot permutation `g`:

* `cellTransport_twCarried_U`: a map of words carried by the twisted unitaries from the passage `L.U x` has as cell
  transport the `α_g`-conjugate of the transport of `L.U x`;
* `stepOne_vac`, `stepOne_grade`: **for the centre (grade) code whose range and passages through a list of wires agree
  with those of the vacuum (total-zero) lifts of the joint family at the slots of the cell, the `α_g`-conjugate of the
  transported passage through the list is the transport, in the chart of all the shores, of the passage of the realized
  word of the lifts of the family at the image slots `lj`, `rj`**, read on the coordinates of the cell.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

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
open scoped Notation.LObjY

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.passcY

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.UC

without_info_trees
open scoped Notation.WC

without_info_trees
open scoped Notation.FmY

without_info_trees
open scoped Notation.c0Y

without_info_trees
open scoped Notation.ExtF

without_info_trees
open scoped Notation.hLY

without_info_trees
open scoped Notation.hWY

without_info_trees
open scoped Notation.TC

without_info_trees
open scoped Notation.uLY

without_info_trees
open scoped Notation.WTF

without_info_trees
open scoped Notation.ActF

without_info_trees
open scoped Notation.SidesF

without_info_trees
open scoped Notation.FRealF

without_info_trees
open scoped Notation.LiftF

without_info_trees
open scoped Notation.VacF

without_info_trees
open scoped Notation.BothF

without_info_trees
open scoped Notation.FB

without_info_trees
open scoped Notation.GC

without_info_trees
open scoped Notation.ZC









without_info_trees
open scoped Notation.WL

without_info_trees
open scoped Notation.TL

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CTY


without_info_trees
open scoped Notation.TZR'
without_info_trees
open scoped Notation.TZL'
without_info_trees
open scoped Notation.TVR'
without_info_trees
open scoped Notation.TVL'

without_info_trees
/-- **A map of words carried by the twisted unitaries from the passage of the lift word of a code through a tree has
as cell transport the slot conjugate of the transport of the passage** (Lemma 13.27): the passage is actual. -/
theorem cellTransport_twCarried_U (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode}
    (L : Y.CellLiftData cs) (x : WireTree) {lg : (WC cs) ⊗ (RY).evalTree x ⟶ (RY).evalTree x ⊗ (WC cs)}
    (h : Y.TwCarried g (L.U x).hom.hom lg.hom.hom) :
    (CTY) lg.hom = kronConj (Y.O.res.α g) ((CTY) (L.U x).hom) := by
  have a := (Y.openedTr_of_act (L.U_act x)).1
  have b := Y.openedTr_twist_words g a h
  exact (cellTransport_of_openedTr Y b).trans (congrArg (kronConj (Y.O.res.α g)) (cellTransport_of_openedTr Y a).symm)

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The slot conjugate of the transported passages of the lift word of a code** (Lemmas 15.17 and 13.27): when
the range of the lift word and its passages through a list of wires agree with maps `P`, `l` of the words of the joint
family, and the twisted unitaries carry `P`, `l` to `P'`, `l'`, the `α_g`-conjugate of the transported passage is the
transport of `l'`, read on the coordinates of the cell. -/
theorem stepOne_of_fam (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode} (L : Y.CellLiftData cs)
    (ws : List Bool) (P P' : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
    (l l' : (ExtF).wordObj (TC cs) ⊗ (ExtF).wordObj (TL ws) ⟶ (ExtF).wordObj (TL ws) ⊗ (ExtF).wordObj (TC cs))
    (hP : HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P.hom ((AlphY).realize L.Q.hom.hom).hom)
    (hl : HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC cs)) ((hWY) (TL ws)))
      (congrArg₂ (· ⊗ ·) ((hWY) (TL ws)) ((hWY) (TC cs))) l.hom
      (((ExtCY).appendIso (TC cs) (TL ws)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC cs).obj (WL ws).obj)
          (V := FreeMonoidalCategory.tensor (WL ws).obj (WC cs).obj)
          (L.U (WireTree.ofList ws)).hom.hom ≫ ((ExtCY).appendIso (TL ws) (TC cs)).hom).hom)
    (tP : (WTF (TC cs)).U * BimCat.mat P.hom = BimCat.mat P'.hom * (WTF (TC cs)).U)
    (tl : ((WTF (TL ws)).tensor (WTF (TC cs))).U * BimCat.mat l.hom =
      BimCat.mat l'.hom * ((WTF (TC cs)).tensor (WTF (TL ws))).U) :
    kronConj (Y.O.res.α g) ((CTY) (L.U (WireTree.ofList ws)).hom) =
      (copyTransportE Y (((ExtF).appendIso (TC cs) (TL ws)).hom ≫ l' ≫
          ((ExtF).appendIso (TL ws) (TC cs)).inv)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL ws ++ TC cs)))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC cs ++ TL ws))) :=
  (Y.slotConj_of_fam_list g ws L P P' l l' hP
    (append_conj_homTr (ExtF) (ExtCY) (hLY) (TC cs) (TL ws) (TL ws) (TC cs) hl) tP tl).elim
    fun _ h => h.elim fun lg h => h.elim fun _ h => h.elim fun hc h => h.elim fun _ htr =>
      (Y.cellTransport_twCarried_U g L (WireTree.ofList ws) hc).symm.trans
        (Y.cellTransport_of_famTr_tensor lg.hom _ htr)

without_info_trees
/-- The twisted unitaries carry the range of the realized word of the vacuum lifts at the slots of the cell to that
at the image slots. -/
theorem stepOne_vac_tP (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (lj : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (rj : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hlj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false lj)
    (hrj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true rj) :
    type_of% (famBothRange_twistV Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TVR')
    (TVL')) :=
  famBothRange_twistV Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TVR')
    (TVL')

without_info_trees
/-- The twisted unitaries carry the realized passage of the word of the vacuum lifts at the slots of the cell to
that at the image slots. -/
theorem stepOne_vac_tl (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (lj : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (rj : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hlj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false lj)
    (hrj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true rj) (ws : List Bool) :
    type_of% (famBothPass_twistV Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TVR')
    (TVL') (TL ws)) :=
  famBothPass_twistV Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TVR')
    (TVL') (TL ws)

without_info_trees
/-- The twisted unitaries carry the range of the realized word of the total-zero lifts at the slots of the cell to that
at the image slots. -/
theorem stepOne_grade_tP (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (lj : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (rj : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hlj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false lj)
    (hrj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true rj) :
    type_of% (famBothRange_twistZ Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TZR')
    (TZL')) :=
  famBothRange_twistZ Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TZR')
    (TZL')

without_info_trees
/-- The twisted unitaries carry the realized passage of the word of the total-zero lifts at the slots of the cell to
that at the image slots. -/
theorem stepOne_grade_tl (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (lj : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (rj : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hlj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false lj)
    (hrj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true rj) (ws : List Bool) :
    type_of% (famBothPass_twistZ Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TZR')
    (TZL') (TL ws)) :=
  famBothPass_twistZ Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer g Y.lastSlotL lj Y.lastSlotR rj (TZR')
    (TZL') (TL ws)

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The slot conjugate of the transported passages of the lift word of the centre code** (Lemmas 15.17 and 13.27):
when the range of the lift word and its passages through a list of wires agree with those of the realized word of the
vacuum lifts of the joint family at the slots of the cell, the `α_g`-conjugate of the transported passage is the
transport, in the chart of all the shores, of the passage of the realized word of the vacuum lifts at the image
slots `lj`, `rj`, read on the coordinates of the cell. -/
theorem stepOne_vac (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (lj : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (rj : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hlj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false lj)
    (hrj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true rj)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (L : Y.CellLiftData (ZC)) (ws : List Bool) :
    let F := FB
    HomTr ((hWY) (TC (ZC))) ((hWY) (TC (ZC)))
        (F.pairRange (.inr (.inr Y.lastSlotL)) (.inr (.inl Y.lastSlotR))).hom ((AlphY).realize L.Q.hom.hom).hom →
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (ZC))) ((hWY) (TL ws)))
        (congrArg₂ (· ⊗ ·) ((hWY) (TL ws)) ((hWY) (TC (ZC))))
        (F.pairRealPass (.inr (.inr Y.lastSlotL)) (.inr (.inl Y.lastSlotR)) (TL ws)).hom
        (((ExtCY).appendIso (TC (ZC)) (TL ws)).inv ≫
          (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (ZC)).obj (WL ws).obj)
            (V := FreeMonoidalCategory.tensor (WL ws).obj (WC (ZC)).obj)
            (L.U (WireTree.ofList ws)).hom.hom ≫ ((ExtCY).appendIso (TL ws) (TC (ZC))).hom).hom →
      kronConj (Y.O.res.α g) ((CTY) (L.U (WireTree.ofList ws)).hom) =
        (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL ws)).hom ≫
          F.pairRealPass (.inr (.inr lj)) (.inr (.inl rj)) (TL ws) ≫
            ((ExtF).appendIso (TL ws) (TC (ZC))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL ws ++ TC (ZC))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL ws))) := by
  intro F hP hl
  exact Y.stepOne_of_fam g L ws _ _ _ _ hP hl (Y.stepOne_vac_tP g lj rj hlj hrj)
    (Y.stepOne_vac_tl g lj rj hlj hrj ws)

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The slot conjugate of the transported passages of the lift word of the grade code** (Lemmas 15.17 and 13.27):
when the range of the lift word and its passages through a list of wires agree with those of the realized word of the
total-zero lifts of the joint family at the slots of the cell, the `α_g`-conjugate of the transported passage is the
transport, in the chart of all the shores, of the passage of the realized word of the total-zero lifts at the image
slots `lj`, `rj`,
read on the coordinates of the cell. -/
theorem stepOne_grade (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (lj : Fin (Y.M.outerFamily.slotCount Y.O.sort false)) (rj : Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    (hlj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) =
      Y.M.outerFamily.slotAt Y.O.sort false lj)
    (hrj : slotPerm Y.O.sort g (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) =
      Y.M.outerFamily.slotAt Y.O.sort true rj)
    (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (L : Y.CellLiftData (GC)) (ws : List Bool) :
    let F := FB
    HomTr ((hWY) (TC (GC))) ((hWY) (TC (GC)))
        (F.pairRange (.inl (.inr Y.lastSlotL)) (.inl (.inl Y.lastSlotR))).hom ((AlphY).realize L.Q.hom.hom).hom →
    HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (GC))) ((hWY) (TL ws)))
        (congrArg₂ (· ⊗ ·) ((hWY) (TL ws)) ((hWY) (TC (GC))))
        (F.pairRealPass (.inl (.inr Y.lastSlotL)) (.inl (.inl Y.lastSlotR)) (TL ws)).hom
        (((ExtCY).appendIso (TC (GC)) (TL ws)).inv ≫
          (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (GC)).obj (WL ws).obj)
            (V := FreeMonoidalCategory.tensor (WL ws).obj (WC (GC)).obj)
            (L.U (WireTree.ofList ws)).hom.hom ≫ ((ExtCY).appendIso (TL ws) (TC (GC))).hom).hom →
      kronConj (Y.O.res.α g) ((CTY) (L.U (WireTree.ofList ws)).hom) =
        (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TL ws)).hom ≫
          F.pairRealPass (.inl (.inr lj)) (.inl (.inl rj)) (TL ws) ≫
            ((ExtF).appendIso (TL ws) (TC (GC))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL ws ++ TC (GC))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL ws))) := by
  intro F hP hl
  exact Y.stepOne_of_fam g L ws _ _ _ _ hP hl (Y.stepOne_grade_tP g lj rj hlj hrj)
    (Y.stepOne_grade_tl g lj rj hlj hrj ws)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
