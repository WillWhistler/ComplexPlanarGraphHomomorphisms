module

public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOne
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandBase
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slot conjugates of the transported passages of the lift words of the grade and centre codes at a position pair
Lemmas 15.17 and 13.27

See Lemmas 15.17 and 13.27.

At the cell of a support pair (`RNatCell`), for a position pair `d` and the slot exchange `pairSwap c₀ d` of the pair
of the cell with `d` (which carries the slots of the cell to those of `d`):

* `stepOne_vac_at`, `stepOne_grade_at`: `stepOne_vac`, `stepOne_grade` at the slot exchange: the image slots are the
  slots of `d`.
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
set_option maxHeartbeats 365000 in
/-- **`stepOne_vac` at the slot exchange of the pair of the cell with a position pair `d`**: the image slots are those
of `d`. -/
theorem stepOne_vac_at (d : PositionPair S.outer Y.O)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (L : Y.CellLiftData (ZC)) (ws : List Bool)
    (hP : HomTr ((hWY) (TC (ZC))) ((hWY) (TC (ZC)))
      ((FB).pairRange (.inr (.inr Y.lastSlotL)) (.inr (.inl Y.lastSlotR))).hom ((AlphY).realize L.Q.hom.hom).hom)
    (hl : HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (ZC))) ((hWY) (TL ws)))
      (congrArg₂ (· ⊗ ·) ((hWY) (TL ws)) ((hWY) (TC (ZC))))
      ((FB).pairRealPass (.inr (.inr Y.lastSlotL)) (.inr (.inl Y.lastSlotR)) (TL ws)).hom
      (((ExtCY).appendIso (TC (ZC)) (TL ws)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (ZC)).obj (WL ws).obj)
          (V := FreeMonoidalCategory.tensor (WL ws).obj (WC (ZC)).obj)
          (L.U (WireTree.ofList ws)).hom.hom ≫ ((ExtCY).appendIso (TL ws) (TC (ZC))).hom).hom) :
    kronConj (Y.O.res.α (pairSwap Y (cellPair₀ Y) d)) ((CTY) (L.U (WireTree.ofList ws)).hom) =
      (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL ws)).hom ≫
        (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TL ws) ≫
          ((ExtF).appendIso (TL ws) (TC (ZC))).inv)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL ws ++ TC (ZC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL ws))) :=
  Y.stepOne_vac (pairSwap Y (cellPair₀ Y) d) d.1 d.2 (pairSwap_slot_false Y (cellPair₀ Y) d)
    (pairSwap_slot_true Y (cellPair₀ Y) d) Hz L ws hP hl

without_info_trees
set_option maxHeartbeats 365000 in
/-- **`stepOne_grade` at the slot exchange of the pair of the cell with a position pair `d`**: the image slots are those
of `d`. -/
theorem stepOne_grade_at (d : PositionPair S.outer Y.O)
    (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (L : Y.CellLiftData (GC)) (ws : List Bool)
    (hP : HomTr ((hWY) (TC (GC))) ((hWY) (TC (GC)))
      ((FB).pairRange (.inl (.inr Y.lastSlotL)) (.inl (.inl Y.lastSlotR))).hom ((AlphY).realize L.Q.hom.hom).hom)
    (hl : HomTr (congrArg₂ (· ⊗ ·) ((hWY) (TC (GC))) ((hWY) (TL ws)))
      (congrArg₂ (· ⊗ ·) ((hWY) (TL ws)) ((hWY) (TC (GC))))
      ((FB).pairRealPass (.inl (.inr Y.lastSlotL)) (.inl (.inl Y.lastSlotR)) (TL ws)).hom
      (((ExtCY).appendIso (TC (GC)) (TL ws)).inv ≫
        (AlphY).realize (U := FreeMonoidalCategory.tensor (WC (GC)).obj (WL ws).obj)
          (V := FreeMonoidalCategory.tensor (WL ws).obj (WC (GC)).obj)
          (L.U (WireTree.ofList ws)).hom.hom ≫ ((ExtCY).appendIso (TL ws) (TC (GC))).hom).hom) :
    kronConj (Y.O.res.α (pairSwap Y (cellPair₀ Y) d)) ((CTY) (L.U (WireTree.ofList ws)).hom) =
      (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TL ws)).hom ≫
        (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) (TL ws) ≫
          ((ExtF).appendIso (TL ws) (TC (GC))).inv)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL ws ++ TC (GC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL ws))) :=
  Y.stepOne_grade (pairSwap Y (cellPair₀ Y) d) d.1 d.2 (pairSwap_slot_false Y (cellPair₀ Y) d)
    (pairSwap_slot_true Y (cellPair₀ Y) d) Hd L ws hP hl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
