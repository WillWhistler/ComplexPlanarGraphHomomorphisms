module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyFamTransport
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCentreCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transported passage of the realized word of the vacuum lifts of a position pair, on the range of the crossing
of the vacuum pair (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the centre word is the word of
the two vacuum lifts).

At the cell of a support pair (`RNatCell`), for the vacuum lift `x` of the cell and a position pair `d`:

* `famBoth_vac_pairRealPass_eq`: the realized passages of two vacuum lifts in the joint family and in the family of the
  vacuum lifts are equal;
* `comp_split_iso`: a composite through an object split by an isomorphism;
* `stepOne_vac_E`: **the transported passage of the realized word of the vacuum lifts of `d` (of the joint family)
  through the realization word of `x`, after the transported range of the word beside the range of `x`, is the
  transport of the crossing of the vacuum pair of `d` through `x`** (`copyPairCross_realize`), read on the coordinates
  of the cell (with `stepOne_vac` at the slot exchange of `d`, the slot conjugate of the passage of the lift word of
  the centre code).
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


section Generic

/-- A composite through an object split by an isomorphism `k`. -/
theorem comp_split_iso {𝒞 : Type*} [Category 𝒞] {Z M M' Z' N : 𝒞} (k : N ≅ M) (f : Z ⟶ M) (X : M ⟶ M)
    (P : M ⟶ M') (g : M' ⟶ Z') : f ≫ X ≫ P ≫ g = (f ≫ X ≫ k.inv) ≫ (k.hom ≫ P ≫ g) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.LObjY Notation.RY
  Notation.EWY Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.UC Notation.WC Notation.FmY Notation.c0Y
  Notation.ExtF Notation.hLY Notation.hWY Notation.TC Notation.uLY Notation.WTF Notation.ActF Notation.SidesF
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB Notation.GC Notation.ZC Notation.WL
  Notation.TL Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FEDagY Notation.FVF Notation.TX
  Notation.uX

/-- **The realized passages of two vacuum lifts in the joint family and in the family of the vacuum lifts are
equal.** -/
theorem famBoth_vac_pairRealPass_eq (ka kb : Fin (FmY).hR ⊕ Fin (FmY).hL) (T : List Bool) :
    (FB).pairRealPass (.inr ka) (.inr kb) T = (FVF).pairRealPass ka kb T :=
  HomTr.eq (Y.famBoth_vac_pairRealPass_tr ka kb T)

open scoped Notation.WSX

set_option maxHeartbeats 730000 in
/-- **The transported passage of the realized word of the vacuum lifts of `d` through the realization word of `x`,
after the transported range of the word beside the range of `x`, is the transport of the crossing of the vacuum pair
of `d` through `x`** (Lemmas 15.16 and 15.17), read on the coordinates of the cell; with
`stepOne_vac_at` it is the slot conjugate at `d` of the transported passage of the lift word of the centre code. -/
theorem stepOne_vac_E (d : PositionPair S.outer Y.O) (x : Bool)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
        (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TL (WSX)) ≫
          ((ExtF).appendIso (TL (WSX)) (TC (ZC))).inv)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (ZC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) *
        (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) =
      (copyTransport Y (copyPairCross Y d x)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (ZC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) := by
  have r := Y.copyPairCross_realize d x
  have pe := Y.famBoth_vac_pairRealPass_eq (.inr d.1) (.inl d.2) (TL (WSX))
  have m₀ := (congrArg (copyTransportE Y)
    (r.trans (comp_split_iso ((ExtF).appendIso (TC (ZC)) (TL (WSX))) _ _ _ _))).trans (copyTransportE_comp Y _ _)
  have m₁ := congrArg (fun t => copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫ t ≫
    ((ExtF).appendIso (TL (WSX)) (TC (ZC))).inv)) pe
  have m : copyTransport Y (copyPairCross Y d x) =
      copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
        (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TL (WSX)) ≫
          ((ExtF).appendIso (TL (WSX)) (TC (ZC))).inv) *
      copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv) :=
    m₀.trans (congrArg (· * _) m₁.symm)
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  exact congrArg (fun M => Matrix.submatrix M _ _) m.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
