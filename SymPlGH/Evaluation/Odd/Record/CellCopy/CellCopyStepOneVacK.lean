module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneVac
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported passage of the realized word of the vacuum lifts of a position pair, on the range of the crossing,
as the transported adjoint passage of the strand (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `idem_tensor_absorb`: a tensor product of idempotents read through an isomorphism absorbs itself (generic);
* `copyTransportE_idem`: the transport of an idempotent map is idempotent;
* `strand_sub_heq`: the transported adjoint passage of a strand, read through coordinates, depends only on the word;
* `stepOne_vac_K`: **after the transported range of the word of the vacuum lifts of `d` beside the range of `x`, the
  transported passage of the realized word of the vacuum lifts of `d` through the realization word of `x` is the
  transported adjoint passage of the strand of `x` through the vacuum pair of `d`**, read on the coordinates of the
  cell.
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

/-- **A tensor product of idempotents read through an isomorphism absorbs itself.** -/
theorem idem_tensor_absorb {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {W P Q Z : 𝒞} (i : W ≅ P ⊗ Q)
    (A : P ⟶ P) (B : Q ⟶ Q) (hA : A ≫ A = A) (hB : B ≫ B = B) (G : P ⊗ Q ⟶ Z) :
    (i.hom ≫ (A ⊗ₘ B) ≫ i.inv) ≫ (i.hom ≫ (A ⊗ₘ B) ≫ G) = i.hom ≫ (A ⊗ₘ B) ≫ G := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, hA, hB]

/-- **The idempotent step of the transported passages**, whatever the instances of `Fintype` the products are formed
with: if `X R₂ = C`, `R₁ = R₂`, `R₂` is idempotent and `C = C'`, then `X R₁ = C' R₁`. -/
theorem mul_idem_chain {m n : Type*} {i₁ i₂ : Fintype n} {X C C' : Matrix m n ℂ} {R₁ R₂ : Matrix n n ℂ}
    (h : @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid m n n ℂ i₁ _ _) X R₂ = C)
    (hr : R₁ = R₂)
    (hi : @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid n n n ℂ i₁ _ _) R₂ R₂ = R₂)
    (hc : C = C') :
    @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid m n n ℂ i₂ _ _) X R₁ =
      @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid m n n ℂ i₂ _ _) C' R₁ := by
  cases Subsingleton.elim i₁ i₂
  subst hr hc h
  rw [Matrix.mul_assoc, hi]

end Generic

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
open scoped Notation.FExtY

without_info_trees
open scoped Notation.FSidesY

without_info_trees
open scoped Notation.FUnitY

without_info_trees
open scoped Notation.FVacY

without_info_trees
open scoped Notation.FRngY

without_info_trees
open scoped Notation.FAlphY

without_info_trees
open scoped Notation.FObjY

without_info_trees
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
open scoped Notation.FEDagY

without_info_trees
open scoped Notation.FVF
without_info_trees
open scoped Notation.TX

without_info_trees
open scoped Notation.uX


without_info_trees
open scoped Notation.FEWY



without_info_trees
open scoped Notation.FBWY

without_info_trees
open scoped Notation.BWY

without_info_trees
/-- **The transport of an idempotent map is idempotent**, read on coordinates. -/
theorem copyTransportE_idem {u : FEWY} (R : u ⟶ u) (h : R ≫ R = R) {J : Type} [Fintype J] [DecidableEq J]
    (e : J ≃ Fin Y.O.k × Fine.wordTy (YB) ((FBWY) u)) :
    (copyTransportE Y R).submatrix e e * (copyTransportE Y R).submatrix e e = (copyTransportE Y R).submatrix e e :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).trans
    (congrArg (fun M => M.submatrix e e) ((copyTransportE_comp Y R R).symm.trans (congrArg (copyTransportE Y) h)))

without_info_trees
open scoped Notation.WSX

without_info_trees
/-- The range of the realized word of two vacuum lifts in the joint family is that in the family of the vacuum
lifts. -/
theorem famBoth_vac_pairRange_eq (ka kb : Fin (FmY).hR ⊕ Fin (FmY).hL) :
    (FB).pairRange (.inr ka) (.inr kb) = (FVF).pairRange ka kb :=
  HomTr.eq (Y.famBoth_vac_pairRange_tr ka kb)

without_info_trees
/-- The range of the word of the vacuum lifts of `d` in the joint family is that in the family of the vacuum lifts,
at the lift sides of `d`. -/
theorem famBoth_vac_pairRange_side (d : PositionPair S.outer Y.O) :
    (FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) =
      (FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) :=
  Y.famBoth_vac_pairRange_eq (.inr d.1) (.inl d.2)

without_info_trees
set_option maxHeartbeats 400000 in
/-- **The transported range of the vacuum pair of `d` beside the range of `x` is idempotent**, read on the
coordinates of the cell. -/
theorem stepOne_vac_range_idem (d : PositionPair S.outer Y.O) (x : Bool)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) *
      (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) =
      (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) :=
  Y.copyTransportE_idem _ (idem_tensor_absorb ((ExtF).appendIso (TC (ZC)) (TL (WSX)))
    ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false)) ((FEDagY).adjoint (uX x) ≫ uX x)
    ((FVF).pairRange_idem _ _) (range_idem ((FAlphY).rincl_iso (copyLiftLetter Y x)))
    ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv) _

set_option maxHeartbeats 400000
without_info_trees
/-- **After the transported range of the vacuum pair of `d` beside the range of `x`, the transported passage of the
realized word of the vacuum lifts of `d` through the realization word of `x` is the transported adjoint passage of the
strand of `x` through the vacuum pair of `d`, written as the crossing of the pair through `x`** (Lemma 15.16), read on
the coordinates of the cell; `copyPairCross_eq` with `strand_sub_heq` gives the adjoint passage of the strand. -/
theorem stepOne_vac_K (d : PositionPair S.outer Y.O) (x : Bool)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    let F := FB
    let R := (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
      (F.pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫
        ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
    (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
        F.pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TL (WSX)) ≫
          ((ExtF).appendIso (TL (WSX)) (TC (ZC))).inv)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (ZC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) * R =
      (copyTransport Y (copyPairCross Y d x)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (ZC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))) * R := by
  intro F R
  have h := Y.stepOne_vac_E d x Hz
  have hr := congrArg (fun r => Matrix.submatrix (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TL (WSX))).hom ≫
      (r ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (ZC)) (TL (WSX))).inv))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX))))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC) ++ TL (WSX)))))
    (Y.famBoth_vac_pairRange_side d)
  refine mul_idem_chain h ?_ ?_ rfl
  · exact hr
  · exact Y.stepOne_vac_range_idem d x Hz

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
