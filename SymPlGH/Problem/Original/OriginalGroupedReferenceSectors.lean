module

public import SymPlGH.Problem.Original.OriginalGroupedReferenceAlgebra
public import SymPlGH.Problem.Original.OriginalGroupedReferenceField
public import SymPlGH.Problem.ExactRegularReferenceMatrixUnits

/-!
# Normalized matrix units of the fixed three-code reference

The fixed field contains the original grouped product, its
physical matrix-unit sectors and the positive roots for
their exact balanced normalization on every bank port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I A B C Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (N : NativeRegularBankFactor D side colour Source C)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin l ⊕ Fin r
local notation "WL" => (fun _ : Fin (L.width*1) => L.shore)
local notation "WM" => (fun _ : Fin (M.width*1) => M.shore)
local notation "WN" => (fun _ : Fin (N.width*1) => N.shore)
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm
local notation "K" => (M.placement.inclusion 1).submatrix id (oneCodeIndex B).symm
local notation "H" => (N.placement.inclusion 1).submatrix id (oneCodeIndex C).symm
local notation "a" => (Fintype.card A).pred
local notation "b" => (Fintype.card B).pred
local notation "c" => (Fintype.card C).pred
local notation "frame" => L.reference.pair (M.reference.pair N.reference)
local notation "O" => ((L.projection control).tensor ((M.projection control).tensor (N.projection control)))
local notation "copyL" => NativeCodeDiagramPlacement.bankReferenceCopy L.square L.braid a
local notation "copyM" => NativeCodeDiagramPlacement.bankReferenceCopy M.square M.braid b
local notation "copyN" => NativeCodeDiagramPlacement.bankReferenceCopy N.square N.braid c
local notation "FiniteFive[" u "," v "," w "]" => (ResidueBoundaryGadget.rays pal
  (operatorContour (fiveRailWord u v w) (fiveRailWord u v w))).Finite


end SymPlGH.TwoSorted.FramedProductData
