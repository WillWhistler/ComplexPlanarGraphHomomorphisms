module

public import SymPlGH.Problem.Original.OriginalGroupedReferenceSectors
public import SymPlGH.Problem.Native.NativeGroupedCoringPlacement
public import SymPlGH.Problem.Native.NativeGroupedReferenceUnit
public import SymPlGH.Problem.Native.NativeRegularFineOpening
public import SymPlGH.Problem.Native.NativeReferenceCoefficientExtension

/-!
# Open the paid grouped reference on its original fine word

The fixed sector field is shared by the physical output chart,
the original unit and coring, and the split algebra read. The
outer regular restriction stays a linear map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {E : ExactFieldPresentation} (lift : P.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = emb z)
  {X : Type} [Fintype X] [DecidableEq X] {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  {A : NativePacketCut R emb word current X}

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B C Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (N : NativeRegularBankFactor D side colour Source C)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "WL" => (fun _ : Fin (L.width*1) => L.shore)
local notation "WM" => (fun _ : Fin (M.width*1) => M.shore)
local notation "WN" => (fun _ : Fin (N.width*1) => N.shore)
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm
local notation "K" => (M.placement.inclusion 1).submatrix id (oneCodeIndex B).symm
local notation "T" => (N.placement.inclusion 1).submatrix id (oneCodeIndex C).symm
local notation "a" => (Fintype.card A).pred
local notation "b" => (Fintype.card B).pred
local notation "c" => (Fintype.card C).pred
local notation "frame" => L.reference.pair (M.reference.pair N.reference)
local notation "O" => (L.projection control).tensor ((M.projection control).tensor (N.projection control))
local notation "copyL" => NativeCodeDiagramPlacement.bankReferenceCopy L.square L.braid a
local notation "copyM" => NativeCodeDiagramPlacement.bankReferenceCopy M.square M.braid b
local notation "copyN" => NativeCodeDiagramPlacement.bankReferenceCopy N.square N.braid c
local notation "FiniteFive[" u "," v "," w "]" => (ResidueBoundaryGadget.rays pal
  (operatorContour (fiveRailWord u v w) (fiveRailWord u v w))).Finite

end SymPlGH.TwoSorted.FramedProductData
