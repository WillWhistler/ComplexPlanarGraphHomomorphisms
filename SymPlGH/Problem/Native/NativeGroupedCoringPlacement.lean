module

public import SymPlGH.Core.GroupedReferenceTripleSupport
public import SymPlGH.Problem.Native.NativeGroupedCopyPlacement
public import SymPlGH.Problem.Native.NativeCodeReferenceCopy
public import SymPlGH.Problem.Native.NativeRegularBankMetric

/-!
# The raw grouped coring on the original reference cut

The section uses the paid original COPYs and mixed exchanges.
Its paid mirror is the product. Specialness is checked on the
whole occupied chart, so any regular projection can be read once
in the outer linear field evaluation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B C Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (N : NativeRegularBankFactor D side colour Source C)
  (name : Source)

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

end SymPlGH.TwoSorted.FramedProductData
