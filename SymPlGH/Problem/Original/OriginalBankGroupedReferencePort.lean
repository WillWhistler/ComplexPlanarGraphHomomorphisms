module

public import SymPlGH.Problem.Native.NativeBankMixedCodePower
public import SymPlGH.Problem.Native.NativeGroupedExactReferencePort
public import SymPlGH.Problem.Native.NativeLiftedPaidColumn
public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Problem.CounterTapeRegularField

/-!
# The grouped reference port of the original bank label

The three regular factors and genuine mixed generator exchanges
are fixed. Reading the selected bank label gives its own three paid
crossings and one grouped port in the shared exact field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

namespace NativeRegularBankFactor

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I X Source : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (L : NativeRegularBankFactor D side colour Source X)
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

end NativeRegularBankFactor

namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I A B C Source : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (bank : NativeBankShoreData Q) (x : bank.Label)
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (N : NativeRegularBankFactor D side colour Source C)
  (start stop : Source)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "Colour" => Fin l ⊕ Fin r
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
local notation "owner" => D.bankReference bank x
local notation "P₀" => (L.projection bank.control).tensor
  ((M.projection bank.control).tensor (N.projection bank.control))
local notation "crossL" => orderedCablePassage
  (D.bankLetterCodePassage bank x L.placement (start := start) (stop := stop) L.probes) (a+1)
local notation "crossM" => orderedCablePassage
  (D.bankLetterCodePassage bank x M.placement (start := start) (stop := stop) M.probes) (b+1)
local notation "crossN" => orderedCablePassage
  (D.bankLetterCodePassage bank x N.placement (start := start) (stop := stop) N.probes) (c+1)
local notation "copyL" => NativeCodeDiagramPlacement.bankReferenceCopy L.square L.braid a
local notation "copyM" => NativeCodeDiagramPlacement.bankReferenceCopy M.square M.braid b
local notation "copyN" => NativeCodeDiagramPlacement.bankReferenceCopy N.square N.braid c

end FramedProductData
end SymPlGH.TwoSorted
