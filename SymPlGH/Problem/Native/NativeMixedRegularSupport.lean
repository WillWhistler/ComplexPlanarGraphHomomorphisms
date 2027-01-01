module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Problem.Native.NativeCodeAtomHalfBraid
public import SymPlGH.Problem.Native.NativeAdjointCodeExchange
public import SymPlGH.Problem.CounterTapeRegularField

/-!
# The original mixed code exchange respects both regular words

The self half-braid of each code is read through the other
code on the actual occupied chart. Its COPY tests provide the
generator laws of the regular projection on that whole word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeRegularBankFactor

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {I A B Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (L : NativeRegularBankFactor D side colour Source A)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "projection[" m "]" =>
  (L.placement.regularReferenceAt m control L.square L.braid L.adjoint L.fixed L.copyRead L.natural).operator
local notation "copy[" m "]" => NativeCodeDiagramPlacement.bankReferenceCopy L.square L.braid m

variable (M : NativeRegularBankFactor D side colour Source B)

local notation "WL" => (fun _ : Fin (L.width*1) => L.shore)
local notation "WM" => (fun _ : Fin (M.width*1) => M.shore)
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm
local notation "K" => (M.placement.inclusion 1).submatrix id (oneCodeIndex B).symm

end SymPlGH.TwoSorted.NativeRegularBankFactor
