module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Problem.Native.NativeProbePaidCodeOperations
public import SymPlGH.Problem.Native.NativeAdjointCodeExchange
public import SymPlGH.Problem.Native.NativeThreeCodeBank

/-!
# The placed mixed exchange of two original code powers

Lift the original adjoint atom across the second code word.
Its actual adjoint gives the one-atom comparison used across
the first word. Both steps keep the original occupied charts.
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

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I A B Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (name : Source)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "WL" => (fun _ : Fin (L.width*1) => L.shore)
local notation "WM" => (fun _ : Fin (M.width*1) => M.shore)
local notation "J" => (L.placement.inclusion 1).submatrix id (oneCodeIndex A).symm
local notation "K" => (M.placement.inclusion 1).submatrix id (oneCodeIndex B).symm
local notation "left[" k "]" => (L.placement.occupiedReference k)
local notation "right[" k "]" => (M.placement.occupiedReference k)

end SymPlGH.TwoSorted.FramedProductData
