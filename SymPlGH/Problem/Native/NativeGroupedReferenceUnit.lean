module

public import SymPlGH.Problem.Native.NativeCodeReferenceUnit

/-!
# The original nullary coupons of the grouped reference

The three code words keep their individual paid nullary units
and enter the grouped raw coring in the same ordered frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.NativePacketCut Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A B C Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (L : NativeRegularBankFactor D side colour Source A)
  (M : NativeRegularBankFactor D side colour Source B)
  (N : NativeRegularBankFactor D side colour Source C)
  (name : Source)

local notation "Void" => (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding)
local notation "frame" => L.reference.pair (M.reference.pair N.reference)

end SymPlGH.TwoSorted.FramedProductData
