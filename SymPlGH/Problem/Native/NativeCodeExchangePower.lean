module

public import SymPlGH.Problem.Native.NativeCodeInterleavedCopy
public import SymPlGH.Core.AdjacentTranspositionQuadraticWord

/-!
# Place a permutation of the original code word

Each adjacent step uses the calibrated original probe exchange
and the two occupied spectator words. The finite exchange word
uses exactly these marked operations and their scalar product.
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
  {I A Source : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (L : NativeRegularBankFactor D side colour Source A) (name : Source)

local notation "Code[" k "]" => (L.placement.occupiedReference k)

end SymPlGH.TwoSorted.FramedProductData
