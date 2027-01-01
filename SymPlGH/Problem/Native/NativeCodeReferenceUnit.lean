module

public import SymPlGH.Core.Physical.PhysicalCableUnit
public import SymPlGH.Problem.Native.NativeProbePaidCodeOperations
public import SymPlGH.Problem.Native.NativeThreeCodeBank
public import SymPlGH.Problem.NativePacket.NativePacketSuffixUnit

/-!
# The field payment of the original nullary code unit

Tracing the first coordinate of the atom COPY reads the sum of
the original occupied vectors. One nonzero entry of this field
vector determines the payment of the original unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

namespace NativeProbePlacement

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {emb : P.field.K →+* ℂ}
  {word : Fin width → Bool} {J : Matrix (Fin width → Fin l ⊕ Fin r) A ℂ}
  (G : NativeProbePlacement R colour emb side word J)

local notation "Pin" => (Fin width → Fin l ⊕ Fin r)

end NativeProbePlacement

namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A Source : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (L : NativeRegularBankFactor D side colour Source A) (name : Source)

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Code[" k "]" => (L.placement.occupiedReference k)
local notation "Void" => (NativePacketCut.empty pal emb)
local notation "Pin" => (Fin (L.width*1) → Fin l ⊕ Fin r)

end FramedProductData
end SymPlGH.TwoSorted
