module

public import SymPlGH.Problem.Native.NativeThreeCodeBank
public import SymPlGH.Core.Physical.PhysicalRegularUnitTrace

/-!
# The metrics of the original positive-length reference factors

The one-letter support is the occupied identity. On a longer
word the literal regular projection has the squared norm of the
projected uniform unit, and both copies retain that support.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeRegularBankFactor

open SymPlGH CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
  {I A Source : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (L : NativeRegularBankFactor D side colour Source A)
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

local notation "O[" m "]" =>
  (L.placement.regularReferenceAt m control L.square L.braid L.adjoint L.fixed L.copyRead L.natural).operator
local notation "eta[" m "]" =>
  (NativeCodeDiagramPlacement.bankReferenceUnit L.square L.braid L.adjoint L.fixed L.natural m)
local notation "Delta[" m "]" => NativeCodeDiagramPlacement.bankReferenceCopy L.square L.braid m

variable [Nonempty A]

end SymPlGH.TwoSorted.NativeRegularBankFactor
