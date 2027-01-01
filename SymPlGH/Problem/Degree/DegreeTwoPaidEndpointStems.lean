module

public import SymPlGH.Problem.Paid.PaidSavedHostInterval
public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments
public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageLedger
public import SymPlGH.Problem.Native.NativeFringeOwnCorner
public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation
public import SymPlGH.Problem.NativePacket.NativePacketCutAssociation
public import SymPlGH.Problem.Marked.MarkedSeriesContinuationEmbedding

/-!
# The two paid endpoint stems of the selected degree-two interval
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.CheckerboardEncoderControl

open SymPlGH.TwoSorted.NativePacketCut SymPlGH.CopyPartition Matrix
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {s : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (host : CheckerboardEncoderControl R s colour embed)

end SymPlGH.TwoSorted.CheckerboardEncoderControl

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData RightEntranceCarriers
open scoped Matrix Kronecker

variable {q period phasePeriod n : ℕ} [Nonempty (Fin q)]
  {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  (chart : C.OriginalHostPacketChart L)
  {tape : WordDag ℕ n} {ports : ℕ → PortRow D.residuePalette}
  (directory : ℕ → NativeArchivedHostStrip tape ports (C.source L) (nativeSourceOne C.large))
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt
    (sources := C.source L) (one := nativeSourceOne C.large) (nativeFringeControl L V f.2.1))
  (tree : SavedHostTree) (side : Bool)

local notation "Control" => nativeFringeControl L V side
local notation "Source" => C.source L (nativeSourceOne C.large)

attribute [local irreducible] NativeSourceOneSegment.cat NativeSourceOneSegment.dual NativeSourceOneSegment.basedPacket
  originalHostPaidProduct checkerboardRegularHost nativeFringeControl SavedHostTree.paidInterval

end SymPlGH.Record.SavedHostTree
