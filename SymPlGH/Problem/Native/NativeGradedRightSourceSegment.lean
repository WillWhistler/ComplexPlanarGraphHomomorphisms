module

public import SymPlGH.Problem.Native.NativeHigherCarryPacketCut
public import SymPlGH.Problem.NativeRight.NativeRightCarrySource
public import SymPlGH.Problem.Native.NativePoweredSourcePath

/-!
# The original marked right packet at every powered grade

The original fine class chart and fusion return supply the same
charged cut for both physical passages. The source path uses the
given ordered units and their charged difference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod half : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append rightSite rightSite
local notation "leftColour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "charge" => (fun _ : Fin 1 => -((2*half : ℕ) : D.residuePalette.PortCurrent))

variable (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "coarseRows" => rightPowerConjugateRows (P := D.presentation) conj (2*half)
local notation "Fine" => FieldReaderClass fineRows
local notation "Coarse" => FieldReaderClass coarseRows

/-- The original higher-grade right cut keeps the same fine
class indexing even when its powered range has coarser classes. -/
def gradedRightPacketCut (positive : 0 < q) (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj fineRows q) (coarse : FieldReaderClassChart conj coarseRows q)
    [Fintype Fine] [Fintype Coarse] :
    NativePacketCut pal read rightSite charge Fine :=
  (D.rightCarryChartForControl (half := half) rightControl positive hadamard fine coarse).carryPacketCut
    rightControl (rightCarryColour_complete q q)

end SymPlGH.TwoSorted.FramedProductData
