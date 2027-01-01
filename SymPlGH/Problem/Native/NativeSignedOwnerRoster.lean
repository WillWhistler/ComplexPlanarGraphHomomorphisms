module

public import SymPlGH.Problem.NativeSource.NativeSourceOneOwner
public import SymPlGH.Problem.Native.NativeSignedSourceOneRoster
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend

/-!
# The charged right slot in the signed source-one roster

The original signed port survives the enclosing banks. Its owner can
use both measured host passages and turn an inserted comparison into
an actual filled state on the same cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix Classical

namespace NativeSourceOneRoster

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {leftColour rightColour : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true leftColour rightColour embed}
  {L : NativeUniformCodeModel R false leftColour embed} {N : NativeUniformCodeModel R true rightColour embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N} {one : U}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)

/-- The actual original comparison, including a self-comparison,
becomes a filled state by turning its input boundary once. -/
def bentComparison (i j : Slot) (same : kind i = kind j) :=
  (roster.comparison i j same).2.bend

end NativeSourceOneRoster

namespace FramedProductData

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)

local notation "pal" => D.residuePalette
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append rightSite rightSite
local notation "Label" => SignedFundamentalSourceSegment period phasePeriod

variable (large : 1 < period) (positive : 0 < q) (phasePositive : 0 < phasePeriod)
    (divides : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart DR.control.conjugate
      (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q)
    [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))]
    (finiteL : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => true)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour two two)).Finite)
    (finitePower : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour
      (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite)
    (finiteFine : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour
      (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite)

local notation "original" =>
  D.originalSignedRightSegment DL.control DR.control positive phasePositive divides
    leftDivides rightDivides torsion phaseTorsion hadamard fine finiteL finiteR finiteTwo finitePower finiteFine
local notation "roster" =>
  D.placedSignedRightSourceOneRoster DL DR large positive phasePositive divides
    leftDivides rightDivides torsion phaseTorsion hadamard fine finiteL finiteR finiteTwo finitePower finiteFine

end FramedProductData
end SymPlGH.TwoSorted
