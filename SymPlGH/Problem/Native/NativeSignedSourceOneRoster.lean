module

public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster
public import SymPlGH.Problem.NativeSource.NativeSourcePacketConjugate
public import SymPlGH.Problem.Native.NativeFundamentalSourceSegment
public import SymPlGH.Problem.NativeSource.NativeSourceUnitSign

/-!
# The signed fundamental segments and their comparison slots

The first sign uses the original negative right carry. The other
uses its conjugate at the negated ordered source pair. Both signs
retain the original right cut and its actual marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append rightSite rightSite
local notation "leftColour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "d" => (-(2 : D.residuePalette.PortCurrent))

variable (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding)
  (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

/-- The signs share a finite list of original unit pairs. The
conjugate sign has both source labels negated in the same order. -/
abbrev SignedFundamentalSourceSegment (period phasePeriod : ℕ) :=
  Bool × {u : NativeSourceUnit period phasePeriod × NativeSourceUnit period phasePeriod //
    u.1.val.val ≡ 2 + u.2.val.val [MOD period]}

/-- Every signed fundamental right segment supplies its actual
packet for the fixed source-one roster. -/
def originalSignedRightSegment
    (positive : 0 < q) (phasePositive : 0 < phasePeriod) (divides : phasePeriod ∣ period)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj rows q) [Fintype Fine]
    (finiteL : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => true)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite)
    (finitePower : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite)
    (finiteFine : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite)
    (tag : SignedFundamentalSourceSegment period phasePeriod) :
    let units := placedNativeSourceUnit leftControl positive phasePositive leftDivides rightDivides torsion
      phaseTorsion hadamard
    NativeOriginalSegment units := by
  intro units
  let a := tag.2.val.1
  let b := tag.2.val.2
  let A : NativeMarkedSourcePacket units a b rightSite p[d] Fine :=
    Classical.choose (D.exists_fundamentalRightSourcePacket rightControl leftControl a b tag.2.property
      positive phasePositive leftDivides rightDivides torsion phaseTorsion hadamard fine finiteL finiteR
      finiteTwo finitePower finiteFine)
  cases tag.1
  · exact ⟨a,b,1,rightSite,p[d],Fine,A⟩
  · let f := a.negate divides
    let g := b.negate divides
    have h (u : NativeSourceUnit period phasePeriod) :
        (units (u.negate divides)).matrix = (units u).matrix.map (starRingEnd ℂ) :=
      NativeSourceUnit.negate_matrix (embed := read) divides torsion hadamard u
    exact ⟨f,g,1,rightSite,-p[d],Fine,A.conjugate rightControl (h a) (h b)⟩

section

variable [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)

local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Label" => SignedFundamentalSourceSegment period phasePeriod

/-- The fixed original signed-segment roster, with two incidences
per segment kind and the same paid duals as the source-one banks. -/
def placedSignedRightSourceOneRoster
    (large : 1 < period) (positive : 0 < q) (phasePositive : 0 < phasePeriod)
    (divides : phasePeriod ∣ period)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart DR.control.conjugate fineRows q)
    [Fintype (FieldReaderClass fineRows)]
    (finiteL : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => true)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite)
    (finitePower : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite)
    (finiteFine : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite) :
    let original := D.originalSignedRightSegment DL.control DR.control positive phasePositive divides
      leftDivides rightDivides torsion phaseTorsion hadamard fine finiteL finiteR finiteTwo finitePower finiteFine
    NativeSourceOneRoster DL DR (nativeSourceOne large) original (Prod.fst : Label × Bool → Label) :=
  placedSourceOneRoster DL DR _ _ _

end

end SymPlGH.TwoSorted.FramedProductData
