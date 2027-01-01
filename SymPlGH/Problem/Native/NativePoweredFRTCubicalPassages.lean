module

public import SymPlGH.Problem.Native.NativePoweredRangeCube
public import SymPlGH.Problem.Native.NativePoweredRatioSupports
public import SymPlGH.Problem.Odd.OddStarHadamard

/-!
# The prescribed cube from the original finite raw type

Finite raw type at the two binary contours supplies the ratio
support for the occupied charts. The coprime entry powers supply
both Hadamard source exchanges. The two placed COPY structures
and the finite rays at the five-rail contour give the cube at
those exact sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q period phasePeriod power : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := D.presentation) conj power) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj power))]

local notation "palette" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "R'" => physicalPinChart (controlEmbedding q q)
local notation "zeroCur" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "twoZero" => Fin.append zeroCur zeroCur
local notation "return_word" => fiveRailWord rightSite leftSite (Fin.append rightSite rightSite)
local notation "Power[" k "]" => leftPowerSourceMatrix read k
local notation "Class" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj power)

end SymPlGH.TwoSorted.FramedProductData
