module

public import SymPlGH.Problem.Native.NativeAtomReaderMate
public import SymPlGH.Problem.Native.NativeCoherentProbeExchange
public import SymPlGH.Problem.NativeField.NativeFieldReaderOccupancy
public import SymPlGH.Problem.Native.NativeSaturatedReaderLines

/-!
# The charged field envelope on its two-sided reader lines

The original field channel selects the carried current. Its
calibrated cut, both actual readers, and the half-braid use
one atom chart. The chosen partner exchange is the native
restriction through the common code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeUniformCodeModel (NativeSaturatedProbePair)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)

local notation "R" => D.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord false
local notation "site" => (fun _ : Fin 1 => false)
local notation "colour" => leftFieldHostColours q
local notation "pin" => singleHostNumbering colour

variable (C : NativeUniformCodeModel D.residuePalette false (leftFieldHostColours q)
  D.presentation.field.complexEmbedding)

local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.FieldReaderCycle
