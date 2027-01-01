module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Native.NativeCodePairInclusions
public import SymPlGH.Problem.Ordinary.OrdinaryCodeDiagramPlacement
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds

/-!
# The literal diagram alphabet of a paid paired code

The same physical chart carries the occupied identity, the COPY
product, the unit, the vacuum, and the crossing. The conversion
changes only the numbering of their logical code words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

/-- The neutral channel word is constant on its side. -/
theorem neutralChannelWord_constant (side : Bool) : neutralChannelWord side = fun _ => side := by
  funext i
  fin_cases i <;> rfl

end SymPlGH.TwoSorted
