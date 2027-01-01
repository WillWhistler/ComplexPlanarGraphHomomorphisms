module

public import SymPlGH.Problem.Native.NativeAnchorSuffix
public import SymPlGH.Problem.Native.NativeReferenceCodeCut

/-!
# The original fielded identity and sum of a code anchor

The code's physical unit is paid using any nonzero entry of the
actual sum of the fixed anchor columns. This keeps the field
coefficient even when the orthonormal chart uses an analytic
normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {emb : P.field.K →+* ℂ} {S : CodeDiagramSeed I}
  (D : NativeCodeDiagramPlacement R side width emb S)

local notation "Colour" => Fin l ⊕ Fin r
local notation "B" => CodeWordIndex I 1
local notation "Dim" => (width*1)
local notation "J" => D.inclusion 1

variable (columns : CodeWordIndex I 1 → PortState P (width*1))

variable (g : ℂ) (chart : ∀ a pin, emb (columns a pin) = g * D.inclusion 1 pin a)

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement
