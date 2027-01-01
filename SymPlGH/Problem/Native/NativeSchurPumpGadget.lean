module

public import SymPlGH.Problem.Native.NativeSharedShoreTransport
public import SymPlGH.Problem.Native.NativeUniformReturnRows
public import SymPlGH.Problem.Native.NativePumpSelection
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import SymPlGH.Problem.Native.NativeNeutralDiamondCaps
public import SymPlGH.Core.Matrix.MatrixClassAverageRange
public import SymPlGH.Problem.Native.NativeNeutralUniformWidths
public import Mathlib.Analysis.Matrix.Order
/-!
# Actual Schur competitors in a shared palette

The two returns are placed on a common shore before their
parallel product. Its exact real table has the support and
twin intersections, and equal support-to-twin ratios preserve
a nonflat spectrum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFullRowPump

open Matrix
open scoped BigOperators Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The same pump after the mark-preserving exchange of shores. -/
def onOppositeShore (X : NativeFullRowPump P R) (exchange : NativeShoreExchange P R) :
    NativeFullRowPump P R where
  side := !X.side
  gadget := X.gadget.exchangeShores exchange
  real_table := X.real_table
  read i j := (congrArg P.field.complexEmbedding (X.gadget.table_exchangeShores exchange i j)).trans (X.read i j)
  positive := X.positive
  nonnegative := X.nonnegative
  positiveDiagonal := X.positiveDiagonal
  spectral := X.spectral

private def schurGadget (X D : NativeFullRowPump P R) (sameShore : D.side = X.side) :
    NativeNeutralReturn P R X.side :=
  X.gadget.parallel (sameShore ▸ D.gadget)

end SymPlGH.TwoSorted.NativeFullRowPump
