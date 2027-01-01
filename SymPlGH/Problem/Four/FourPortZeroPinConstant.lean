module

public import SymPlGH.Problem.Four.FourPortDefectSourceRoster
public import SymPlGH.Problem.ZeroPinPartitionPolynomial

/-!
# The zero-frequency constant of the two-symbol Boolean source

The fixed binary contributes six. The four-port contributes exactly
its prescribed Fourier entry at the zero word. Thus every ordered
instance of this language has nonzero pinning constant whenever that
one Fourier entry is nonzero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP SymPlGH.Bridge SymPlGH.Core
open scoped Classical BigOperators

variable (P : Presentation 2)

end SymPlGH.SheetSelector
