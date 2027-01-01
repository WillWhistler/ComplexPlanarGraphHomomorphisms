module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositivePlacedMatrix
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceTrace

/-!
# Answer-factor trace for the public positive repeated-scope row

The physically printed row has one diagonal letter per original CSP
constraint. Each table evaluates the corresponding weighted-language
factor, including repeated variable IDs and ordered ports. The
actual-word trace then equals the CSP partition function
times the explicit product of nonzero physical route scalars.

The capped trace theorem retains its stated initial identity and
prefix-size resources. The public source-paid construction of those
global resources and treatment of nullary constraints are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

end SymPlGH.Bridge
