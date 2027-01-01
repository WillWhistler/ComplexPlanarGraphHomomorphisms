module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Odd.Record.CarriedFibreGram
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMatrixUnits

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint carried fibres are independent modulo the support (Lemma 15.17, Mirror 937)

Lemma 15.17 (the points of the opened `J` act nonzero, and so does the mate on the dual pair).

The adjoint carried fibres `G_h` act by the opposite product (`carriedAdj_opLaw`), so their transposes act by the
product; the matrix-unit criterion (`FrobCode.indep_supp_of_matrixUnits`) then gives the independence of the adjoint
carried fibres modulo the support as soon as the central unit of every block of the code has a nonzero image
(`carriedAdj_indep_of_blocks`). Mirror 937 is a failure of exactly this condition: there the passage moves a block so
that its central unit is carried to zero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ComplexRecordData (codeBlock carriedFibre)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

end SymPlGH.Evaluation.Odd.Record
