module

public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMateGrams
/-!
# Opened maps of a letter from matrices: the reader pieces (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

A matrix `M` on the opened coordinates `R ⊗ a` of a letter gives the opened map `oletter a M` (its left extension),
as the reader of a slot gives `oreader`. It is an opened bimodule map when `M` commutes with the left multiplications
and is right linear through the reference passage of the letter (`obimod_oletter`); it is self-adjoint when `M` is
(`oadj_oletter`), and products of such maps are the maps of the products (`ocomp_oletter`). The reader of a slot is
the map of its word reader (`oreader_eq_oletter`). With `pieceGrams_of_traces` this gives the bent Grams of any
refined reader piece from its cut traces (`oletter_grams_of_traces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The opened map of a letter from a matrix on its opened coordinates.** -/
def oletter (a : Fin R.letters)
    (M : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K) : R.OMap [a] [a] :=
  leftExtend (R.regAlgebra laws) M

/-- The unit reading of the opened letter map of `M` is `M`. -/
theorem atUnit_oletter (a : Fin R.letters)
    (M : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K) :
    atUnit (R.regAlgebra laws) (oletter laws a M) = M :=
  atUnit_leftExtend _ M

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
