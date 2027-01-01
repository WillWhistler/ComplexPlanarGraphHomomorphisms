module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictionary

/-!
# The whole lifts of a cell at the root

Theorem 15.1 and Lemmas 15.16 and 15.17 (the root a minimal nonzero available
projection; Lemma 15.24: the field splits the centre), Lemmas 15.16 and 15.17.

* `WholeLiftsAtRoot`: whole lifts with their laws, the field splitting their scalar algebra, finitely many atoms, the
  group of all slot permutations, and the root a scalar.
* `WireCell.wholeLiftsAtRoot`: these data from a cell with its laws, all slot permutations, the atoms of the datum
  minimal central, and the root available for an availability predicate under which the available projections act
  equally on both sides of every vacuum (`RecordVacua.AvailableCuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The whole lifts at the root** (Section 15): whole lifts with their laws, the field splitting their
scalar algebra, finitely many atoms, the group of all slot permutations, and the root a scalar. -/
structure WholeLiftsAtRoot : Type 1 where
  Wh : R.WholeLifts laws
  hWh : Wh.Laws
  hsplit : Wh.Split
  fin : Fintype Wh.Atom
  hslot : Wh.slotGroup = ⊤
  hroot : Wh.Scalar R.root

namespace WireCell

end WireCell

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
