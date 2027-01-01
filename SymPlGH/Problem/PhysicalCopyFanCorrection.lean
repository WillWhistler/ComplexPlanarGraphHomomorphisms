module

public import SymPlGH.Problem.BlackBigon.BlackBigonMixedFanField
public import SymPlGH.Problem.Degree.DegreeTwoLedgerProgram
public import SymPlGH.Problem.DecoratedRootSplice

/-!
# Charge the exact physical COPY arms

A decoder uses the reverse passage and a live corner uses the
mate. Apply the field correction on the printed physical fan,
where both sorts of visits follow its existing cyclic order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.CopyPartition
open SymPlGH.TwoSorted Matrix

abbrev N_physicalCopyFanCorrection := natBitEncoding
abbrev B_physicalCopyFanCorrection := boolBitEncoding
abbrev PhysicalCopyFanCorrection.Slot := physicalRootPortBits
open PhysicalCopyFanCorrection
abbrev PhysicalCopyFanCorrection.Fan := listBitEncoding Slot

def physicalFanCountProgram (fringe : Bool) : Program (List DecoratedRootSlot) ℕ Fan N_physicalCopyFanCorrection :=
  let tag := (projectFirst B_physicalCopyFanCorrection N_physicalCopyFanCorrection).comp (projectSecond Fan Slot)
  let keep := (ofFiniteDomain B_physicalCopyFanCorrection B_physicalCopyFanCorrection (fun flag => flag == fringe)).comp tag
  (lengthFramedList Slot).comp (retainedFramedFilter Fan Slot (Program.identity Fan) keep)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k

/-- The bit encoding of the input of the physical copy fan correction: the fan and the scalar
    ledgers. -/
abbrev physicalCopyFanCorrectionInputBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding Fan (prodBitEncoding (scalarLedgerBits G k)
      (prodBitEncoding (scalarLedgerBits G k) (scalarLedgerBits G k)))

/-- Apply the two measured exponent corrections to the coefficient. -/
def physicalCopyFanCorrectionProgram : Program (List DecoratedRootSlot × (E × (E × E))) E
    (physicalCopyFanCorrectionInputBits G k) Ledger := by
  let fan := projectFirst Fan (prodBitEncoding Ledger (prodBitEncoding Ledger Ledger))
  let payments := projectSecond Fan (prodBitEncoding Ledger (prodBitEncoding Ledger Ledger))
  let coefficient := (projectFirst Ledger (prodBitEncoding Ledger Ledger)).comp payments
  let scales := (projectSecond Ledger (prodBitEncoding Ledger Ledger)).comp payments
  let adjointScale := (projectFirst Ledger Ledger).comp scales
  let mate := (projectSecond Ledger Ledger).comp scales
  let first := degreeTwoLedgerCorrectionProgram.comp
    ((coefficient.fanout adjointScale).fanout ((physicalFanCountProgram true).comp fan))
  exact degreeTwoLedgerCorrectionProgram.comp
    ((first.fanout mate).fanout ((physicalFanCountProgram false).comp fan))

attribute [local irreducible] degreeTwoLedgerCorrectionProgram physicalFanCountProgram

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {A : NativePacketCut R embed word currents X}

end SymPlGH.Record
