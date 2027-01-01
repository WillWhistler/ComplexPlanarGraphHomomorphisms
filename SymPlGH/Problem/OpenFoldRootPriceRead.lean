module

public import SymPlGH.Problem.OpenFoldPrintedCropPrice
public import SymPlGH.Problem.Placed.PlacedRootVisitPatchRetention
/-!
# Read the open-fold fee at the elected numbered hub
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSeamPlacement
open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
private abbrev N := natBitEncoding
private abbrev SlotBits := physicalRootPortBits
private abbrev RootBits := listBitEncoding SlotBits
private abbrev Fees := listBitEncoding (scalarLedgerBits G k)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W} [Finite W]

end SymPlGH.Record
