module

public import SymPlGH.Problem.Degree.DegreeTwoPhysicalVisits
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoOfficialFan
public import SymPlGH.Problem.Initial.InitialPhysicalRootVisits
public import SymPlGH.Problem.Initial.InitialDegreeTwoRootRoster

/-!
# Read the decorated COPY fan at a numbered degree-two move

The incoming corner selects its original physical root. The other
ports of that root are emitted in cyclic order, with the exact
scale charged once per emitted leaf.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

abbrev FieldedDegreeTwoPhysicalFan.Port := physicalRootPortBits
open FieldedDegreeTwoPhysicalFan
abbrev Word_fieldedDegreeTwoPhysicalFan := listBitEncoding Port
abbrev Words_fieldedDegreeTwoPhysicalFan := listBitEncoding Word_fieldedDegreeTwoPhysicalFan
abbrev FieldedDegreeTwoPhysicalFan.Step := fieldedCheckerboardStepBits

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev FieldedDegreeTwoPhysicalFan.Ledger (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) := scalarLedgerBits G k
local notation "E" => ScalarLedger G k
local notation "Scales" => prodBitEncoding (Ledger G k) (Ledger G k)

/-- Use the clock's actual selected connector to read the paid
physical root word and charge its cyclic replay. -/
def degreeTwoStepPhysicalFanProgram : Program (FieldedCheckerboardStep × (List (List PhysicalRootPort) × (E × E)))
    (List PhysicalRootPort × E) (prodBitEncoding Step (prodBitEncoding Words_fieldedDegreeTwoPhysicalFan Scales)) (prodBitEncoding Word_fieldedDegreeTwoPhysicalFan (Ledger G k)) := by
  let rest := projectSecond Step (prodBitEncoding Words_fieldedDegreeTwoPhysicalFan Scales)
  let roots := (projectFirst Words_fieldedDegreeTwoPhysicalFan Scales).comp rest
  let scales := (projectSecond Words_fieldedDegreeTwoPhysicalFan Scales).comp rest
  let step := projectFirst Step (prodBitEncoding Words_fieldedDegreeTwoPhysicalFan Scales)
  let atPort := ((constant Step boolBitEncoding false).fanout degreeTwoStepAnchorProgram).comp step
  let found := (rootWordContainingPortProgram Port).comp (atPort.fanout roots)
  exact (degreeTwoPhysicalCutLedgerProgram Port).comp ((found.fanout atPort).fanout scales)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_fieldedDegreeTwoPhysicalFan := FieldedNonzeroConnectedInput R
private abbrev graph (x : Input_fieldedDegreeTwoPhysicalFan R) := x.val.val.val.val.graph

/-- Read the first replay directly from the connected public input,
using its own selected step and initial COPY roster. -/
def fieldedInitialDegreeTwoPhysicalFanProgram :
    Program (Input_fieldedDegreeTwoPhysicalFan R × (E × E)) (List PhysicalRootPort × E)
      (prodBitEncoding (fieldedNonzeroConnectedInputBits R) Scales) (prodBitEncoding Word_fieldedDegreeTwoPhysicalFan (Ledger G k)) := by
  let source := (fieldedInitialCheckerboardStepProgram R).fanout (fieldedInitialPhysicalRootVisitsProgram R)
  exact degreeTwoStepPhysicalFanProgram.comp ((associateRightProduct Step Words_fieldedDegreeTwoPhysicalFan Scales).comp (source.mapFirst Scales))

attribute [local irreducible] degreeTwoStepAnchorProgram fieldedEvenCheckerboardStepProgram
  fieldedInitialDegreeTwoPhysicalFanProgram

end SymPlGH.Record
