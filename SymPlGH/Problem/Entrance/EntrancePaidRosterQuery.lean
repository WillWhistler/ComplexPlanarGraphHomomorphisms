module

public import SymPlGH.Problem.Entrance.EntrancePaidRosterProgram

/-!
# Emit one legal entrance query and its field multiplier

The witness certifies the exact emitted layout. The program reads the
original paid rows and selected midpoint columns to print the graph,
all vertex marks, and the product of the original field factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev N_entrancePaidRosterQuery := natBitEncoding
abbrev EntrancePaidRosterQuery.Names := listBitEncoding templateSocketBits
open EntrancePaidRosterQuery
abbrev Key_entrancePaidRosterQuery := prodBitEncoding boolBitEncoding (prodBitEncoding N_entrancePaidRosterQuery N_entrancePaidRosterQuery)
abbrev EntrancePaidRosterQuery.Shared := prodBitEncoding (prodBitEncoding Names Names) Names
abbrev Rows_entrancePaidRosterQuery (P : Presentation l r) := listBitEncoding (paidEntranceTemplateBits P)

variable (write : Program (PrintedEntranceLabel × CompletedEntranceSharedPorts)
    (List (PaidEntranceTemplate P)) (prodBitEncoding Key_entrancePaidRosterQuery Shared) (Rows_entrancePaidRosterQuery P))

/-- Legality refers to precisely the same graph and marks that the
costed program emits, with all old and new shared names. -/
def LegalPaidEntranceRoster (x : EntrancePaidRosterInput P) : Prop :=
  NativeRailPlacement.Legal R ((paidEntranceLayoutProgram P write).run x).1

/-- Legal paid entrance inputs. -/
abbrev LegalPaidEntranceInput := {x : EntrancePaidRosterInput P // LegalPaidEntranceRoster R write x}

/-- The bit encoding of `LegalPaidEntranceInput R write`. -/
abbrev legalPaidEntranceInputBits : BitEncoding (LegalPaidEntranceInput R write) :=
  BitEncoding.restrict (entrancePaidRosterInputBits P) (LegalPaidEntranceRoster R write)

/-- Emit the base-palette query and the exact correction factor in
polynomial time. The geometric witness does not enter the input word. -/
def paidEntranceQueryProgram : Program (LegalPaidEntranceInput R write) (ResidueInput R × P.field.K)
    (legalPaidEntranceInputBits R write) (prodBitEncoding (residueInputBits R) (paidEntranceFieldBits P)) := by
  let layout := (paidEntranceLayoutProgram P write).restrictInput (predicate := LegalPaidEntranceRoster R write)
  let graph := (projectFirst nativeRailPlacementBits (paidEntranceFieldBits P)).comp layout
  let scale := (projectSecond nativeRailPlacementBits (paidEntranceFieldBits P)).comp layout
  let query := (NativeRailPlacement.queryProgram R).comp (graph.certifyOutput fun x => x.property)
  exact query.fanout scale

end SymPlGH.TwoSorted.NativeSourceOneRoster
