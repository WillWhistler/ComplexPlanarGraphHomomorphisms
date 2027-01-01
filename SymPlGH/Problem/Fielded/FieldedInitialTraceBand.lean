module

public import SymPlGH.Problem.Mixed.MixedTracePaidRows
public import SymPlGH.Problem.Fielded.FieldedCheckerboardInitialRoster
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Write all original paid trace rows from the fielded input

Each original selected and unopened face retains its computed black
visits and both directed host addresses. The trace graphs and
payments come from the same repeated cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeSourceOneRoster

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false)) (scale : P.field.K)

abbrev N_fieldedInitialTraceBand := natBitEncoding
abbrev FieldedInitialTraceBand.Visits := listBitEncoding checkerboardSocketPairBits
open FieldedInitialTraceBand
abbrev Unopened := listBitEncoding Visits
abbrev FieldedInitialTraceBand.Faces := prodBitEncoding Visits Unopened
abbrev FieldedInitialTraceBand.Roots (P : Presentation l r) := listBitEncoding (checkerboardInitialRootBits P)
abbrev FieldedInitialTraceBand.Owner (P : Presentation l r) := entrancePaidOwnerRowBits P
abbrev FieldedInitialTraceBand.Owners (P : Presentation l r) := listBitEncoding (Owner P)
abbrev Input_fieldedInitialTraceBand := FieldedNonzeroConnectedInput R
abbrev FieldedInitialTraceBand.X := fieldedNonzeroConnectedInputBits R

variable (base : Program (Input_fieldedInitialTraceBand (R := R)) ℕ X N_fieldedInitialTraceBand)

/-- Serialize all trace coupons in the original selected-first order,
using the same physical left host address base at each visit. -/
def fieldedInitialTraceBandProgram :
    Program (Input_fieldedInitialTraceBand (R := R)) (List (EntrancePaidOwnerRow P)) X (Owners P) := by
  let rows := (projectSecond fieldedCheckerboardInitialRowsBits (checkerboardInitialRosterBits P)).comp
    (fieldedCheckerboardInitialRosterProgram R)
  let owners := (projectSecond (prodBitEncoding (Roots P) (Roots P)) (prodBitEncoding Visits Faces)).comp rows
  let faces := (projectSecond Visits Faces).comp owners
  let selected := (projectFirst Visits Unopened).comp faces
  let unopened := (projectSecond Visits Unopened).comp faces
  let one := mixedTracePaidRowProgram cap scale
  exact (consFramedList (Owner P)).comp ((one.comp (base.fanout selected)).fanout
    ((retainedWordRow one).comp (base.fanout unopened)))

end SymPlGH.Record
