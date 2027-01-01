module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineOccurrenceGroupRow
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkFixedNonAffineRowsProgram

/-!
# Fixed numeric affine equation templates

The cyclic homomorphisms and targets belong to a fixed mathematical
palette certificate. Its ordered `(port, homomorphism index)` term lists
form a finite numeric table, compiled into the source-paid lookup
machine. The exact non-affine masks remove every non-affine coupon from
this affine table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate

abbrev N_finiteNetworkFixedAffineTemplateLookup := natBitEncoding
abbrev B_finiteNetworkFixedAffineTemplateLookup := boolBitEncoding
abbrev FiniteNetworkFixedAffineTemplateLookup.Term := prodBitEncoding N_finiteNetworkFixedAffineTemplateLookup N_finiteNetworkFixedAffineTemplateLookup
open FiniteNetworkFixedAffineTemplateLookup
abbrev FiniteNetworkFixedAffineTemplateLookup.Terms := listBitEncoding Term
abbrev FiniteNetworkFixedAffineTemplateLookup.Block := listBitEncoding Terms
abbrev FiniteNetworkFixedAffineTemplateLookup.SideTable := listBitEncoding Block
abbrev FiniteNetworkFixedAffineTemplateLookup.Label := prodBitEncoding B_finiteNetworkFixedAffineTemplateLookup N_finiteNetworkFixedAffineTemplateLookup

/-- Numeric term lists for every affine equation row of each physical
coupon, on both shores. -/
abbrev FiniteNetworkFixedAffineTemplateTables :=
  List (List (List (ℕ × ℕ))) ×
    List (List (List (ℕ × ℕ)))

/-- Total fixed-table lookup, returning no equations for a malformed
side/index pair. -/
def finiteNetworkFixedAffineTemplateAt
    (tables : FiniteNetworkFixedAffineTemplateTables)
    (sideLabel : Bool × ℕ) : List (List (ℕ × ℕ)) :=
  ((if sideLabel.1 then tables.2 else tables.1)[sideLabel.2]?).getD []

/-- Standard-TM2 lookup from one side-tagged palette coupon label to
its fixed numeric affine equation templates. -/
noncomputable def finiteNetworkFixedAffineTemplateLookupProgram
    (tables : FiniteNetworkFixedAffineTemplateTables) :
    Program (Bool × ℕ) (List (List (ℕ × ℕ)))
      Label Block := by
  let fixed : Program _ FiniteNetworkFixedAffineTemplateTables
      Label (prodBitEncoding SideTable SideTable) :=
    constant Label (prodBitEncoding SideTable SideTable) tables
  let side : Program _ Bool Label B_finiteNetworkFixedAffineTemplateLookup := projectFirst B_finiteNetworkFixedAffineTemplateLookup N_finiteNetworkFixedAffineTemplateLookup
  let index : Program _ ℕ Label N_finiteNetworkFixedAffineTemplateLookup := projectSecond B_finiteNetworkFixedAffineTemplateLookup N_finiteNetworkFixedAffineTemplateLookup
  let left : Program _ (List (List (List (ℕ × ℕ))))
      Label SideTable :=
    (projectFirst SideTable SideTable).comp fixed
  let right : Program _ (List (List (List (ℕ × ℕ))))
      Label SideTable :=
    (projectSecond SideTable SideTable).comp fixed
  let chosen : Program _ (List (List (List (ℕ × ℕ))))
      Label SideTable :=
    (selectByBool SideTable).comp
      (side.fanout (right.fanout left))
  exact (selectFramedListGetD Block []).comp
    (index.fanout chosen)

/-- The template lookup program reads the affine template of a side label. -/
@[simp] theorem finiteNetworkFixedAffineTemplateLookupProgram_run
    (tables : FiniteNetworkFixedAffineTemplateTables)
    (sideLabel : Bool × ℕ) :
    (finiteNetworkFixedAffineTemplateLookupProgram tables).run
      sideLabel = finiteNetworkFixedAffineTemplateAt tables sideLabel := by
  simp [finiteNetworkFixedAffineTemplateLookupProgram,
    finiteNetworkFixedAffineTemplateAt]

end SymPlGH.Bridge
