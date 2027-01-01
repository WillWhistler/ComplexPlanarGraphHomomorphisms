module

public import SymPlGH.Bridge.Numeric.NumericMapNamedCellRoute
public import SymPlGH.Source.Map.MapRootedAttachmentIncidence
public import SymPlGH.Source.Numeric.NumericWhiteBigonParallelContacts
public import SymPlGH.Source.Numeric.NumericSweptContactBook
public import SymPlGH.Problem.ParallelMidpointCuts
public import SymPlGH.Problem.Chronological.ChronologicalCutWordDirectory
public import SymPlGH.Problem.Numbered.NumberedRotationAlignment
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleForests
public import SymPlGH.Source.Numeric.NumericSweptContactInsert
public import SymPlGH.Source.Map.MapSweptContactInsert
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
/-!
# Subdivide a numbered cell cut at the original boundary midpoints

The cut addresses stay in route order. The directed gate retains
its original dart, while the subdivision's first arm is chosen
by the orientation of the original edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

/-- The input of the numbered cell cut subdivision: the numeric checkerboard map with its flags and
    the cut data. -/
abbrev NumberedCellCutInput := (NumericCheckerboardMap × List Bool) × ((ℕ × ℕ) × (List Bool × ℕ))
/-- The output of the numbered cell cut subdivision: the named cell route state and the swept
    contact output. -/
abbrev NumberedCellCutOutput := NamedCellRouteState × NumericSweptContactOutput

abbrev N_numberedCellCutSubdivision := natBitEncoding
abbrev B_numberedCellCutSubdivision := boolBitEncoding
abbrev IDs := listBitEncoding N_numberedCellCutSubdivision
abbrev NumberedCellCutSubdivision.Flags := listBitEncoding B_numberedCellCutSubdivision
open NumberedCellCutSubdivision
abbrev Maps_numberedCellCutSubdivision := numericCheckerboardMapBits
abbrev Row_numberedCellCutSubdivision := prodBitEncoding N_numberedCellCutSubdivision (prodBitEncoding N_numberedCellCutSubdivision N_numberedCellCutSubdivision)
abbrev NumberedCellCutSubdivision.Route := prodBitEncoding N_numberedCellCutSubdivision (listBitEncoding Row_numberedCellCutSubdivision)
abbrev NumberedCellCutSubdivision.Boundary := prodBitEncoding Maps_numberedCellCutSubdivision Flags
abbrev NumberedCellCutSubdivision.Ends := prodBitEncoding N_numberedCellCutSubdivision N_numberedCellCutSubdivision
abbrev NumberedCellCutSubdivision.Mark := prodBitEncoding Flags N_numberedCellCutSubdivision
abbrev Settings := prodBitEncoding Ends Mark
abbrev CutContext := prodBitEncoding IDs Mark

/-- The bit encoding of `NumberedCellCutInput`, as pairs of `Boundary` and `Settings`. -/
abbrev numberedCellCutInputEncoding : BitEncoding NumberedCellCutInput := prodBitEncoding Boundary Settings
/-- The bit encoding of `NumberedCellCutOutput`. -/
abbrev numberedCellCutOutputEncoding : BitEncoding NumberedCellCutOutput :=
  prodBitEncoding Route (prodBitEncoding (listBitEncoding numericSweptIssuedContactBits) Maps_numberedCellCutSubdivision)

def numberedCellContact (context : List ℕ × (List Bool × ℕ)) (entry : NamedCellBoundary) :
    NumericSweptContact :=
  (if context.2.1[entry.1]?.getD false then entry.1 else context.1[entry.1]?.getD 0,(entry.1,context.2.2))

def numberedCellContactProgram : Program ((List ℕ × (List Bool × ℕ)) × NamedCellBoundary)
    NumericSweptContact (prodBitEncoding CutContext Row_numberedCellCutSubdivision) numericSweptContactBits := by
  let context := projectFirst CutContext Row_numberedCellCutSubdivision
  let dart := (projectFirst N_numberedCellCutSubdivision Ends).comp (projectSecond CutContext Row_numberedCellCutSubdivision)
  let paired := (selectFramedListGetD N_numberedCellCutSubdivision 0).comp (dart.fanout ((projectFirst IDs Mark).comp context))
  let marks := (projectSecond IDs Mark).comp context
  let forward := (selectFramedListGetD B_numberedCellCutSubdivision false).comp (dart.fanout ((projectFirst Flags N_numberedCellCutSubdivision).comp marks))
  let source := (selectByBool N_numberedCellCutSubdivision).comp (forward.fanout (dart.fanout paired))
  exact source.fanout (dart.fanout ((projectSecond Flags N_numberedCellCutSubdivision).comp marks))

@[simp] theorem numberedCellContactProgram_run (context : List ℕ × (List Bool × ℕ))
    (entry : NamedCellBoundary) :
    numberedCellContactProgram.run (context,entry) = numberedCellContact context entry := by
  simp [numberedCellContactProgram,numberedCellContact]

def numberedCellCutRouteProgram :
    Program NumberedCellCutInput NamedCellRouteState numberedCellCutInputEncoding Route :=
  namedMapCellRouteProgram.comp
    ((projectFirst Boundary Settings).fanout ((projectFirst Ends Mark).comp (projectSecond Boundary Settings)))

def numberedCellCutContactsProgram :
    Program NumberedCellCutInput (List NumericSweptContact) numberedCellCutInputEncoding
      (listBitEncoding numericSweptContactBits) := by
  let source := projectFirst Boundary Settings
  let setting := projectSecond Boundary Settings
  let map := (projectFirst Maps_numberedCellCutSubdivision Flags).comp source
  let mark := (projectSecond Ends Mark).comp setting
  let context := ((projectSecond IDs IDs).comp map).fanout mark
  let events := (projectSecond N_numberedCellCutSubdivision (listBitEncoding Row_numberedCellCutSubdivision)).comp numberedCellCutRouteProgram
  exact (retainedWordRow numberedCellContactProgram).comp (context.fanout events)

/-- Compute the route and issue both new directed flags at every
numbered contact. The output retains the complete original route. -/
def numberedCellCutSubdivisionProgram : Program NumberedCellCutInput NumberedCellCutOutput
    numberedCellCutInputEncoding numberedCellCutOutputEncoding :=
  let map := (projectFirst Maps_numberedCellCutSubdivision Flags).comp (projectFirst Boundary Settings)
  numberedCellCutRouteProgram.fanout
    (numericWhiteBigonParallelContactProgram.comp (map.fanout numberedCellCutContactsProgram))

open PlanarHom MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing PlanarityLRRealization unitInterval

variable {V E : Type}
  {G : MultiGraph V E} {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)

attribute [local irreducible] namedMapCellRouteProgram

variable [Fintype E] [DecidableEq E]

end SymPlGH.Record
