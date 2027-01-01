module

public import SymPlGH.Problem.BlackBigon.BlackBigonSeamReplay

/-!
# Read the exact original paths and the emitted black seam

The other flag remains a bare factor. The normalized row uses
the same stored strip word at both of its new visit addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeFringeEntry

/-- Both original flag paths of the same resolved host. -/
structure BlackBigonControlPaths (step : FieldedCheckerboardStep) (host : ProjectedHostTree) where
  first : ProjectedHostCornerContext
  second : ProjectedHostCornerContext
  firstRead : projectedHostCornerLookupProgram.run
    ((blackBigonProjectedMarksProgram.run step).1,host.postorder) = some first.code
  secondRead : projectedHostCornerLookupProgram.run
    ((blackBigonProjectedMarksProgram.run step).2,host.postorder) = some second.code
  firstPlaced : host = first.atMark (blackBigonProjectedMarksProgram.run step).1
  secondPlaced : host = second.atMark (blackBigonProjectedMarksProgram.run step).2

namespace BlackBigonControlPaths

variable {step : FieldedCheckerboardStep} {host : ProjectedHostTree} (paths : BlackBigonControlPaths step host)

/-- The path that crosses the enclosing strip. -/
def wrapped (firstWrapped : Bool) : ProjectedHostCornerContext :=
  if firstWrapped then paths.first else paths.second

/-- The other path, which stays at a bare factor during this split. -/
def opposite (firstWrapped : Bool) : ProjectedHostCornerContext :=
  if firstWrapped then paths.second else paths.first

end BlackBigonControlPaths

end SymPlGH.Record
