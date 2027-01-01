module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredClock
public import SymPlGH.Problem.Black.BlackProjectedFaceSuccessor

/-!
# The numbered tag-one clock reads its actual resolved host

The retirement index selects the two original marked flags in the
resolved inverse face. The measured clock retains the receipt of
that one stack replay.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input D) := x.val.val.val.val.graph
private abbrev source (x : Input D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonMeasuredClockStackProgram projectedLiveHostRetirementProgram blackBigonStackReplayProgram

end SymPlGH.Record
