module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredClockNext
public import SymPlGH.Problem.BlackBigon.BlackBigonStackWordClosure
public import SymPlGH.Problem.BlackBigon.BlackBigonStackVisitCoordinates
/-!
# The computed black-bigon word and next chronological frame

The selected old host, its two typed group addresses, and the
written successor word all come from the same measured clock.
The old input names and word bounds suffice for this structural read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n births cuts : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {Q : Presentation l r} {native : ResiduePalette Q}
  {embed : Q.field.K →+* ℂ} {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource native false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow native}

abbrev Input_blackBigonComputedClock := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input_blackBigonComputedClock D) := x.val.val.val.val.graph
private abbrev source (x : Input_blackBigonComputedClock D) := publicBlockFaceMap (graph D x)
abbrev BlackBigonComputedClock.trace (x : Input_blackBigonComputedClock D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
open BlackBigonComputedClock

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  blackBigonMeasuredClockProgram blackBigonMeasuredClockStackProgram blackBigonStackReplayProgram
  blackBigonProjectedMarksProgram blackBigonOneStripFanProgram

/-- The typed word and strip frame at every address of the written clock. -/
structure BlackBigonClockWordFrame (written : BlackBigonStackFanRootOutput)
    (ports : ℕ → PortRow native) (sources : S → PlacedCheckerboardSource native false true lc rc embed) (one : S)
    (cuts : ℕ) where
  size : ℕ
  table : WordDag ℕ size
  births : ℕ
  directory : ℕ → NativeArchivedHostStrip table ports sources one
  addressed : written.1.1.1.1 = table.addressedWord
  trace : WordDag.EditTrace ℕ table births cuts
  registered : ∀ i < written.2.2.1.length, written.2.2.1[i]? = some (directory i).wordAddress.val
  corners : ∀ h ∈ written.2.1, h < size
  aligned : written.2.2.2.1.1.length = written.2.2.2.1.2.length

/-- Each registered packet is the literal native read of its word. -/
def BlackBigonClockWordFrame.TapePaid {written : BlackBigonStackFanRootOutput}
    (frame : BlackBigonClockWordFrame written ports sources one cuts)
    (L : CheckerboardEncoderControl native false lc embed) (V : CheckerboardEncoderControl native true rc embed)
    (letter : ℕ → NativeSourceOneSegment sources one) : Prop :=
  ∀ i < written.2.2.1.length,
    (NativeSourceOneSegment.tape L V letter frame.table).get (frame.directory i).wordAddress =
      (frame.directory i).sourceOneSegment

end SymPlGH.Record
