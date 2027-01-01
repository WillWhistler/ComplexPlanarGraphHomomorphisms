module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTemplate
public import SymPlGH.Problem.Entrance.EntranceSquarePaidPrefix
public import SymPlGH.Problem.Mixed.MixedTraceLiteralTemplate

/-!
# Write the original mixed trace with the exact repeated cap

Every visit pays for one fixed cap. The original black dart gives
the two physical host addresses in the mixed left shore. The input
contour reverses the complete forward visit word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeSourceOneRoster

abbrev N_mixedTracePaidRows := natBitEncoding
private abbrev U := unaryNatBitEncoding
abbrev Socket_mixedTracePaidRows := templateSocketBits
abbrev Sockets_mixedTracePaidRows := listBitEncoding Socket_mixedTracePaidRows
abbrev MixedTracePaidRows.Visit := checkerboardSocketPairBits
open MixedTracePaidRows
abbrev MixedTracePaidRows.Visits := listBitEncoding Visit
abbrev Input_mixedTracePaidRows := prodBitEncoding N_mixedTracePaidRows Visits

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))

def mixedTraceVisitProgram : Program (ℕ × CheckerboardSocketPair)
    (List TemplateSocket) (prodBitEncoding N_mixedTracePaidRows Visit) Sockets_mixedTracePaidRows := by
  let input := prodBitEncoding N_mixedTracePaidRows Visit
  let lane := projectFirst N_mixedTracePaidRows Visit
  let dart := (projectFirst N_mixedTracePaidRows _).comp (projectSecond N_mixedTracePaidRows Visit)
  let edge := divTwo.comp dart
  let host := add.comp (lane.fanout (add.comp (edge.fanout edge)))
  let tag := constant input boolBitEncoding false
  exact listFixedPrograms input Socket_mixedTracePaidRows [tag.fanout host,tag.fanout (add.comp (host.fanout (constant input N_mixedTracePaidRows 1)))]

def mixedTraceTemplateProgram : Program (ℕ × List CheckerboardSocketPair) (TemplateOccurrence P)
    Input_mixedTracePaidRows (templateOccurrenceBits P) := by
  let visits := projectSecond N_mixedTracePaidRows Visits
  let size := (framedListLengthUnary Visit).comp visits
  let graph := cap.input.repeatDiagramProgram.comp size
  let ports := (nativeFaceWirePortProgram cap).comp size
  let order := unaryRange.comp (addUnary.comp (size.fanout size))
  let addresses := (reverseFramedList Socket_mixedTracePaidRows).comp ((flattenFramedList Socket_mixedTracePaidRows).comp (retainedWordRow mixedTraceVisitProgram))
  exact graph.fanout (ports.fanout (order.fanout addresses))

def mixedTraceScaleProgram (scale : P.field.K) :
    Program (List CheckerboardSocketPair) P.field.K Visits (paidEntranceFieldBits P) := by
  let E := PlanarHom.Complexity.numberFieldEncoding P.field.planarHomBasis
  let factors := mapFramedList (constant Visit (paidEntranceFieldBits P) scale)
  let recode := PlanarHom.SourceListRecode.program E
  let multiply := Program.ofPolytime E.list.toFinEncoding (paidEntranceFieldBits P) List.prod
    (PlanarHom.MaterializedFieldListMachines.fp_product P.field.planarHomBasis)
  exact multiply.comp (recode.comp factors)

/-- Build the original trace's exact local template and its
per-visit field payment on the same occurrence word. -/
def mixedTracePaidRowProgram (scale : P.field.K) :
    Program (ℕ × List CheckerboardSocketPair) (EntrancePaidOwnerRow P) Input_mixedTracePaidRows (entrancePaidOwnerRowBits P) :=
  ((mixedTraceTemplateProgram cap).fanout ((mixedTraceScaleProgram scale).comp (projectSecond N_mixedTracePaidRows Visits))).fanout
    (constant Input_mixedTracePaidRows foldedOwnerVacuumRowBits (none,none))

end SymPlGH.Record
