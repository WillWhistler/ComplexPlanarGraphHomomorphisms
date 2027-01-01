module

public import SymPlGH.Problem.Qrim.QrimNumberedReturnAssembly
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Write the old paid pieces and the actual rim edges together

The same allocation is used by all three readers: the old row
cuts, the actual numbered lane endpoints and the ordered coupon
attachment pins. No old vertex needs readdressing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_qrimSkeletonEdges := natBitEncoding
abbrev QrimSkeletonEdges.Word := listBitEncoding N_qrimSkeletonEdges
open QrimSkeletonEdges
abbrev QrimSkeletonEdges.Wires := listBitEncoding qrimLaneEdgeBits
abbrev Rows_qrimSkeletonEdges := listBitEncoding qrimIssuedContactRowBits
abbrev QrimSkeletonEdges.Contacts := listBitEncoding qrimContactBits
abbrev QrimSkeletonEdges.Flanks := prodBitEncoding qrimLaneEdgeBits qrimLaneEdgeBits
abbrev QrimSkeletonEdges.Binary := listBitEncoding qrimBinaryOccurrenceBits

def qrimCouponLayout (oldVertices : ℕ) (issued : QrimNumberedVertices) : QrimCouponLayout :=
  ((oldVertices,issued.2),(oldVertices + issued.2.length,issued.1.2))

/-- The actual new column sites precede the four-cut blocks of
the active returns. -/
def qrimCouponLayoutProgram :
    Program (ℕ × QrimNumberedVertices) QrimCouponLayout
      (prodBitEncoding N_qrimSkeletonEdges qrimNumberedVerticesBits) qrimCouponLayoutBits := by
  let old := projectFirst N_qrimSkeletonEdges qrimNumberedVerticesBits
  let issued := projectSecond N_qrimSkeletonEdges qrimNumberedVerticesBits
  let columns := (projectSecond (prodBitEncoding Word Word) (listBitEncoding qrimPrivateSiteBits)).comp issued
  let returns := (projectSecond Word Word).comp
    ((projectFirst (prodBitEncoding Word Word) (listBitEncoding qrimPrivateSiteBits)).comp issued)
  let cutsStart := add.comp (old.fanout ((lengthFramedList qrimPrivateSiteBits).comp columns))
  exact (old.fanout columns).fanout (cutsStart.fanout returns)

theorem qrimCouponLayoutProgram_run (oldVertices : ℕ) (issued : QrimNumberedVertices) :
    qrimCouponLayoutProgram.run (oldVertices,issued) = qrimCouponLayout oldVertices issued := rfl

def flattenFlankPair : Program (QrimLaneEdge × QrimLaneEdge) (List QrimLaneEdge) Flanks Wires :=
  (consFramedList qrimLaneEdgeBits).comp
    ((projectFirst qrimLaneEdgeBits qrimLaneEdgeBits).fanout
      ((singletonFramedList qrimLaneEdgeBits).comp (projectSecond qrimLaneEdgeBits qrimLaneEdgeBits)))

def qrimLaneRowProgram :
    Program (ℕ × List QrimContact) (List QrimLaneEdge) qrimIssuedContactRowBits Wires := by
  let all := numberedQrimLaneEdgesProgram.comp (projectSecond N_qrimSkeletonEdges Contacts)
  let gaps := (projectFirst Wires (listBitEncoding Flanks)).comp all
  let flanks := (projectSecond Wires (listBitEncoding Flanks)).comp all
  let pairs := (flattenFramedList qrimLaneEdgeBits).comp ((mapFramedList flattenFlankPair).comp flanks)
  exact (appendFramedList qrimLaneEdgeBits).comp (gaps.fanout pairs)

private theorem qrimLaneRowProgram_run (row : ℕ × List QrimContact) :
    qrimLaneRowProgram.run row =
      (numberedQrimLaneEdgesProgram.run row.2).1 ++
        (numberedQrimLaneEdgesProgram.run row.2).2.flatMap (fun pair => [pair.1,pair.2]) := by
  simp [qrimLaneRowProgram,List.flatMap_def,flattenFlankPair]
  rfl

/-- Emit all the honest binary rows of the rim before installing
the fixed paid crossing interiors. -/
def qrimNumberedLaneOccurrencesProgram (paidQ : ℕ) :
    Program ((ℕ × List QrimPrivateWireSite) × List (ℕ × List QrimContact))
      (List QrimBinaryOccurrence) (prodBitEncoding qrimColumnAddressesBits Rows_qrimSkeletonEdges) Binary := by
  let layout := projectFirst qrimColumnAddressesBits Rows_qrimSkeletonEdges
  let rows := projectSecond qrimColumnAddressesBits Rows_qrimSkeletonEdges
  let perRow := (mapFramedList qrimLaneRowProgram).comp rows
  let lanes := (flattenFramedList qrimLaneEdgeBits).comp perRow
  exact (retainedWordRow (numberedQrimLaneEdgeProgram paidQ)).comp (layout.fanout lanes)

theorem qrimNumberedLaneOccurrencesProgram_run (paidQ : ℕ) (layout : ℕ × List QrimPrivateWireSite)
    (rows : List (ℕ × List QrimContact)) :
    (qrimNumberedLaneOccurrencesProgram paidQ).run (layout,rows) =
      (rows.flatMap (fun row =>
        (numberedQrimLaneEdgesProgram.run row.2).1 ++
          (numberedQrimLaneEdgesProgram.run row.2).2.flatMap (fun pair => [pair.1,pair.2]))).map
        (fun edge => (qrimColumnAddress layout edge.1,qrimColumnAddress layout edge.2,paidQ)) := by
  simp only [qrimNumberedLaneOccurrencesProgram,Program.comp_run,Program.fanout_run,retainedWordRow_run,
    projectFirst_run,projectSecond_run,flattenFramedList_run,mapFramedList_run,List.flatMap_def]
  rw [List.map_congr_left (fun row _ => qrimLaneRowProgram_run row)]
  exact List.map_congr_left (fun edge _ => numberedQrimLaneEdgeProgram_run paidQ layout edge)

def qrimNumberedCrossingRosterProgram :
    Program (QrimCouponLayout × List ℕ) (List (List ℕ))
      (prodBitEncoding qrimCouponLayoutBits Word) (listBitEncoding Word) :=
  retainedWordRow qrimNumberedCrossingPortsProgram

theorem qrimNumberedCrossingRosterProgram_run (layout : QrimCouponLayout) (darts : List ℕ) :
    qrimNumberedCrossingRosterProgram.run (layout,darts) =
      darts.map (fun d => qrimNumberedCrossingPortsProgram.run (layout,d)) := rfl

end SymPlGH.TwoSorted
