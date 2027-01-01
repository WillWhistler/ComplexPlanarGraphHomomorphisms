module

public import SymPlGH.Problem.Degree.DegreeTwoPhysicalVisits
public import SymPlGH.Problem.Initial.InitialPhysicalRootVisits
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRootContour
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Splice the decorated root contours at their original flags

The two colours of geometric flags keep the precise splice sites.
Only black incidences and fringe leaves are physical COPY visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured

/-- A false tag names a geometric flag, and a true tag names a
physical fringe. The live corner table gives the flag's colour. -/
abbrev DecoratedRootSlot := Bool × ℕ

abbrev N_decoratedRootSplice := natBitEncoding
abbrev L_decoratedRootSplice := listBitEncoding N_decoratedRootSplice
abbrev DecoratedRootSplice.Slot := prodBitEncoding boolBitEncoding N_decoratedRootSplice
open DecoratedRootSplice
abbrev DecoratedRootSplice.Word := listBitEncoding Slot
abbrev Cut_decoratedRootSplice := prodBitEncoding Word N_decoratedRootSplice

/-- Project the decorated root to the literal live rotation flags. -/
def rootContourFlags (word : List DecoratedRootSlot) : List ℕ :=
  word.filterMap (fun p => if p.1 then none else some p.2)

/-- Keep the paid physical visits while the source control retains
the white flags that select future splice sites. -/
def physicalVisitsOfRootContourProgram :
    Program (List ℕ × List DecoratedRootSlot) (List PhysicalRootPort) (prodBitEncoding L_decoratedRootSplice Word) Word := by
  let input := prodBitEncoding L_decoratedRootSplice Word
  let localInput := prodBitEncoding input Slot
  let slot := projectSecond input Slot
  let black := (projectFirst L_decoratedRootSplice Word).comp (projectFirst input Slot)
  let fringe := (projectFirst boolBitEncoding N_decoratedRootSplice).comp slot
  let number := (projectSecond boolBitEncoding N_decoratedRootSplice).comp slot
  let index := (firstIndexFramedList N_decoratedRootSplice).comp (number.fanout black)
  let member := lessThan.comp (index.fanout ((lengthFramedList N_decoratedRootSplice).comp black))
  let keep : Program ((List ℕ × List DecoratedRootSlot) × DecoratedRootSlot) Bool localInput boolBitEncoding :=
    orBoolProgram.comp (fringe.fanout member)
  exact retainedFramedFilter input Slot (projectSecond L_decoratedRootSplice Word) keep

/-- The visits program lists the physical visits of a root contour. -/
theorem physicalVisitsOfRootContourProgram_exact (black : List ℕ) (word : List DecoratedRootSlot) :
    physicalVisitsOfRootContourProgram.run (black,word) = word.filter (fun p => p.1 || decide (p.2 ∈ black)) := by
  simp only [physicalVisitsOfRootContourProgram,retainedFramedFilter_run,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,orBoolProgram_run,lessThan_run,firstIndexFramedList_run,lengthFramedList_run,
    List.idxOf_lt_length_iff]

/-- Keep the relative order of the leading decoder interval while moving
the absolute base to the first surviving geometric flag. -/
def degreeTwoPhysicalSplicePrefixProgram :
    Program (List DecoratedRootSlot) (List DecoratedRootSlot) Word Word := by
  let tags := mapFramedList (projectFirst boolBitEncoding natBitEncoding)
  let cut := (firstIndexFramedList boolBitEncoding).comp ((constant Word boolBitEncoding false).fanout tags)
  let parts := (splitAtFramedList physicalRootPortBits).comp (cut.fanout (Program.identity Word))
  exact (appendFramedList physicalRootPortBits).comp
    (((projectSecond Word Word).fanout (projectFirst Word Word)).comp parts)

def cutRootContour : Program (List DecoratedRootSlot × ℕ) (List DecoratedRootSlot) Cut_decoratedRootSplice Word :=
  (degreeTwoPhysicalVisitsProgram Slot).comp
    (((constant N_decoratedRootSplice boolBitEncoding false).fanout (Program.identity N_decoratedRootSplice)).mapSecond Word)

/-- Join the two live opposite roots at their original cut flags.
The white-cut decoder prefix follows the retained active sector. -/
def degreeTwoDecoratedRootJoinProgram :
    Program ((List DecoratedRootSlot × ℕ) × (List DecoratedRootSlot × ℕ)) (List DecoratedRootSlot)
      (prodBitEncoding Cut_decoratedRootSplice Cut_decoratedRootSplice) Word :=
  (appendFramedList Slot).comp ((degreeTwoPhysicalSplicePrefixProgram.comp cutRootContour).parallel cutRootContour)

end SymPlGH.Record
