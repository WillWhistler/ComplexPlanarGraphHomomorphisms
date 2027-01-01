module

public import SymPlGH.Bridge.Numeric.NumericRawPrimalTreeSelectedProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Choose a rooted tree from the marked original incidence row

The original undirected position is saved before selecting the inside
edges. The primal scan sees both directions of each retained occurrence.
Its selected records return to the saved position and direction.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured

/-- A marked edge of the original incidence row: an inside flag and the two end numbers. -/
abbrev BodyEdgeMark := Bool × (ℕ × ℕ)
/-- A directed occurrence of a retained edge: its row address and direction, and its two end
    numbers. -/
abbrev BodyTreeDart := (ℕ × Bool) × (ℕ × ℕ)
/-- A selected tree record: the row address of the edge and its direction. -/
abbrev BodyTreeRecord := ℕ × (ℕ × Bool)

abbrev N_numberedBodyTreeProgram := natBitEncoding
abbrev B_numberedBodyTreeProgram := boolBitEncoding
abbrev Flag_numberedBodyTreeProgram := prodBitEncoding N_numberedBodyTreeProgram B_numberedBodyTreeProgram
abbrev NumberedBodyTreeProgram.Ends := prodBitEncoding N_numberedBodyTreeProgram N_numberedBodyTreeProgram
open NumberedBodyTreeProgram
abbrev NumberedBodyTreeProgram.Darts := listBitEncoding (prodBitEncoding Flag_numberedBodyTreeProgram Ends)
abbrev Indexed_numberedBodyTreeProgram := prodBitEncoding N_numberedBodyTreeProgram (prodBitEncoding B_numberedBodyTreeProgram Ends)

/-- The bit encoding of `BodyEdgeMark`, as pairs of `B` and `Ends`. -/
abbrev bodyEdgeMarkBits : BitEncoding BodyEdgeMark := prodBitEncoding B_numberedBodyTreeProgram Ends
/-- The bit encoding of `BodyTreeRecord`, as pairs of `N` and `Flag`. -/
abbrev bodyTreeRecordBits : BitEncoding BodyTreeRecord := prodBitEncoding N_numberedBodyTreeProgram Flag_numberedBodyTreeProgram

/-- The directed rows retain the original address even after filtering. -/
def numberedBodyTreeDarts (marked : List BodyEdgeMark) : List BodyTreeDart :=
  let live := (marked.mapIdx fun i e => (i,e)).filter (fun p => p.2.1)
  live.map (fun p => ((p.1,true),p.2.2)) ++
    live.map (fun p => ((p.1,false),(p.2.2.2,p.2.2.1)))

noncomputable def printDirection (direction : Bool) :
    Program (ℕ × BodyEdgeMark) BodyTreeDart Indexed_numberedBodyTreeProgram (prodBitEncoding Flag_numberedBodyTreeProgram Ends) := by
  let mark := projectSecond N_numberedBodyTreeProgram bodyEdgeMarkBits
  let edge := (projectSecond B_numberedBodyTreeProgram Ends).comp mark
  let name := (projectFirst N_numberedBodyTreeProgram bodyEdgeMarkBits).fanout (constant Indexed_numberedBodyTreeProgram B_numberedBodyTreeProgram direction)
  have oriented : Program _ _ Indexed_numberedBodyTreeProgram Ends :=
    if direction then edge else (swapProduct N_numberedBodyTreeProgram N_numberedBodyTreeProgram).comp edge
  exact name.fanout oriented

private theorem printDirection_run (direction : Bool) (i : ℕ) (mark : BodyEdgeMark) :
    (printDirection direction).run (i,mark) = ((i,direction),if direction then mark.2 else (mark.2.2,mark.2.1)) := by
  rcases mark with ⟨active,before,after⟩
  cases direction <;> simp [printDirection]

/-- The polynomial-time program sending `marked` to `numberedBodyTreeDarts marked`. -/
noncomputable def numberedBodyTreeDartsProgram :
    Program (List BodyEdgeMark) (List BodyTreeDart) (listBitEncoding bodyEdgeMarkBits) Darts := by
  let marked := enumerateFramedList bodyEdgeMarkBits
  let keep := (projectFirst B_numberedBodyTreeProgram Ends).comp (projectSecond N_numberedBodyTreeProgram bodyEdgeMarkBits)
  let live := (filterFramedList keep).comp marked
  let forward := (mapFramedList (printDirection true)).comp live
  let backward := (mapFramedList (printDirection false)).comp live
  exact (appendFramedList (prodBitEncoding Flag_numberedBodyTreeProgram Ends)).comp (forward.fanout backward)

/-- Running `numberedBodyTreeDartsProgram` on `marked` returns `numberedBodyTreeDarts marked`. -/
@[simp] theorem numberedBodyTreeDartsProgram_run (marked : List BodyEdgeMark) :
    numberedBodyTreeDartsProgram.run marked = numberedBodyTreeDarts marked := by
  have filterRead : ((projectFirst B_numberedBodyTreeProgram Ends).comp (projectSecond N_numberedBodyTreeProgram bodyEdgeMarkBits)).run =
      (fun p : ℕ × BodyEdgeMark => p.2.1) := rfl
  have forward : (printDirection true).run = (fun p => ((p.1,true),p.2.2)) := by
    funext p
    rcases p with ⟨i,mark⟩
    exact printDirection_run true i mark
  have backward : (printDirection false).run = (fun p => ((p.1,false),(p.2.2.2,p.2.2.1))) := by
    funext p
    rcases p with ⟨i,mark⟩
    exact printDirection_run false i mark
  simp [numberedBodyTreeDartsProgram,numberedBodyTreeDarts,filterRead,forward,backward]

noncomputable def restoreOriginalBodyTreeDart :
    Program (List BodyTreeDart × (ℕ × ℕ)) BodyTreeRecord
      (prodBitEncoding Darts Ends) bodyTreeRecordBits := by
  let rows := projectFirst Darts Ends
  let record := projectSecond Darts Ends
  let child := (projectFirst N_numberedBodyTreeProgram N_numberedBodyTreeProgram).comp record
  let rank := (projectSecond N_numberedBodyTreeProgram N_numberedBodyTreeProgram).comp record
  let atRank := (selectFramedListGetD (prodBitEncoding Flag_numberedBodyTreeProgram Ends) ((0,false),(0,0))).comp (rank.fanout rows)
  exact child.fanout ((projectFirst Flag_numberedBodyTreeProgram Ends).comp atRank)

@[simp] theorem restoreOriginalBodyTreeDart_run (darts : List BodyTreeDart) (record : ℕ × ℕ) :
    restoreOriginalBodyTreeDart.run (darts,record) =
      (record.1,(darts[record.2]?.getD ((0,false),(0,0))).1) := by
  simp [restoreOriginalBodyTreeDart]

/-- The checked first-crossing scan writes the original directed
occurrence for each newly reached body site. -/
noncomputable def numberedBodyTreeProgram :
    Program (List BodyEdgeMark × ℕ) (List BodyTreeRecord)
      (prodBitEncoding (listBitEncoding bodyEdgeMarkBits) N_numberedBodyTreeProgram) (listBitEncoding bodyTreeRecordBits) := by
  let values := projectFirst (listBitEncoding bodyEdgeMarkBits) N_numberedBodyTreeProgram
  let root := projectSecond (listBitEncoding bodyEdgeMarkBits) N_numberedBodyTreeProgram
  let darts := numberedBodyTreeDartsProgram.comp values
  let ends := (mapFramedList (projectSecond Flag_numberedBodyTreeProgram Ends)).comp darts
  let selected := numericPrimalTreeSelectedProgram.comp (ends.fanout root)
  exact (retainedWordRow restoreOriginalBodyTreeDart).comp (darts.fanout selected)

/-- The old dart number and orientation are read at the selected
position in the actual scan. -/
theorem numberedBodyTreeProgram_run (marked : List BodyEdgeMark) (root : ℕ) :
    numberedBodyTreeProgram.run (marked,root) =
      (numericPrimalTreeSelectedProgram.run ((numberedBodyTreeDarts marked).map Prod.snd,root)).map
        (fun record => (record.1,((numberedBodyTreeDarts marked)[record.2]?.getD ((0,false),(0,0))).1)) := by
  have endpointRead : (projectSecond Flag_numberedBodyTreeProgram Ends).run = Prod.snd := rfl
  simp [numberedBodyTreeProgram,endpointRead]

end SymPlGH
