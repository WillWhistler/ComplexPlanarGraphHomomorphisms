module

public import SymPlGH.Even.Direct.Cut.CutStartsList
public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.LabelStartsProgram
public import SymPlGH.Even.Direct.Even.EvenRouteCompile

/-!
# The read positions of the ports as a program

Lemma 14.23 (the program has polynomial size and is computed in polynomial time; a start reader is
applied after the stored state, directly on the indicated letter) and Lemma 14.37.

The read positions of every port (`readList`) are computed from the representative starts (`labelStartsProgram`) and
the lengths of the words of the drawing (`lensProgram` on `drawingProgProgram`, read at the address table
`drawingAddrProgram`), one port at a time, node by node (`readsProgram`, `readsProgram_run`): no port is scanned. Also
the length of a port (`portLenProgram`) and the membership of a position of the drawing among the representative starts
(`memStartProgram`), which the program of the starting ends reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run

/-! ## The length of a port -/

/-- **The length of a port from the lengths of the drawing program** at its capped address table. -/
theorem portLen_eq_lens (p : MacroState) (q : ℕ × Bool) :
    (lensOf (drawingProg p)).getD (tableAddr (drawingAddrTable p) q.1) 0 = portLen p q := by
  rw [lensOf_getD, tableAddr_drawingAddrTable]
  unfold len portLen macroWord
  rw [← List.length_map Prod.fst, word_eraseDecorated, drawingProg_word_min]

/-- The context of the reads: the representative starts, the lengths of the drawing program and its address table. -/
abbrev RdCtx := List StrandStart × (List ℕ × List (ℕ × ℕ))

/-- The bit encoding of the read context. -/
abbrev rdCtxB : BitEncoding RdCtx := prodBitEncoding (listBitEncoding sSB) (prodBitEncoding LNB tableB)

/-- **The length of a port**, input `(q, (lens, table))`. -/
def portLenProgram : Program ((ℕ × Bool) × (List ℕ × List (ℕ × ℕ))) ℕ (prodBitEncoding PB (prodBitEncoding LNB tableB))
    NB :=
  let I := prodBitEncoding PB (prodBitEncoding LNB tableB)
  let e : Program _ ℕ I NB := (projectFirst NB BB).comp (projectFirst _ _)
  let lens : Program _ (List ℕ) I LNB := (projectFirst LNB tableB).comp (projectSecond _ _)
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond LNB tableB).comp (projectSecond _ _)
  (selectFramedListGetD NB 0).comp ((tableAddrProgram.comp (e.fanout tbl)).fanout lens)

/-- Running the program `portLenProgram` on `(q, (lens, tbl))` returns `lens.getD (tableAddr tbl
q.1) 0`. -/
@[simp] theorem portLenProgram_run (q : ℕ × Bool) (lens : List ℕ) (tbl : List (ℕ × ℕ)) :
    portLenProgram.run (q, (lens, tbl)) = lens.getD (tableAddr tbl q.1) 0 := by
  simp only [portLenProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    tableAddrProgram_run, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-! ## The reads of a port -/

/-- The read positions of a port of length `n` from a list of representative starts. -/
def readListAt (n : ℕ) (q : ℕ × Bool) (sts : List StrandStart) : List (ℕ × ℕ) :=
  sts.filterMap fun s => if s.1 = q.1 ∧ s.2 < n then some (if q.2 then n - 1 - s.2 else s.2, 1) else none

/-- The read list of a port is its read list at the labelled starts. -/
theorem readList_eq_readListAt (p : MacroState) (q : ℕ × Bool) :
    readList p q = readListAt (portLen p q) q (labelStarts p) := rfl

/-- **The read entry of a representative start at a port**, input `(s, (q, n))`. -/
def readEntryAtProgram : Program (StrandStart × ((ℕ × Bool) × ℕ)) (Option (ℕ × ℕ))
    (prodBitEncoding sSB (prodBitEncoding PB NB)) (optionBitEncoding (prodBitEncoding NB NB)) :=
  let I := prodBitEncoding sSB (prodBitEncoding PB NB)
  let s1 : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let s2 : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let e : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectFirst PB NB).comp (projectSecond _ _))
  let b : Program _ Bool I BB := (projectSecond NB BB).comp ((projectFirst PB NB).comp (projectSecond _ _))
  let n : Program _ ℕ I NB := (projectSecond PB NB).comp (projectSecond _ _)
  let pos : Program _ ℕ I NB := ifProgram b (subtract.comp ((subtract.comp (n.fanout (constant I NB 1))).fanout s2)) s2
  ifProgram (andP (eqP s1 e) (ltP s2 n)) ((optionSome (prodBitEncoding NB NB)).comp (pos.fanout (constant I NB 1)))
    (constant I _ none)

/-- Running the read entry program returns the read position of a start on the port, if any. -/
@[simp] theorem readEntryAtProgram_run (s : StrandStart) (q : ℕ × Bool) (n : ℕ) :
    readEntryAtProgram.run (s, (q, n)) =
      if s.1 = q.1 ∧ s.2 < n then some (if q.2 then n - 1 - s.2 else s.2, 1) else none := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨e, b⟩ := q
  simp only [readEntryAtProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andP_run, eqP_run, ltP_run, constant_run, subtract_run, optionSome_run]
  by_cases h1 : s1 = e <;> by_cases h2 : s2 < n <;> cases b <;> simp [h1, h2]

/-- **The read positions of a port of length `n`**, input `((q, n), sts)`. -/
def readListAtProgram : Program (((ℕ × Bool) × ℕ) × List StrandStart) (List (ℕ × ℕ))
    (prodBitEncoding (prodBitEncoding PB NB) (listBitEncoding sSB)) (listBitEncoding (prodBitEncoding NB NB)) :=
  let I := prodBitEncoding (prodBitEncoding PB NB) (listBitEncoding sSB)
  let qn : Program _ ((ℕ × Bool) × ℕ) I (prodBitEncoding PB NB) := projectFirst _ _
  let sts : Program _ (List StrandStart) I (listBitEncoding sSB) := projectSecond _ _
  (compactOptionFramedList (prodBitEncoding NB NB) (0, 0)).comp ((mapFramedList readEntryAtProgram).comp
    ((attachRetainedToFramedList sSB (prodBitEncoding PB NB)).comp (sts.fanout qn)))

/-- Running the program `readListAtProgram` on `((q, n), sts)` returns `readListAt n q sts`. -/
@[simp] theorem readListAtProgram_run (q : ℕ × Bool) (n : ℕ) (sts : List StrandStart) :
    readListAtProgram.run ((q, n), sts) = readListAt n q sts := by
  simp only [readListAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, compactOptionFramedList_run, List.map_map, readListAt]
  rw [List.filterMap_map]
  congr 1
  funext s
  simp [readEntryAtProgram_run]

/-- **The read positions of a port**, input `(q, (sts, (lens, table)))`. -/
def portReadsProgram : Program ((ℕ × Bool) × RdCtx) (List (ℕ × ℕ)) (prodBitEncoding PB rdCtxB)
    (listBitEncoding (prodBitEncoding NB NB)) :=
  let I := prodBitEncoding PB rdCtxB
  let q : Program _ (ℕ × Bool) I PB := projectFirst _ _
  let sts : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectFirst _ _).comp (projectSecond _ _)
  let lt : Program _ (List ℕ × List (ℕ × ℕ)) I (prodBitEncoding LNB tableB) :=
    (projectSecond _ _).comp (projectSecond _ _)
  readListAtProgram.comp ((q.fanout (portLenProgram.comp (q.fanout lt))).fanout sts)

/-- Running the program `portReadsProgram` on `(q, (sts, (lens, tbl)))` returns `readListAt
(lens.getD (tableAddr tbl q.1) 0) q sts`. -/
@[simp] theorem portReadsProgram_run (q : ℕ × Bool) (sts : List StrandStart) (lens : List ℕ)
    (tbl : List (ℕ × ℕ)) :
    portReadsProgram.run (q, (sts, (lens, tbl))) = readListAt (lens.getD (tableAddr tbl q.1) 0) q sts := by
  simp only [portReadsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    portLenProgram_run, readListAtProgram_run]

/-- **The read positions of the ports of a node**, input `(vertex, ctx)`. -/
def vertexReadsProgram : Program (MacroVertex × RdCtx) (List (List (ℕ × ℕ))) (prodBitEncoding vertB rdCtxB)
    (listBitEncoding (listBitEncoding (prodBitEncoding NB NB))) :=
  let I := prodBitEncoding vertB rdCtxB
  let ports : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp (projectFirst _ _)
  let ctx : Program _ RdCtx I rdCtxB := projectSecond _ _
  (mapFramedList portReadsProgram).comp ((attachRetainedToFramedList PB rdCtxB).comp (ports.fanout ctx))

/-- Running the program `vertexReadsProgram` on `(vtx, c)` returns `vtx.2.map fun q => readListAt
(c.2.1.getD (tableAddr c.2.2 q.1) 0) q c.1`. -/
@[simp] theorem vertexReadsProgram_run (vtx : MacroVertex) (c : RdCtx) :
    vertexReadsProgram.run (vtx, c) = vtx.2.map fun q => readListAt (c.2.1.getD (tableAddr c.2.2 q.1) 0) q c.1 := by
  obtain ⟨sts, lens, tbl⟩ := c
  simp only [vertexReadsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, portReadsProgram_run]

/-- The context of the reads of a state. -/
def rdCtxProgram : Program MacroState RdCtx macroStateBits rdCtxB :=
  labelStartsProgram.fanout ((lensProgram.comp drawingProgProgram).fanout drawingAddrProgram)

/-- Running the program `rdCtxProgram` on `p` returns `(labelStarts p, (lensOf (drawingProg p),
drawingAddrTable p))`. -/
theorem rdCtxProgram_run (p : MacroState) :
    rdCtxProgram.run p = (labelStarts p, (lensOf (drawingProg p), drawingAddrTable p)) := by
  simp only [rdCtxProgram, Program.fanout_run, Program.comp_run, labelStartsProgram_run, lensProgram_run,
    drawingProgProgram_run, drawingAddrProgram_run]
  rfl

/-- **The read positions of all ports of a state**, node by node and port by port (Lemma 14.34). -/
def readsProgram : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))) :=
  let I := macroStateBits
  let verts : Program _ (List MacroVertex) I (listBitEncoding vertB) := (projectSecond tableB _).comp
      ((projectSecond _ _).comp (projectFirst _ _))
  (mapFramedList vertexReadsProgram).comp ((attachRetainedToFramedList vertB rdCtxB).comp (verts.fanout rdCtxProgram))

/-- **The program of the reads computes the read lists of the ports.** -/
theorem readsProgram_run (p : MacroState) :
    readsProgram.run p = p.1.2.2.map fun vtx => vtx.2.map fun q => readList p q := by
  simp only [readsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, rdCtxProgram_run]
  refine List.map_congr_left fun vtx _ => ?_
  simp only [Function.comp_apply, vertexReadsProgram_run]
  refine List.map_congr_left fun q _ => ?_
  rw [readList_eq_readListAt, portLen_eq_lens]

end SymPlGH.Record.Direct.CutGraph
