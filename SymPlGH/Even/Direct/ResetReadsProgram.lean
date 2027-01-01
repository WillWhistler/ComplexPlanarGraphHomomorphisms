module

public import SymPlGH.Even.Direct.NodeStartedProgram
public import SymPlGH.Even.Direct.Cut.CutSysPrograms3

/-!
# The reset reads of the ports as a program

Lemma 14.34 (the read of a label that a node starts continues its strand).

The reset positions of every port (`portResetsOf`: the read positions whose labels no node starts) are computed from a
program of the labels the nodes start, one port at a time, node by node (`resetsProgram`, `resetsProgram_run`): the
read positions of the port (`portReadsProgram`) filtered by the test of the read (`portReadProgram`) and of its label
(`resetLabProgram`) against the listed labels. A list holding, among the labels of the drawing, exactly the labels a
node starts gives the reset positions (`rdOf_resetsProgram`).

The flags of the tables at an index, the inputs of `nodeStartedProgram`, are programs when the first outputs read are
those of a fixed list of labels and the input read is the last input of one label (`headFreshAtProgram`, `lastInAtProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (filterWithProgram filterWithProgram_run)

/-! ## The reset positions of a port -/

/-- The encoding of a port with the context of the starts and a list of labels. -/
abbrev pRInB : BitEncoding ((ℕ × Bool) × SNC) := prodBitEncoding PB sNCB

/-- **The reset positions of a port**, input `(q, (ctx, ns))`: its read positions, kept when the position is a read
and its label is not listed. -/
def portResetsProgram : Program ((ℕ × Bool) × SNC) (List (ℕ × ℕ)) pRInB (listBitEncoding (prodBitEncoding NB NB)) :=
  let I := pRInB
  let q : Program _ (ℕ × Bool) I PB := projectFirst _ _
  let c : Program _ SCtx I sCtxB := (projectFirst _ _).comp (projectSecond _ _)
  let ns : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectSecond _ _).comp (projectSecond _ _)
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp c
  let sts : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectFirst _ _).comp ((projectSecond _ _).comp c)
  let lt : Program _ (List ℕ × List (ℕ × ℕ)) I (prodBitEncoding LNB tableB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp c))
  let n : Program _ ℕ I NB := portLenProgram.comp (q.fanout lt)
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let iJ : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ _)
  let rJ : Program ((ℕ × ℕ) × ((ℕ × Bool) × SNC)) ((ℕ × Bool) × SNC) J I := projectSecond _ _
  let test : Program _ Bool J BB :=
    andP (portReadProgram.comp ((q.comp rJ).fanout (iJ.fanout ((n.comp rJ).fanout (sts.comp rJ)))))
      (resetLabProgram.comp ((q.comp rJ).fanout (iJ.fanout ((n.comp rJ).fanout ((ts.comp rJ).fanout (ns.comp rJ))))))
  filterWithProgram (portReadsProgram.comp (q.fanout (sts.fanout lt))) test

/-- Running the port resets program returns the reset read positions of the port. -/
theorem portResetsProgram_run (q : ℕ × Bool) (c : SCtx) (ns : List StrandStart) :
    portResetsProgram.run (q, (c, ns)) =
      (readListAt (portLenT c q) q c.2.1).filter fun iv => portResetT c.1 c.2.1 ns q iv.1 (portLenT c q) := by
  obtain ⟨ts, sts, ⟨lens, tbl⟩, m⟩ := c
  simp only [portResetsProgram, filterWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, portReadsProgram_run, portLenProgram_run, andP_run, portReadProgram_run, resetLabProgram_run]
  rfl

/-- **The reset positions of the ports of a node**, input `(vertex, (ctx, ns))`. -/
def vertexResetsProgram : Program (MacroVertex × SNC) (List (List (ℕ × ℕ))) (prodBitEncoding vertB sNCB)
    (listBitEncoding (listBitEncoding (prodBitEncoding NB NB))) :=
  let I := prodBitEncoding vertB sNCB
  let ports : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp (projectFirst _ _)
  let ctx : Program _ SNC I sNCB := projectSecond _ _
  (mapFramedList portResetsProgram).comp ((attachRetainedToFramedList PB sNCB).comp (ports.fanout ctx))

/-- Running the program `vertexResetsProgram` on `(vtx, c)` returns `vtx.2.map fun q =>
portResetsProgram.run (q, c)`. -/
theorem vertexResetsProgram_run (vtx : MacroVertex) (c : SNC) :
    vertexResetsProgram.run (vtx, c) = vtx.2.map fun q => portResetsProgram.run (q, c) := by
  simp only [vertexResetsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  rfl

/-- **The reset positions of all ports of a state** (Lemma 14.34), node by node and port by port, from a
program of the labels the nodes start. -/
def resetsProgram (nsQ : Program MacroState (List StrandStart) macroStateBits (listBitEncoding sSB)) :
    Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
      (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))) :=
  let I := macroStateBits
  let verts : Program _ (List MacroVertex) I (listBitEncoding vertB) := (projectSecond tableB _).comp
      ((projectSecond _ _).comp (projectFirst _ _))
  (mapFramedList vertexResetsProgram).comp
    ((attachRetainedToFramedList vertB sNCB).comp (verts.fanout (sCtxProgram.fanout nsQ)))

/-- **The program of the reset positions computes them** from the listed labels. -/
theorem resetsProgram_run (nsQ : Program MacroState (List StrandStart) macroStateBits (listBitEncoding sSB))
    (p : MacroState) :
    (resetsProgram nsQ).run p = p.1.2.2.map fun vtx => vtx.2.map fun q =>
      (readList p q).filter fun iv => portResetL (nsQ.run p) p q iv.1 := by
  simp only [resetsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, sCtxProgram_run]
  refine List.map_congr_left fun vtx _ => ?_
  simp only [Function.comp_apply, vertexResetsProgram_run]
  refine List.map_congr_left fun q _ => ?_
  rw [portResetsProgram_run, portLenT_sCtxOf, readList_eq_readListAt]
  exact List.filter_congr fun iv _ => portResetT_label p (nsQ.run p) q iv.1

/-- **The reset positions of a port are read off the output of the program** (Lemma 14.34): when the program
lists, among the labels of the drawing, exactly the labels a node starts. -/
theorem rdOf_resetsProgram {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {NT : NodeTables R.signature} {Dd : ReplayDeco}
    (nsQ : Program MacroState (List StrandStart) macroStateBits (listBitEncoding sSB)) {p : MacroState}
    (hns : ∀ x lab, positionLabel p x = some lab → (lab ∈ nsQ.run p ↔ Dd.NodeStarted NT p lab))
    {v k : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    rdOf ((resetsProgram nsQ).run p) v k = portResetsOf NT Dd p v k := by
  have hk' : k < (p.1.2.2[v]'hv).2.length := by rw [← vertexAt_eq p hv]; exact hk
  unfold rdOf portResetsOf portReadsOf
  simp only [resetsProgram_run, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv,
    Option.map_some, Option.getD_some, List.getElem?_eq_getElem hk']
  rw [portOf_eq p hk]
  simp only [vertexAt_eq p hv]
  exact List.filter_congr fun iv _ => portResetL_eq hns _ iv.1

/-! ## The flags of the tables at an index -/

/-- **The flag of a first output at a label of a fixed list**, input `(l, ((m, m'), j))`: the output `j` of `m'` is the
first one and the label is listed. -/
def headFreshAtProgram (heads : List ℕ) : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB :=
  let I := flagAtB
  let l : Program _ ℕ I NB := projectFirst _ _
  let m' : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let j : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  andP (andP (equal.comp (j.fanout (constant I NB 0))) (lessThan.comp (j.fanout m'))) (memConst l heads)

/-- Under `heads`, running the program `headFreshAtProgram heads` on `(l, ((m, m'), j))` returns `(decide
(j = 0) && decide (j < m') && decide (l ∈ heads))`. -/
theorem headFreshAtProgram_run (heads : List ℕ) (l m m' j : ℕ) :
    (headFreshAtProgram heads).run (l, ((m, m'), j)) = (decide (j = 0) && decide (j < m') && decide (l ∈ heads)) := by
  simp [headFreshAtProgram, andP_run, equal_run, lessThan_run, memConst_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run]
  congr

/-- **The flag of the last input at one label**, input `(l, ((m, m'), j))`: the label is `l₀` and the input `j` is the
last of `m`. -/
def lastInAtProgram (l₀ : ℕ) : Program (ℕ × ((ℕ × ℕ) × ℕ)) Bool flagAtB BB :=
  let I := flagAtB
  let l : Program _ ℕ I NB := projectFirst _ _
  let m : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let j : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  andP (memConst l [l₀]) (equal.comp ((successor.comp j).fanout m))

/-- Running the program `lastInAtProgram l₀` on `(l, ((m, m'), j))` returns `(decide (l = l₀) && decide (j
+ 1 = m))`. -/
theorem lastInAtProgram_run (l₀ l m m' j : ℕ) :
    (lastInAtProgram l₀).run (l, ((m, m'), j)) = (decide (l = l₀) && decide (j + 1 = m)) := by
  simp [lastInAtProgram, andP_run, equal_run, successor_run, memConst_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

end SymPlGH.Record.Direct.CutGraph
