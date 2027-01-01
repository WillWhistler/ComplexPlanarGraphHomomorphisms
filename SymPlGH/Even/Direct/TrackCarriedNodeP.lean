module

public import SymPlGH.Even.Direct.TrackCarriedLeafP
public import SymPlGH.Even.Direct.TrackCarriedNodes

/-!
# The positions carried at the nodes and their members as programs

See Lemmas 14.34 and 14.36. At every node of a
state the carried positions and their members (`TrackNodeTables.carried`, `TrackNodeTables.reads`) are computed from
the state and a bound on the cuts of its circles (`trackCarriedProgram`, `trackReadsProgram`), node by node (`vertexCarriedProgram`,
`vertexReadsP`): at a coupon node the occurrences at the places of its ports, below a bound on its ports
(`couponCarriedProgram`, `couponReadsProgram`); at an owner those of its recipe (`ownerCarriedProgram`, `ownerReadsProgram`); then the letters
of the strand starts at its ports, under the variables after those of the expression of the node, read off the tables
of the expressions (`startsCarriedProgram`, `startReadsProgram`, `nodeCTokensWP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB TB LNB tableB sSB UB MSB occB occAtProgram occAtProgram_run
  tableAddr tableAddrProgram tableAddrProgram_run ifProgram ifProgram_run optCase optCase_run kindProgram memRow memRow_run
  NodeTablePrograms nilProgram)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run enumProgram enumProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run appP appP_run)
open SymPlGH.Record.Direct.TrackW (ExprTables exprTablesBits raProgram raProgram_run winsProgram winsProgram_run nodesP nodesP_run spinesProgram
  spinesProgram_run cutsP cutsP_run addrProgram addrProgram_run couponNodeWP couponNodeWP_run ownerTokensWP ownerTokensWP_run
  nodeExprCW NodeWindowPrograms)
open SymPlGH.Record.Direct.DerivedProg (verticesP verticesP_run wrapperAddr_program)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Ports and starts from the context of the runs -/

section Ports

/-- The occurrence at a place of the word of the wrapper of a ribbon, input `((e, j), ctx)` (`occRawT`). -/
def occRawProgram : Program ((ℕ × ℕ) × RunsCtx) (ℕ × Bool) (prodBitEncoding (prodBitEncoding NB NB) runsCtxB) occB :=
  let I := prodBitEncoding (prodBitEncoding NB NB) runsCtxB
  let e : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let j : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let c : Program _ RunsCtx I runsCtxB := projectSecond _ _
  (optionGetD occB (0, false)).comp
    (occAtProgram.comp ((rcPs c).fanout ((tableAddrProgram.comp (e.fanout (rcWtab c))).fanout j)))

/-- Running the program `occRawProgram` on `(s, c)` returns `occRawT c s.1 s.2`. -/
theorem occRawProgram_run (s : ℕ × ℕ) (c : RunsCtx) : occRawProgram.run (s, c) = occRawT c s.1 s.2 := by
  obtain ⟨e, j⟩ := s
  simp only [occRawProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, rcPs_run,
    rcWtab_run, tableAddrProgram_run, occAtProgram_run, optionGetD_run]
  rfl

/-- The raw occurrence from the context is the occurrence of the ribbon. -/
theorem occRawT_ctx (S : List StrandStart) (p : MacroState) (e j : ℕ) :
    occRawT (runsCtxOf S p) e j = (ribOccs p e).getD j (0, false) := by
  unfold occRawT
  have ha : tableAddr (runsCtxOf S p).2.2.2.2.2 e = wrapperAddr p e := (wrapperAddr_program p ▸ rfl)
  have hps : (runsCtxOf S p).2.2.2.1 = ribbonShadow p := rfl
  rw [ha, hps]
  simp only [List.getD_eq_getElem?_getD, ribOccs]

/-- The port of a strand start from the context: its ribbon, in the orientation of its occurrence. -/
def startPortT (c : RunsCtx) (s : StrandStart) : ℕ × Bool := (s.1, (occRawT c s.1 s.2).2)

/-- The place of a strand start on its port, from the context. -/
def startPlaceT (c : RunsCtx) (s : StrandStart) : ℕ :=
  if (occRawT c s.1 s.2).2 then occCountT c (startPortT c s) - 1 - s.2 else s.2

/-- The start port from the context is the start port. -/
theorem startPortT_ctx (S : List StrandStart) (p : MacroState) (s : StrandStart) :
    startPortT (runsCtxOf S p) s = startPort p s := by
  unfold startPortT startPort startOcc
  rw [occRawT_ctx]

/-- The start place from the context is the start place. -/
theorem startPlaceT_ctx (S : List StrandStart) (p : MacroState) (s : StrandStart) :
    startPlaceT (runsCtxOf S p) s = startPlace p s := by
  unfold startPlaceT startPlace startOcc
  rw [occRawT_ctx, occCountT_ctx]
  rfl

/-- The index of a port in a row, as a program. -/
def idxOfPortProgram {I : Type} {eI : BitEncoding I} (x : Program I (ℕ × Bool) eI PB)
    (l : Program I (List (ℕ × Bool)) eI RB) :
    Program I ℕ eI NB :=
  (firstIndexFramedList PB).comp (x.fanout l)

/-- Running the program `idxOfPortProgram x l` on `i` returns `(l.run i).idxOf (x.run i)`. -/
@[simp] theorem idxOfPortProgram_run {I : Type} {eI : BitEncoding I} (x : Program I (ℕ × Bool) eI PB)
    (l : Program I (List (ℕ × Bool)) eI RB) (i : I) : (idxOfPortProgram x l).run i = (l.run i).idxOf (x.run i) := by
  simp [idxOfPortProgram]

/-- **The decorated letters of the occurrences at the ports of a coupon node**, below a bound, from the context. -/
def couponRefsT (Bc : ℕ) (c : RunsCtx) (row : List (ℕ × Bool)) : List (ℕ × ℕ × Bool) :=
  row.flatMap fun q => (rangeBelow Bc (occCountT c q)).map fun j => ((occT c q j).1, 0, (occT c q j).2)

/-- **The positions carried at a coupon node from the context**, under consecutive variables from `1`. -/
def couponCarriedT (Bc : ℕ) (c : RunsCtx) (row : List (ℕ × Bool)) : List ((ℕ × ℕ × Bool) × ℕ) :=
  (couponRefsT Bc c row).mapIdx fun j x => (x, 1 + j)

/-- **The positions carried at a coupon node**, input `(row, ctx)` (`couponCarriedT`). -/
def couponCarriedProgram (Bc : ℕ) :
    Program (List (ℕ × Bool) × RunsCtx) (List ((ℕ × ℕ × Bool) × ℕ)) (prodBitEncoding RB runsCtxB) entryLB :=
  let I := prodBitEncoding RB runsCtxB
  let c : Program _ RunsCtx I runsCtxB := projectSecond _ _
  let J := prodBitEncoding PB I
  let K := prodBitEncoding NB J
  let oc : Program (ℕ × ((ℕ × Bool) × (List (ℕ × Bool) × RunsCtx))) (ℕ × Bool) K occB :=
    portOccProgram.comp ((entProgram NB).fanout ((inProgram (entProgram PB)).fanout (inProgram (inProgram c))))
  let refs : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding cellBits) :=
    flatMapWithProgram (projectFirst RB runsCtxB) (mapWithProgram (rangeBelowProgram Bc (occCountProgram.comp ((entProgram PB).fanout (inProgram c))))
      (((projectFirst NB BB).comp oc).fanout ((natProgram 0).fanout ((projectSecond NB BB).comp oc))))
  mapWithProgram (enumProgram refs) ((sndK (entProgram _)).fanout (addP (natProgram 1) (fstK (entProgram _))))

/-- Running the program `couponCarriedProgram Bc` on `(row, c)` returns `couponCarriedT Bc c row`. -/
theorem couponCarriedProgram_run (Bc : ℕ) (row : List (ℕ × Bool)) (c : RunsCtx) :
    (couponCarriedProgram Bc).run (row, c) = couponCarriedT Bc c row := by
  simp only [couponCarriedProgram, mapWithProgram_run, enumProgram_run, flatMapWithProgram_run, rangeBelowProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, occCountProgram_run, portOccProgram_run,
    natProgram_run, sndK_run, fstK_run, addP_run]
  rw [CompileProg.map_mapIdx_pair]
  rfl

/-- **The member reads at the ports of a coupon node from the context**: the end of the node at every place of every
port, below a bound. -/
def couponReadsT (Bc : ℕ) (c : RunsCtx) (v : ℕ) (row : List (ℕ × Bool)) : List MemberRead :=
  (row.mapIdx fun k q => (k, q)).flatMap fun kq =>
    (rangeBelow Bc (portLenT c.2.2.1 kq.2)).map fun i => MemberRead.at (.term v kq.1 i) .one

/-- **The member reads at the ports of a coupon node**, input `((v, row), ctx)` (`couponReadsT`). -/
def couponReadsProgram (Bc : ℕ) :
    Program ((ℕ × List (ℕ × Bool)) × RunsCtx) (List MemberRead) (prodBitEncoding (prodBitEncoding NB RB) runsCtxB)
      readLB :=
  let I := prodBitEncoding (prodBitEncoding NB RB) runsCtxB
  let v : Program _ ℕ I NB := (projectFirst NB RB).comp (projectFirst _ _)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond NB RB).comp (projectFirst _ _)
  let c : Program _ RunsCtx I runsCtxB := projectSecond _ _
  let lt : Program _ (List ℕ × List (ℕ × ℕ)) I (prodBitEncoding LNB tableB) :=
    (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (rcSc c)))
  let J := prodBitEncoding (prodBitEncoding NB PB) I
  let kq : Program ((ℕ × (ℕ × Bool)) × _) (ℕ × (ℕ × Bool)) J (prodBitEncoding NB PB) := entProgram _
  flatMapWithProgram (enumProgram row) (mapWithProgram (rangeBelowProgram Bc (portLenProgram.comp ((sndK kq).fanout (inProgram lt))))
    (atReadProgram (termEndProgram (inProgram (inProgram v)) (inProgram (fstK kq)) (entProgram NB)) oneAccProgram))

/-- Running the program `couponReadsProgram Bc` on `((v, row), c)` returns `couponReadsT Bc c v row`. -/
theorem couponReadsProgram_run (Bc v : ℕ) (row : List (ℕ × Bool)) (c : RunsCtx) :
    (couponReadsProgram Bc).run ((v, row), c) = couponReadsT Bc c v row := by
  obtain ⟨st, S, ⟨ts, sts, ⟨lens, tbl⟩, L⟩, ps, lns, wt⟩ := c
  simp only [couponReadsProgram, flatMapWithProgram_run, enumProgram_run, mapWithProgram_run, rangeBelowProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, sndK_run, fstK_run,
    portLenProgram_run, rcSc_run, atReadProgram_run, termEndProgram_run, oneAccProgram_run]
  rfl

/-- **The positions carried by the read layers of a node from the context**: the letters of the strand starts of the
context at its ports, under consecutive variables from `base`. -/
def startsCarriedT (c : RunsCtx) (row : List (ℕ × Bool)) (base : ℕ) : List ((ℕ × ℕ × Bool) × ℕ) :=
  (c.2.1.filter fun s => decide (startPortT c s ∈ row)).mapIdx fun k s =>
    (((occRawT c s.1 s.2).1, 0, false), base + k)

/-- **The positions carried by the read layers of a node**, input `((row, base), ctx)` (`startsCarriedT`). -/
def startsCarriedProgram :
    Program ((List (ℕ × Bool) × ℕ) × RunsCtx) (List ((ℕ × ℕ × Bool) × ℕ)) (prodBitEncoding (prodBitEncoding RB NB)
      runsCtxB) entryLB :=
  let I := prodBitEncoding (prodBitEncoding RB NB) runsCtxB
  let row : Program _ (List (ℕ × Bool)) I RB := (projectFirst RB NB).comp (projectFirst _ _)
  let base : Program _ ℕ I NB := (projectSecond RB NB).comp (projectFirst _ _)
  let c : Program _ RunsCtx I runsCtxB := projectSecond _ _
  let J := prodBitEncoding sSB I
  let s : Program (StrandStart × _) StrandStart J sSB := entProgram sSB
  let occ : Program (StrandStart × _) (ℕ × Bool) J occB := occRawProgram.comp (s.fanout (inProgram c))
  let port : Program (StrandStart × _) (ℕ × Bool) J PB := ((projectFirst NB NB).comp s).fanout
    ((projectSecond NB BB).comp occ)
  let sel : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    filterWithProgram (rcSts c) (memRow.comp (port.fanout (inProgram row)))
  let K := prodBitEncoding (prodBitEncoding NB sSB) I
  let ks : Program ((ℕ × StrandStart) × _) (ℕ × StrandStart) K (prodBitEncoding NB sSB) := entProgram _
  let occ2 : Program ((ℕ × StrandStart) × _) (ℕ × Bool) K occB := occRawProgram.comp ((sndK ks).fanout (inProgram c))
  mapWithProgram (enumProgram sel) ((((projectFirst NB BB).comp occ2).fanout ((natProgram 0).fanout (constant K BB false))).fanout
    (addP (inProgram base) (fstK ks)))

/-- Running the program `startsCarriedProgram` on `((row, base), c)` returns `startsCarriedT c row base`. -/
theorem startsCarriedProgram_run (row : List (ℕ × Bool)) (base : ℕ) (c : RunsCtx) :
    startsCarriedProgram.run ((row, base), c) = startsCarriedT c row base := by
  simp only [startsCarriedProgram, mapWithProgram_run, enumProgram_run, filterWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, occRawProgram_run, memRow_run, rcSts_run, sndK_run, fstK_run,
    natProgram_run, constant_run, addP_run]
  rw [CompileProg.map_mapIdx_pair]
  rfl

/-- **The member reads of the read layers of a node from the context**: the exposed ends at the places of the strand
starts of the context at its ports. -/
def startReadsT (c : RunsCtx) (v : ℕ) : List MemberRead :=
  (c.2.1.filter fun s => decide (startPortT c s ∈ (vertexAt c.1 v).2)).map fun s =>
    MemberRead.at (vertexEndT c v ((vertexAt c.1 v).2.idxOf (startPortT c s)) (startPlaceT c s)) .one

/-- **The member reads of the read layers of a node**, input `(v, ctx)` (`startReadsT`). -/
def startReadsProgram : Program (ℕ × RunsCtx) (List MemberRead) (prodBitEncoding NB runsCtxB) readLB :=
  let I := prodBitEncoding NB runsCtxB
  let v : Program _ ℕ I NB := projectFirst NB runsCtxB
  let c : Program _ RunsCtx I runsCtxB := projectSecond NB runsCtxB
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp
    ((selectFramedListGetD macroVertexBits (.inl 0, [])).comp (v.fanout (verticesP.comp (rcSt c))))
  let J := prodBitEncoding sSB I
  let s : Program (StrandStart × _) StrandStart J sSB := entProgram sSB
  let occ : Program (StrandStart × _) (ℕ × Bool) J occB := occRawProgram.comp (s.fanout (inProgram c))
  let port : Program (StrandStart × _) (ℕ × Bool) J PB := ((projectFirst NB NB).comp s).fanout
    ((projectSecond NB BB).comp occ)
  let place : Program (StrandStart × _) ℕ J NB := ifProgram ((projectSecond NB BB).comp occ)
    (subP (subP (occCountProgram.comp (port.fanout (inProgram c))) (natProgram 1)) ((projectSecond NB NB).comp s))
    ((projectSecond NB NB).comp s)
  let sel : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    filterWithProgram (rcSts c) (memRow.comp (port.fanout (inProgram row)))
  mapWithProgram sel (atReadProgram (vertexEndProgram.comp (((inProgram v).fanout (idxOfPortProgram port (inProgram row))).fanout
    (place.fanout (port.fanout (inProgram c))))) oneAccProgram)

/-- Running the program `startReadsProgram` on `(v, c)` returns `startReadsT c v`. -/
theorem startReadsProgram_run (v : ℕ) (c : RunsCtx) : startReadsProgram.run (v, c) = startReadsT c v := by
  have hvtx : c.1.1.2.2[v]?.getD (.inl 0, []) = vertexAt c.1 v := by
    unfold vertexAt
    rw [List.getD_eq_getElem?_getD]
  simp only [startReadsProgram, mapWithProgram_run, filterWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, occRawProgram_run, memRow_run, rcSts_run, rcSt_run, verticesP_run,
    selectFramedListGetD_run, hvtx, atReadProgram_run, oneAccProgram_run, idxOfPortProgram_run, ifProgram_run, subP_run, natProgram_run,
    occCountProgram_run]
  unfold startReadsT startPortT startPlaceT
  refine List.map_congr_left fun s _ => ?_
  rw [vertexEndProgram_run]
  rfl

end Ports

/-! ## The forms of the nodes -/

section Forms

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (b : ℕ)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl Bc : ℕ)

/-- **The positions carried by an owner from the context** (as `ownerCarriedProgram`). -/
def ownerCarriedT (c : CarCtx) (r : Recipe) : List ((ℕ × ℕ × Bool) × ℕ) :=
  (List.range (leafToks r).length).flatMap fun k =>
    leafCarriedK NT.listOne tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c)
      (fun x => lkP.run (c.1.1, x)) b (leafExpr ((leafToks r).getD k (0, 0, 0, 0)))
      (((leafToks r).take k).map (nvTokC NT b c)).sum

/-- **The member reads of an owner from the context** (as `ownerReadsProgram`). -/
def ownerReadsT (c : CarCtx) (r : Recipe) : List MemberRead :=
  (leafToks r).flatMap fun t =>
    leafReadsK NT.listOne tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c) b (leafExpr t)

/-- **The member reads at a node from the context**: those of a coupon node or of an owner, then those of its read
layers. -/
def vertexReadsT (c : CarCtx) (v : ℕ) : List MemberRead :=
  (match (vertexAt c.1.1 v).1 with
    | .inl _ => couponReadsT Bc c.1 v (vertexAt c.1.1 v).2
    | .inr r => ownerReadsT NT b heads tl c r) ++
  startReadsT c.1 v

variable (Q : NodeWindowPrograms NT b)

/-- **The positions carried at a node from the context**: those of a coupon node or of an owner, then those of its read
layers after the variables of its expression at the tables. -/
def vertexCarriedT (c : CarCtx) (v : ℕ) : List ((ℕ × ℕ × Bool) × ℕ) :=
  (match (vertexAt c.1.1 v).1 with
    | .inl _ => couponCarriedT Bc c.1 (vertexAt c.1.1 v).2
    | .inr r => ownerCarriedT NT b lkP heads tl c r) ++
  startsCarriedT c.1 (vertexAt c.1.1 v).2 (nVars (nodeExprCW NT Q c.2.1 (vertexAt c.1.1 v)))

end Forms

/-! ## The nodes -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl Bc : ℕ)

/-- **The tokens of the expression of a node at the tables, before its reads**, input `(tables, node)`
(`nodeExprCW`). -/
def nodeCTokensWP :
    Program (ExprTables × MacroVertex) (List CToken) (prodBitEncoding exprTablesBits macroVertexBits) TB :=
  let I := prodBitEncoding exprTablesBits macroVertexBits
  let et : Program _ ExprTables I exprTablesBits := projectFirst _ _
  let v : Program _ MacroVertex I macroVertexBits := projectSecond _ _
  let kinds : Program _ (Option ℕ × Option Recipe) I _ := kindProgram.comp ((projectFirst _ RB).comp v)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp v
  optCase ((projectFirst _ _).comp kinds) 0
    (couponNodeWP P Q (entProgram NB) (inProgram row) (inProgram (winsProgram et)) (inProgram (addrProgram et)))
    (optCase ((projectSecond _ _).comp kinds) (.identity 0)
      (ownerTokensWP P Q (entProgram exprBits) (inProgram (raProgram et)) (inProgram (winsProgram et)) (inProgram (nodesP et)) (inProgram (spinesProgram et))
        (inProgram (cutsP et)))
      nilProgram)

/-- Running the program `nodeCTokensWP P Q` on `(et, v)` returns `(nodeExprCW NT Q et v).tokens`. -/
theorem nodeCTokensWP_run (et : ExprTables) (v : MacroVertex) :
    (nodeCTokensWP P Q).run (et, v) = (nodeExprCW NT Q et v).tokens := by
  obtain ⟨kind, row⟩ := v
  simp only [nodeCTokensWP]
  rw [optCase_run]
  cases kind with
  | inl l =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run]
      rw [couponNodeWP_run]
      simp only [entProgram_run, inProgram_run, Program.comp_run, projectSecond_run, winsProgram_run, addrProgram_run, projectFirst_run]
      rfl
  | inr recipe =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run]
      rw [optCase_run]
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, twoWaySumProgram_run_inr,
        Program.fanout_run, optionSome_run, constant_run]
      rw [ownerTokensWP_run]
      simp only [entProgram_run, inProgram_run, raProgram_run, winsProgram_run, nodesP_run, spinesProgram_run, cutsP_run, projectFirst_run]
      rfl

/-- The vertex of an index of the state of the context, with the index and the context. -/
def ccVertexProgram {I : Type} {eI : BitEncoding I} (v : Program I ℕ eI NB) (c : Program I CarCtx eI carCtxB) :
    Program I MacroVertex eI macroVertexBits :=
  (selectFramedListGetD macroVertexBits (.inl 0, [])).comp (v.fanout (verticesP.comp (rcSt (ccRc c))))

/-- Running the program `ccVertexProgram v c` on `i` returns `vertexAt (c.run i).1.1 (v.run i)`. -/
theorem ccVertexProgram_run {I : Type} {eI : BitEncoding I} (v : Program I ℕ eI NB) (c : Program I CarCtx eI carCtxB)
    (i : I) : (ccVertexProgram v c).run i = vertexAt (c.run i).1.1 (v.run i) := by
  simp only [ccVertexProgram, Program.comp_run, Program.fanout_run, selectFramedListGetD_run, verticesP_run, rcSt_run,
    ccRc_run, vertexAt, List.getD_eq_getElem?_getD]

/-- **The positions carried at a node**, input `(v, ctx)` (`vertexCarriedT`). -/
def vertexCarriedProgram : Program (ℕ × CarCtx) (List ((ℕ × ℕ × Bool) × ℕ)) (prodBitEncoding NB carCtxB) entryLB :=
  let I := prodBitEncoding NB carCtxB
  let v : Program _ ℕ I NB := projectFirst NB carCtxB
  let c : Program _ CarCtx I carCtxB := projectSecond NB carCtxB
  let vtx : Program _ MacroVertex I macroVertexBits := ccVertexProgram v c
  let kinds : Program _ (Option ℕ × Option Recipe) I _ := kindProgram.comp ((projectFirst _ RB).comp vtx)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp vtx
  let base : Program _ ℕ I NB := varCountProgram ((nodeCTokensWP P Q).comp ((ccEt c).fanout vtx))
  appP
    (optCase ((projectFirst _ _).comp kinds) 0 ((couponCarriedProgram Bc).comp ((inProgram row).fanout (inProgram (ccRc c))))
      (optCase ((projectSecond _ _).comp kinds) (.identity 0)
        ((ownerCarriedProgram P Q lkP heads tl).comp ((entProgram exprBits).fanout (inProgram c))) (constant I entryLB [])))
    (startsCarriedProgram.comp ((row.fanout base).fanout (ccRc c)))

/-- Running the program `vertexCarriedProgram P Q lkP heads tl Bc` on `(v, c)` returns `vertexCarriedT NT
b lkP heads tl Bc Q c v`. -/
theorem vertexCarriedProgram_run (v : ℕ) (c : CarCtx) :
    (vertexCarriedProgram P Q lkP heads tl Bc).run (v, c) = vertexCarriedT NT b lkP heads tl Bc Q c v := by
  have hL : P.listOne.run = NT.listOne := funext P.listOne_run
  simp only [vertexCarriedProgram, appP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    startsCarriedProgram_run, varCountProgram_run, nodeCTokensWP_run, ccEt_run, ccRc_run, ccVertexProgram_run, varCountT_tokens]
  unfold vertexCarriedT
  congr 1
  rw [optCase_run]
  rcases hv : vertexAt c.1.1 v with ⟨kind, row⟩
  cases kind with
  | inl l =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run, ccVertexProgram_run, hv, couponCarriedProgram_run, inProgram_run,
        ccRc_run]
  | inr r =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run, ccVertexProgram_run, hv]
      rw [optCase_run]
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, twoWaySumProgram_run_inr,
        Program.fanout_run, optionSome_run, ccVertexProgram_run, hv, entProgram_run, inProgram_run]
      rw [ownerCarriedProgram_run, hL]
      rfl

/-- **The member reads at a node**, input `(v, ctx)` (`vertexReadsT`). -/
def vertexReadsP : Program (ℕ × CarCtx) (List MemberRead) (prodBitEncoding NB carCtxB) readLB :=
  let I := prodBitEncoding NB carCtxB
  let v : Program _ ℕ I NB := projectFirst NB carCtxB
  let c : Program _ CarCtx I carCtxB := projectSecond NB carCtxB
  let vtx : Program _ MacroVertex I macroVertexBits := ccVertexProgram v c
  let kinds : Program _ (Option ℕ × Option Recipe) I _ := kindProgram.comp ((projectFirst _ RB).comp vtx)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp vtx
  appP
    (optCase ((projectFirst _ _).comp kinds) 0
      ((couponReadsProgram Bc).comp (((inProgram v).fanout (inProgram row)).fanout (inProgram (ccRc c))))
      (optCase ((projectSecond _ _).comp kinds) (.identity 0)
        ((ownerReadsProgram P heads tl).comp ((entProgram exprBits).fanout (inProgram c))) (constant I readLB [])))
    (startReadsProgram.comp (v.fanout (ccRc c)))

/-- Running the program `vertexReadsP P heads tl Bc` on `(v, c)` returns `vertexReadsT NT b heads tl
Bc c v`. -/
theorem vertexReadsP_run (v : ℕ) (c : CarCtx) :
    (vertexReadsP P heads tl Bc).run (v, c) = vertexReadsT NT b heads tl Bc c v := by
  have hL : P.listOne.run = NT.listOne := funext P.listOne_run
  simp only [vertexReadsP, appP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    startReadsProgram_run, ccRc_run]
  unfold vertexReadsT
  congr 1
  rw [optCase_run]
  rcases hv : vertexAt c.1.1 v with ⟨kind, row⟩
  cases kind with
  | inl l =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run, ccVertexProgram_run, hv, couponReadsProgram_run, inProgram_run, ccRc_run]
  | inr r =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run, ccVertexProgram_run, hv]
      rw [optCase_run]
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, twoWaySumProgram_run_inr,
        Program.fanout_run, optionSome_run, ccVertexProgram_run, hv, entProgram_run, inProgram_run]
      rw [ownerReadsProgram_run, hL]
      rfl

end Nodes

/-! ## The state -/

section State

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I)
  {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl Bc : ℕ)
  (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))
  (etP : Program (List Unit × MacroState) ExprTables circleInB exprTablesBits)

/-- **The context of the carried positions of a state**, input `(B, p)`: the context of the runs at the starts
computed by `stsP`, the tables of the expressions computed by `etP` and the cuts of the circles inside the owners. -/
def carCtxProgram : Program (List Unit × MacroState) CarCtx circleInB carCtxB :=
  (runsCtxProgram (projectSecond UB MSB) stsP).fanout (etP.fanout (circleCutsProgram O))

/-- Running the carried context program returns the context, the ends and the circle cuts. -/
@[simp] theorem carCtxProgram_run (B : List Unit) (p : MacroState) :
    (carCtxProgram O stsP etP).run (B, p) =
      (runsCtxOf (stsP.run (B, p)) p, (etP.run (B, p), (circleCutsProgram O).run (B, p))) := by
  simp [carCtxProgram]

/-- **The positions carried at the nodes of a state**, input `(B, p)`: node by node. -/
def trackCarriedProgram :
    Program (List Unit × MacroState) (List (List ((ℕ × ℕ × Bool) × ℕ))) circleInB (listBitEncoding entryLB) :=
  mapWithProgram (enumProgram (verticesP.comp (projectSecond UB MSB)))
    ((vertexCarriedProgram P Q lkP heads tl Bc).comp ((fstK (entProgram _)).fanout (inProgram (carCtxProgram O stsP etP))))

/-- Running the tracked carried program returns the carried entries of the vertices. -/
theorem trackCarriedProgram_run (B : List Unit) (p : MacroState) :
    (trackCarriedProgram O P Q lkP heads tl Bc stsP etP).run (B, p) = (List.range p.1.2.2.length).map fun v =>
      vertexCarriedT NT b lkP heads tl Bc Q ((carCtxProgram O stsP etP).run (B, p)) v := by
  simp only [trackCarriedProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, verticesP_run,
    projectSecond_run, fstK_run, entProgram_run, inProgram_run]
  rw [mapIdx_pair_eq_range _ (.inl 0, []), List.map_map]
  refine List.map_congr_left fun v _ => ?_
  exact vertexCarriedProgram_run P Q lkP heads tl Bc v _

/-- **The member reads at the nodes of a state**, input `(B, p)`: node by node. -/
def trackReadsProgram : Program (List Unit × MacroState) (List (List MemberRead)) circleInB (listBitEncoding readLB) :=
  mapWithProgram (enumProgram (verticesP.comp (projectSecond UB MSB)))
    ((vertexReadsP P heads tl Bc).comp ((fstK (entProgram _)).fanout (inProgram (carCtxProgram O stsP etP))))

/-- Running the tracked reads program returns the reads of the vertices. -/
theorem trackReadsProgram_run (B : List Unit) (p : MacroState) :
    (trackReadsProgram O P heads tl Bc stsP etP).run (B, p) = (List.range p.1.2.2.length).map fun v =>
      vertexReadsT NT b heads tl Bc ((carCtxProgram O stsP etP).run (B, p)) v := by
  simp only [trackReadsProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, verticesP_run,
    projectSecond_run, fstK_run, entProgram_run, inProgram_run]
  rw [mapIdx_pair_eq_range _ (.inl 0, []), List.map_map]
  refine List.map_congr_left fun v _ => ?_
  exact vertexReadsP_run P heads tl Bc v _

end State

end SymPlGH.Record.Direct.CutGraph
