module

public import SymPlGH.Even.Direct.TrackNodesExprProg
public import SymPlGH.Even.Direct.TrackElimMoves

/-!
# The tracked nodes of a state as a program

Lemmas 14.34 and 14.37 (the instrumented elimination starts from every node
with its expression, the unit at every port, the keys of its oracle values and its carried positions). The tracked
nodes of a state (`trackNodes`) are computed by one program on the state and tables (`trackNodesProgram`): the
expression of every node at the tables of the expressions (`nodeExprW`), the unit prefix at every port, the keys of its
oracle values at their origins at the node, its carried positions with their members, and the node at the variable
offset `0` (`trackNodesT`). Wherever the tables agree with the decorated replay (`TrackNodeTables.Of`) these are the
tracked nodes (`trackNodesT_eq`, `trackNodesProgram_run_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.TrackW

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB tableB LNB NodeTablePrograms plainPort plainPort_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run enumProgram enumProgram_run
  zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The tables of the tracked nodes** (Lemmas 14.34 and 14.37): the tables of the expressions, and at every node the
keys
of its oracle values, the decorated letters and variable offsets of its carried positions, and their members. -/
structure TrackNodeTables where
  expr : ExprTables
  keys : List (List ℕ)
  carried : List (List ((ℕ × ℕ × Bool) × ℕ))
  reads : List (List MemberRead)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The tracked nodes at the tables**: every node with its row, its expression at the tables, the unit at every
port, its keys at their origins at the node, its carried positions with their members and the node at the variable
offset `0` (as `trackNodes`). -/
def trackNodesT (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) {b : ℕ}
    (Q : NodeWindowPrograms NT b) (p : MacroState) (tb : TrackNodeTables) : List (List (ℕ × Bool) × NodeKt R) :=
  (List.range p.1.2.2.length).map fun v =>
    ((vertexAt p v).2,
      (nodeExprW X NT Q tb.expr (vertexAt p v), (vertexAt p v).2.map fun _ => AccTerm.one,
        (tb.keys.getD v []).map (fun k => (k, KeyOrigin.word v k)),
        ((tb.carried.getD v []).zip (tb.reads.getD v [])).map (fun cm => (cm.2, cm.1)),
        [(v, 0)]))

/-- **The tables agree with the decorated replay at a state**: the tables of the expressions on the addresses and
strand starts and at every node, and at every node the keys of its oracle values (`decoTurnsOf`), the decorated letters
and offsets of its carried positions (`decoCarriedOf`) and their members (`nodeCarriedReads`). -/
structure TrackNodeTables.Of {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a)
    (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (b : ℕ) (p : MacroState)
    (tb : TrackNodeTables) : Prop where
  expr : tb.expr.Of b Dd p
  vertices : ∀ v < p.1.2.2.length, tb.expr.VertexOK b Dd p (vertexAt p v)
  keys : tb.keys = (List.range p.1.2.2.length).map fun v =>
    (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst
  carried : tb.carried = (List.range p.1.2.2.length).map fun v =>
    (decoCarriedOf X NT T Dd p (vertexAt p v)).map Prod.snd
  reads : tb.reads = (List.range p.1.2.2.length).map fun v => nodeCarriedReads NT Dd p v

/-- The entry of a mapped range at an index in range is the image of the index. -/
theorem getD_map_range {β : Type} (N : ℕ) (f : ℕ → β) (d : β) {v : ℕ} (hv : v < N) :
    ((List.range N).map f).getD v d = f v := by
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

/-- **The tracked nodes at agreeing tables are the tracked nodes of the state.** -/
theorem trackNodesT_eq {K : Type} [Field K] [StarRing K] {X : CompressedExpansion R.signature}
    {NT : NodeTables R.signature} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (Q : NodeWindowPrograms NT b)
    {T : ReplayTable K} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {tb : TrackNodeTables}
    (h : tb.Of X NT T Dd hpos transportLabel coreOf rail b p) :
    trackNodesT X NT Q p tb = trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
  unfold trackNodesT trackNodes
  apply List.map_congr_left
  intro v hv
  have hv' : v < p.1.2.2.length := List.mem_range.mp hv
  rw [nodeExprW_eq P hb Q Dd p tb.expr X T h.expr (vertexAt p v) (h.vertices v hv'), h.keys, h.carried, h.reads,
    getD_map_range _ _ _ hv', getD_map_range _ _ _ hv', getD_map_range _ _ _ hv']
  simp only [List.map_map, List.zip_map_left, Function.comp_def, Prod.map]
  rfl

/-! ## The program -/

/-- The fields of the tables of the tracked nodes. -/
abbrev TNTupleT := ExprTables × List (List ℕ) × List (List ((ℕ × ℕ × Bool) × ℕ)) × List (List MemberRead)

/-- The fields of the tables of the tracked nodes in order. -/
def TrackNodeTables.toTuple (tb : TrackNodeTables) : TNTupleT := (tb.expr, tb.keys, tb.carried, tb.reads)

/-- The encoding of the fields of the tables of the tracked nodes. -/
abbrev tnTupleBits : BitEncoding TNTupleT :=
  prodBitEncoding exprTablesBits (prodBitEncoding (listBitEncoding LNB)
    (prodBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding cellBits NB)))
      (listBitEncoding (listBitEncoding memberReadBits))))

/-- **The encoding of the tables of the tracked nodes**: their fields. -/
def trackNodeTablesBits : BitEncoding TrackNodeTables where
  encode tb := tnTupleBits.encode tb.toTuple
  decode bits := (tnTupleBits.decode bits).map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  decode_encode tb := by rw [tnTupleBits.decode_encode]; rfl

section Program

variable {NT : NodeTables R.signature} {b : ℕ} (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (X : CompressedExpansion R.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (hletter : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The fields of the tables of the tracked nodes, from the input of the program. -/
def tnTupleProgram : Program (MacroState × TrackNodeTables) TNTupleT (prodBitEncoding macroStateBits trackNodeTablesBits)
    tnTupleBits :=
  Program.ofEncodedWord tnTupleBits ((encodeAsBits trackNodeTablesBits).comp (projectSecond _ _))
    (fun i => i.2.toTuple) fun _ => rfl

/-- Running the program `tnTupleProgram` on `i` returns `i.2.toTuple`. -/
@[simp] theorem tnTupleProgram_run (i : MacroState × TrackNodeTables) : tnTupleProgram.run i = i.2.toTuple := rfl

/-- A key at its origin at a node, input `(k, (v, i))`. -/
def keyWordProgram {J : Type} {eJ : BitEncoding J} (v : Program J ℕ eJ NB) :
    Program (ℕ × J) (ℕ × KeyOrigin) (prodBitEncoding NB eJ) (prodBitEncoding NB keyOriginBits) :=
  (entProgram NB).fanout (ofKeyCode (keyTupleProgram 0 (plainPort (inProgram v)) oneAccProgram (plainPort (entProgram NB)) oneAccProgram)
    (fun x => KeyOrigin.word (v.run x.2) x.1) fun _ => rfl)

/-- Running the program `keyWordProgram v` on `(k, j)` returns `(k, KeyOrigin.word (v.run j) k)`. -/
@[simp] theorem keyWordProgram_run {J : Type} {eJ : BitEncoding J} (v : Program J ℕ eJ NB) (k : ℕ) (j : J) :
    (keyWordProgram v).run (k, j) = (k, KeyOrigin.word (v.run j) k) := rfl

/-- **The program of the tracked nodes**, input `(state, tables)` (`trackNodesT`). -/
def trackNodesProgram : Program (MacroState × TrackNodeTables) (List (List (ℕ × Bool) × NodeKt R))
    (prodBitEncoding macroStateBits trackNodeTablesBits) (listBitEncoding (trackNodeBits R)) :=
  let I := prodBitEncoding macroStateBits trackNodeTablesBits
  let tup : Program _ TNTupleT I tnTupleBits := tnTupleProgram
  let et : Program _ ExprTables I exprTablesBits := (projectFirst _ _).comp tup
  let keys : Program _ (List (List ℕ)) I (listBitEncoding LNB) := (projectFirst _ _).comp ((projectSecond _ _).comp tup)
  let carried : Program _ (List (List ((ℕ × ℕ × Bool) × ℕ))) I
      (listBitEncoding (listBitEncoding (prodBitEncoding cellBits NB))) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tup))
  let reads : Program _ (List (List MemberRead)) I (listBitEncoding (listBitEncoding memberReadBits)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tup))
  let verts : Program _ (List MacroVertex) I (listBitEncoding macroVertexBits) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))
  let E := prodBitEncoding (prodBitEncoding NB macroVertexBits) I
  let v : Program _ ℕ E NB := (projectFirst NB _).comp (entProgram _)
  let vert : Program _ MacroVertex E macroVertexBits := (projectSecond NB _).comp (entProgram _)
  let row : Program _ (List (ℕ × Bool)) E RB := (projectSecond _ RB).comp vert
  let expr : Program _ (CExpr R.signature) E compressBits :=
    (nodeExprWProgram P Q X letterP hletter).comp ((inProgram et).fanout vert)
  let pre : Program _ (List AccTerm) E (listBitEncoding accTermBits) := mapWithProgram row oneAccProgram
  let ks : Program _ (List (ℕ × KeyOrigin)) E _ := mapWithProgram (getDP v (inProgram keys) []) (keyWordProgram v)
  let cs : Program _ (List (MemberRead × (ℕ × ℕ × Bool) × ℕ)) E _ :=
    mapWithProgram (zipP (MemberRead.at (.own (0, 0) false) .one) (getDP v (inProgram carried) []) (getDP v (inProgram reads) []))
      (((projectSecond _ _).comp (entProgram _)).fanout ((projectFirst _ _).comp (entProgram _)))
  let offs : Program _ (List (ℕ × ℕ)) E _ := singleProgram (v.fanout (natProgram 0))
  mapWithProgram (enumProgram verts) (row.fanout (expr.fanout (pre.fanout (ks.fanout (cs.fanout offs)))))

/-- Mapping the indexed list is mapping the range with the entries. -/
theorem map_mapIdx_pair_range {α β : Type} (l : List α) (d : α) (g : ℕ × α → β) :
    (l.mapIdx fun k a => (k, a)).map g = (List.range l.length).map fun k => g (k, l.getD k d) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **The program computes the tracked nodes at the tables**, for every state and every tables. -/
theorem trackNodesProgram_run (p : MacroState) (tb : TrackNodeTables) :
    (trackNodesProgram P Q X letterP hletter).run (p, tb) = trackNodesT X NT Q p tb := by
  simp only [trackNodesProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run]
  rw [map_mapIdx_pair_range _ (.inl 0, [])]
  unfold trackNodesT
  apply List.map_congr_left
  intro k _
  simp only [entProgram_run, inProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    tnTupleProgram_run, TrackNodeTables.toTuple, nodeExprWProgram_run, mapWithProgram_run, oneAccProgram_run, keyWordProgram_run,
    getDP_run, zipP_run, singleProgram_run, natProgram_run, vertexAt]

/-- **The program computes the tracked nodes of the state** at tables agreeing with the decorated replay. -/
theorem trackNodesProgram_run_of {K : Type} [Field K] [StarRing K] (hb : 1 ≤ b) {T : ReplayTable K}
    {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {rail : Letter → Bool} {p : MacroState} {tb : TrackNodeTables}
    (h : tb.Of X NT T Dd hpos transportLabel coreOf rail b p) :
    (trackNodesProgram P Q X letterP hletter).run (p, tb) = trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
  rw [trackNodesProgram_run, trackNodesT_eq P hb Q h]

end Program

end SymPlGH.Record.Direct.TrackW
