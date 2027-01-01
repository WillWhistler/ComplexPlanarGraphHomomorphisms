module

public import SymPlGH.Even.Direct.Compile.CompileProgramNodeProg
public import SymPlGH.Even.Direct.Compile.CompileReplay
public import SymPlGH.Even.Direct.Compile.CompileProgramEnds

/-!
# The program of the reads at the strand starts

Lemmas 14.23 and 14.34. The reads of a node (`withReads`) append to the
tokens of the node one layer per strand start read at one of its ports (`tokens_withReads`): the
identities of the row with the reader of the start in place of the port where its letter enters. The end
of that port is the descended end of the letter piece, read from the pass `endsOf`; the letter of a reader
is the first letter of the word of the letter piece at that end, read from the window of its address
(`portFirstLetter_eq`). `readsProgram` prints these layers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n}

/-- The tokens of the reader of a strand start on the ports `u` of its pieces, the letter given by its value. -/
def readPieceT (a : ℕ) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : List CToken :=
  [idTok u.1,idTok u.2.1,(1,a,(0,false),(0,false)),compTok,idTok u.2.2,tensTok,tensTok]

/-- The tokens of a read piece are the read piece tokens `readPieceT` of its letter number. -/
theorem tokens_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    (readPiece (S := S) a u).tokens = readPieceT a.val u := by
  simp [readPiece, CExpr.tokens, readPieceT]

/-- The tokens of a read layer at the port `q0`. -/
def readLayerT (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (pt : List CToken) (row : List (ℕ × Bool)) :
    List CToken :=
  (row.map fun q => if q = q0 then pt else [idTok (portAt addr q)]).flatten ++
    idTok (e0,false) :: row.map fun _ => tensTok

/-- The tokens of a read layer are the read layer tokens `readLayerT` built from the tokens of its
    piece. -/
theorem tokens_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr S) :
    ∀ row : List (ℕ × Bool), (readLayer e0 addr q0 piece row).tokens = readLayerT e0 addr q0 piece.tokens row
  | [] => rfl
  | q :: row => by
    rw [readLayer, CExpr.tokens, tokens_readLayer e0 addr q0 piece row]
    unfold readLayerT
    by_cases h : q = q0
    · simp [h, List.map_const']
      rw [← List.replicate_succ', List.replicate_succ]
    · simp [h, CExpr.tokens, List.map_const']
      rw [← List.replicate_succ', List.replicate_succ]

/-- The tokens appended by the reads of a node. -/
def readsT (letter : ℕ × Bool → ℕ) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) : List CToken :=
  (pieces.map fun st => if readPort endOf st ∈ row then
    readLayerT e0 addr (readPort endOf st)
      (readPieceT (letter (st.2.2.1, endOf st.2.2.1)) (readPorts st.2 (endOf st.2.2.1))) row ++ [compTok]
    else []).flatten

/-- **The tokens of the reads of a node.** -/
theorem tokens_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
      (withReads letter endOf e0 addr row pieces c).tokens =
        c.tokens ++ readsT (fun q => (letter q).val) endOf e0 addr row pieces
  | [], c => by simp [withReads, readsT]
  | st :: pieces, c => by
    have ih := tokens_withReads letter endOf e0 addr row pieces
    unfold withReads at ih ⊢
    rw [List.foldl_cons, ih]
    unfold readsT
    by_cases h : readPort endOf st ∈ row
    · simp [h, CExpr.tokens, tokens_readLayer, readPieceOf, tokens_readPiece]
    · simp [h]

/-! ## The program -/

/-- The context of the reads: `e0`, the ribbon address table, the windows and the descended ends. -/
abbrev RCtx := ℕ × (List (ℕ × ℕ) × (List WInfo × List (Bool × Bool)))
/-- The bit encoding of the read context. -/
abbrev RCtxB : BitEncoding RCtx := prodBitEncoding NB (prodBitEncoding tableB (prodBitEncoding wIsB EndsB))
/-- The bit encoding of a strand start with its cut. -/
abbrev StB : BitEncoding (StrandStart × (ℕ × ℕ × ℕ)) := prodBitEncoding (prodBitEncoding NB NB) CodeB

/-- The first letter of the word at an address, from the windows. -/
def firstLetter (b : ℕ) (wins : List WInfo) (a : ℕ) : Letter := ((wins.getD a (winfo b [])).1).headD (0,false)

/-- The first letter of the word at a port, from the windows: at a dual end, the dual of the last letter. -/
def portFirstLetter (b : ℕ) (wins : List WInfo) (q : ℕ × Bool) : Letter :=
  if q.2 then (((wins.getD q.1 (winfo b [])).2.1).map flipL).headD (0,false) else firstLetter b wins q.1

/-- The end of a letter piece, from the descended ends. -/
def endFrom (ends : List (Bool × Bool)) (a : ℕ) : Bool := (ends.getD a (false, false)).1

/-- One port of a read layer, input `(q, ((q0, pieceTokens), table))`. -/
def layerPortProgram : Program ((ℕ × Bool) × (((ℕ × Bool) × List CToken) × List (ℕ × ℕ))) (List CToken)
    (prodBitEncoding PB (prodBitEncoding (prodBitEncoding PB TB) tableB)) TB :=
  let I := prodBitEncoding PB (prodBitEncoding (prodBitEncoding PB TB) tableB)
  let q : Program _ (ℕ × Bool) I PB := projectFirst _ _
  let q0 : Program _ (ℕ × Bool) I PB := (projectFirst PB TB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let pt : Program _ (List CToken) I TB := (projectSecond PB TB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond _ tableB).comp (projectSecond _ _)
  ifProgram (portEq.comp (q.fanout q0)) pt
    (consP (tokOn 3 ((tableAddrProgram.comp (((projectFirst NB BB).comp q).fanout tbl)).fanout
      ((projectSecond NB BB).comp q))) nilProgram)

/-- Running the layer port program returns the piece tokens at the start port and an identity token
elsewhere. -/
theorem layerPortProgram_run (q q0 : ℕ × Bool) (pt : List CToken) (tbl : List (ℕ × ℕ)) :
    layerPortProgram.run (q,((q0,pt),tbl)) = if q = q0 then pt else [idTok (portAt (tableAddr tbl) q)] := by
  simp only [layerPortProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    portEq_run, consP_run, tokOn_run, tableAddrProgram_run]
  by_cases h : q = q0 <;> simp [h, portAt]

/-- **The tokens appended for one strand start**, input `(st, (row, ctx))`. -/
def readEntryProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program ((StrandStart × (ℕ × ℕ × ℕ)) × (List (ℕ × Bool) × RCtx)) (List CToken)
      (prodBitEncoding StB (prodBitEncoding RB RCtxB)) TB :=
  let I := prodBitEncoding StB (prodBitEncoding RB RCtxB)
  let st : Program _ (StrandStart × (ℕ × ℕ × ℕ)) I StB := projectFirst _ _
  let r : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp st)
  let t : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ CodeB).comp st
  let t1 : Program _ ℕ I NB := (projectFirst NB _).comp t
  let t2 : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp t)
  let t3 : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp t)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectFirst RB _).comp (projectSecond _ _)
  let ctx : Program _ RCtx I RCtxB := (projectSecond RB _).comp (projectSecond _ _)
  let e0 : Program _ ℕ I NB := (projectFirst NB _).comp ctx
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectFirst tableB _).comp ((projectSecond NB _).comp ctx)
  let wins : Program _ (List WInfo) I wIsB :=
    (projectFirst wIsB EndsB).comp ((projectSecond tableB _).comp ((projectSecond NB _).comp ctx))
  let ends : Program _ (List (Bool × Bool)) I EndsB :=
    (projectSecond wIsB EndsB).comp ((projectSecond tableB _).comp ((projectSecond NB _).comp ctx))
  let c : Program _ Bool I BB :=
    (projectFirst BB BB).comp ((selectFramedListGetD EndB (false, false)).comp (t2.fanout ends))
  let q0 : Program _ (ℕ × Bool) I PB := r.fanout c
  let win : Program _ WInfo I WIB := (selectFramedListGetD WIB (winfo b [])).comp (t2.fanout wins)
  let first : Program _ (ℕ × Bool) I PB := (optionGetD PB (0,false)).comp
    ((selectOptionalFramedList PB).comp ((constant I NB 0).fanout ((projectFirst RB _).comp win)))
  let firstD : Program _ (ℕ × Bool) I PB := (optionGetD PB (0,false)).comp
    ((selectOptionalFramedList PB).comp ((constant I NB 0).fanout ((mapFramedList matePort).comp
      ((projectFirst RB BB).comp ((projectSecond RB _).comp win)))))
  let letter : Program _ ℕ I NB := letterP.comp (ifProgram c firstD first)
  let u1 : Program _ (ℕ × Bool) I PB := (ifProgram c t3 t1).fanout c
  let u2 : Program _ (ℕ × Bool) I PB := t2.fanout c
  let u3 : Program _ (ℕ × Bool) I PB := (ifProgram c t1 t3).fanout c
  let pt : Program _ (List CToken) I TB :=
    consP (tokOn 3 u1) (consP (tokOn 3 u2) (consP (tokP (constant I NB 1) letter
      (constant I PB (0,false)) (constant I PB (0,false))) (consP (tokC compTok) (consP (tokOn 3 u3)
        (consP (tokC tensTok) (consP (tokC tensTok) nilProgram))))))
  let ports : Program _ (List CToken) I TB :=
    (flattenFramedList ctokenBits).comp ((mapFramedList layerPortProgram).comp
      ((attachRetainedToFramedList PB (prodBitEncoding (prodBitEncoding PB TB) tableB)).comp
        (row.fanout ((q0.fanout pt).fanout tbl))))
  ifProgram (memRow.comp (q0.fanout row))
    (appP ports (consP (tokOn 3 (plainPort e0)) (appP ((mapFramedList (constant PB ctokenBits tensTok)).comp row)
      (consP (tokC compTok) nilProgram))))
    nilProgram

/-- Running the read entry program returns the read layer tokens when the start port lies in the
row. -/
theorem readEntryProgram_run (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) (st : StrandStart × (ℕ × ℕ × ℕ))
    (row : List (ℕ × Bool)) (e0 : ℕ) (tbl : List (ℕ × ℕ)) (wins : List WInfo) (ends : List (Bool × Bool)) :
    (readEntryProgram b letterP).run (st,(row,(e0,(tbl,(wins,ends))))) =
      if readPort (endFrom ends) st ∈ row then readLayerT e0 (tableAddr tbl) (readPort (endFrom ends) st)
        (readPieceT (letterP.run (portFirstLetter b wins (st.2.2.1, endFrom ends st.2.2.1)))
          (readPorts st.2 (endFrom ends st.2.2.1))) row ++ [compTok] else [] := by
  obtain ⟨⟨r,k⟩,⟨t1,t2,t3⟩⟩ := st
  simp only [readPort, endFrom, List.getD_eq_getElem?_getD]
  by_cases h : (r, (ends[t2]?.getD (false, false)).1) ∈ row
  · simp only [readEntryProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, memRow_run, selectFramedListGetD_run, h, decide_true, ↓reduceIte, appP_run, consP_run,
      tokOn_run, plainPort_run, flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run,
      List.map_map, Function.comp_def, layerPortProgram_run, constant_run_fun, tokP_run, constant_run,
      selectOptionalFramedList_run, optionGetD_run]
    unfold readLayerT readPieceT portFirstLetter firstLetter readPorts
    rcases Bool.eq_false_or_eq_true (ends[t2]?.getD (false, false)).1 with hc | hc
    · simp only [hc, ↓reduceIte, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?]
      simp [map_matePort]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD,
        List.head?_eq_getElem?]
      simp
  · simp [readEntryProgram, h, selectFramedListGetD_run]

/-- **The tokens of the reads of a node**, input `(row, (pieces, ctx))`. -/
def readsProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (List (ℕ × Bool) × (List (StrandStart × (ℕ × ℕ × ℕ)) × RCtx)) (List CToken)
      (prodBitEncoding RB (prodBitEncoding (listBitEncoding StB) RCtxB)) TB :=
  let I := prodBitEncoding RB (prodBitEncoding (listBitEncoding StB) RCtxB)
  let row : Program _ (List (ℕ × Bool)) I RB := projectFirst _ _
  let pieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    (projectFirst _ RCtxB).comp (projectSecond _ _)
  let ctx : Program _ RCtx I RCtxB := (projectSecond _ RCtxB).comp (projectSecond _ _)
  (flattenFramedList ctokenBits).comp ((mapFramedList (readEntryProgram b letterP)).comp
    ((attachRetainedToFramedList StB (prodBitEncoding RB RCtxB)).comp (pieces.fanout (row.fanout ctx))))

/-- Running the program `readsProgram b letterP` on `(row,(pieces,(e0,(tbl,(wins,ends)))))` returns
the value of `readsT` given in the statement. -/
theorem readsProgram_run (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) (row : List (ℕ × Bool))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (e0 : ℕ) (tbl : List (ℕ × ℕ)) (wins : List WInfo)
    (ends : List (Bool × Bool)) :
    (readsProgram b letterP).run (row,(pieces,(e0,(tbl,(wins,ends))))) =
      readsT (fun q => letterP.run (portFirstLetter b wins q)) (endFrom ends) e0 (tableAddr tbl) row pieces := by
  simp only [readsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map, Function.comp_def,
    readEntryProgram_run]
  rfl

/-- The first letter read through the windows is the first letter of the word. -/
theorem firstLetter_eq {b : ℕ} (hb : 1 ≤ b) (ws : WordProgram) (a : ℕ) :
    firstLetter b (windowsOf b ws) a = (ws.word a).headD (0,false) := by
  unfold firstLetter
  rw [windowsOf_getD, headD_winfo hb]

/-- **The first letter of the word at a port, from the windows.** -/
theorem portFirstLetter_eq {b : ℕ} (hb : 1 ≤ b) (ws : WordProgram) (q : ℕ × Bool) :
    portFirstLetter b (windowsOf b ws) q = (portWordAt ws q).headD (0,false) := by
  obtain ⟨a, c⟩ := q
  cases c
  · simp only [portFirstLetter, Bool.false_eq_true, ↓reduceIte, portWordAt]
    exact firstLetter_eq hb ws a
  · simp only [portFirstLetter, ↓reduceIte, portWordAt]
    rw [windowsOf_getD]
    simp only [winfo, dualWord_eq]
    rcases hw : (ws.word a).reverse with _ | ⟨x, xs⟩
    · simp
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp

end SymPlGH.Record.Direct.CompileProg
