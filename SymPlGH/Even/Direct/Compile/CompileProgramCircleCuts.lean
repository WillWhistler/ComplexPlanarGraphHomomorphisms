module

public import SymPlGH.Even.Direct.Compile.CompileCutCapTokens
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute

/-!
# The program of the terminal compilation with the readers at the cuts of the circles

Lemma 14.34 (the table is the sum over the start positions), Lemma 14.23 (a circle has its start at
a cut, read directly on the indicated letter; a cut descends one path of the current program and writes the two pieces
at each node of it).

The compressed expression of a state with the readers at the cuts of the circles (`compressReplayC` over the program
of the drawing with the cuts, `drawingProgCut`, and the compiled caps `routeCutCap`) is computed by one structured
program from the list of the cuts and the state (`compressTokensProgramC`, `compressTokensProgramC_run`): the cut writer
at the table of the addresses of the cuts (`cutTableProgram`, with `cutsProgram`), the cut pieces paired with their
cuts, the windows of the word program of the compilation, the tokens of every node with its compiled caps
(`nodeTokensProgramC`: a cap token is replaced by the read layers of the cuts on its word, the cap and one composition
per layer, `capTokensProgram`) and with the reads of its strand starts, the elimination and the closing tensor
product. Composed with any program of the cuts it gives the compressed expression with those cuts
(`compressProgramC`); over the even datum of the route (`EvenDatumCore.routeCompileProgramC`) its closed expansion has
the value of the state times the product of the node scales (`EvenDatumCore.routeCompileProgramC_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n}

/-! ## The tokens of a compiled cap -/

/-- The context of the cuts of a cap word: its address, the bound of the recipe addresses and the windows. -/
abbrev PCtx := ℕ × (ℕ × List WInfo)
/-- The bit encoding of the context of the compilation. -/
abbrev pCtxB : BitEncoding PCtx := prodBitEncoding NB (prodBitEncoding NB wIsB)

/-- **The read layer of one cut on the cap word at `w`**, input `(cut with its pieces, (w, (L, windows)))`: the tokens
of its read layer when the cut lies on the word at `w`, none otherwise. -/
def cutLayerProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program ((StrandStart × (ℕ × ℕ × ℕ)) × PCtx) (List CToken) (prodBitEncoding StB pCtxB) TB :=
  let I := prodBitEncoding StB pCtxB
  let c : Program _ (StrandStart × (ℕ × ℕ × ℕ)) I StB := projectFirst _ _
  let cw : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp c)
  let t : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ CodeB).comp c
  let t1 : Program _ ℕ I NB := (projectFirst NB _).comp t
  let t2 : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp t)
  let t3 : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp t)
  let w : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let L : Program _ ℕ I NB := (projectFirst NB wIsB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let wins : Program _ (List WInfo) I wIsB :=
    (projectSecond NB wIsB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let win : Program _ WInfo I WIB := (selectFramedListGetD WIB (winfo b [])).comp (t2.fanout wins)
  let first : Program _ (ℕ × Bool) I PB := (optionGetD PB (0, false)).comp
    ((selectOptionalFramedList PB).comp ((constant I NB 0).fanout ((projectFirst RB _).comp win)))
  let letter : Program _ ℕ I NB := letterP.comp first
  let A : Program _ ℕ I NB := minP w L
  let layer : Program _ (List CToken) I TB :=
    consP (tokOn 3 (A.fanout (constant I BB true))) (consP (tokOn 3 (plainPort t1)) (consP (tokOn 3 (plainPort t2))
      (consP (tokP (constant I NB 1) letter (constant I PB (0, false)) (constant I PB (0, false)))
        (consP (tokC compTok) (consP (tokOn 3 (plainPort t3)) (consP (tokC tensTok) (consP (tokC tensTok)
          (consP (tokC tensTok) nilProgram))))))))
  ifProgram (equal.comp (cw.fanout w)) layer nilProgram

/-- Running the cut layer program returns the cut layer tokens at the address `w` and nothing
elsewhere. -/
theorem cutLayerProgram_run (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) (c : StrandStart × (ℕ × ℕ × ℕ))
    (w L : ℕ) (wins : List WInfo) :
    (cutLayerProgram b letterP).run (c, (w, (L, wins))) =
      if c.1.1 = w then cutLayerT (letterP.run (portFirstLetter b wins (c.2.2.1, false))) (min w L) c.2 else [] := by
  obtain ⟨⟨c1, c2⟩, ⟨t1, t2, t3⟩⟩ := c
  by_cases h : c1 = w
  · subst h
    simp only [cutLayerProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      equal_run, decide_true, ↓reduceIte, consP_run, tokOn_run, plainPort_run, minP_run, constant_run, tokP_run,
      selectFramedListGetD_run, selectOptionalFramedList_run, optionGetD_run]
    simp [cutLayerT, readPieceT, portFirstLetter, firstLetter, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  · simp [cutLayerProgram, h, ifProgram_run, equal_run, constant_run]

/-- The composition of one cut on the cap word at `w`, input `(cut with its pieces, (w, (L, windows)))`. -/
def cutCompProgram : Program ((StrandStart × (ℕ × ℕ × ℕ)) × PCtx) (List CToken) (prodBitEncoding StB pCtxB) TB :=
  let I := prodBitEncoding StB pCtxB
  let cw : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectFirst _ _).comp (projectFirst _ _))
  let w : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  ifProgram (equal.comp (cw.fanout w)) (consP (tokC compTok) nilProgram) nilProgram

/-- Running the cut composition program returns a composition token at the address `w` and nothing
elsewhere. -/
theorem cutCompProgram_run (c : StrandStart × (ℕ × ℕ × ℕ)) (w L : ℕ) (wins : List WInfo) :
    cutCompProgram.run (c, (w, (L, wins))) = if c.1.1 = w then [compTok] else [] := by
  by_cases h : c.1.1 = w <;> simp [cutCompProgram, h, ifProgram_run, equal_run, constant_run]

/-- **The tokens of the compiled cap of the word at `w`**, input `((w, (L, windows)), cuts with their pieces)`. -/
def capTokensProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (PCtx × List (StrandStart × (ℕ × ℕ × ℕ))) (List CToken)
      (prodBitEncoding pCtxB (listBitEncoding StB)) TB :=
  let I := prodBitEncoding pCtxB (listBitEncoding StB)
  let ctx : Program _ PCtx I pCtxB := projectFirst _ _
  let pieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) := projectSecond _ _
  let w : Program _ ℕ I NB := (projectFirst NB _).comp ctx
  let L : Program _ ℕ I NB := (projectFirst NB wIsB).comp ((projectSecond NB _).comp ctx)
  let att : Program _ (List ((StrandStart × (ℕ × ℕ × ℕ)) × PCtx)) I (listBitEncoding (prodBitEncoding StB pCtxB)) :=
    (attachRetainedToFramedList StB pCtxB).comp (pieces.fanout ctx)
  appP ((flattenFramedList ctokenBits).comp ((mapFramedList (cutLayerProgram b letterP)).comp att))
    (consP (tokOn 5 (plainPort (minP w L)))
      ((flattenFramedList ctokenBits).comp ((mapFramedList cutCompProgram).comp att)))

/-- Running the program `capTokensProgram b letterP` on `((w, (L, wins)), pieces)` returns
`capTokensT (fun q => letterP.run (portFirstLetter b wins q)) L pieces w`. -/
theorem capTokensProgram_run (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) (w L : ℕ) (wins : List WInfo)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) :
    (capTokensProgram b letterP).run ((w, (L, wins)), pieces) =
      capTokensT (fun q => letterP.run (portFirstLetter b wins q)) L pieces w := by
  simp only [capTokensProgram, appP_run, consP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map,
    Function.comp_def, cutLayerProgram_run, cutCompProgram_run, tokOn_run, plainPort_run, minP_run, capTokensT]

/-! ## The tokens of a recipe with compiled caps -/

/-- The bit encoding of the input of the cut token writer. -/
abbrev tCCB : BitEncoding (Token × (((List WInfo × WordProgram) × ℕ) × List (StrandStart × (ℕ × ℕ × ℕ)))) :=
  prodBitEncoding tokenBits (prodBitEncoding (prodBitEncoding (prodBitEncoding wIsB WPB) NB) (listBitEncoding StB))

variable {NT : NodeTables S} {b : ℕ}

/-- **The translation of one token of a recipe with compiled caps**, input `(token, (((windows, ws), L), cuts with
their pieces))`. -/
def transTokCProgram (P : NodeTablePrograms NT b) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (Token × (((List WInfo × WordProgram) × ℕ) × List (StrandStart × (ℕ × ℕ × ℕ)))) (List CToken) tCCB TB :=
  let I := tCCB
  let tok : Program _ Token I tokenBits := projectFirst _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp tok
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp tok)
  let ctx : Program _ ((List WInfo × WordProgram) × ℕ) I (prodBitEncoding (prodBitEncoding wIsB WPB) NB) :=
    (projectFirst _ (listBitEncoding StB)).comp (projectSecond _ _)
  let wins : Program _ (List WInfo) I wIsB := (projectFirst wIsB WPB).comp ((projectFirst _ NB).comp ctx)
  let L : Program _ ℕ I NB := (projectSecond (prodBitEncoding wIsB WPB) NB).comp ctx
  let pieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    (projectSecond _ (listBitEncoding StB)).comp (projectSecond _ _)
  ifProgram (equal.comp (tag.fanout (constant I NB 3)))
    ((capTokensProgram b letterP).comp ((a.fanout (L.fanout wins)).fanout pieces))
    ((transTokProgram P).comp (tok.fanout ctx))

/-- Running the program `transTokCProgram P letterP` on `(tok, (((wins, ws), L), pieces))` returns
the value of `transTokC` given in the statement. -/
theorem transTokCProgram_run (P : NodeTablePrograms NT b) (letterP : Program (ℕ × Bool) ℕ PB NB) (tok : Token)
    (wins : List WInfo) (ws : WordProgram) (L : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) :
    (transTokCProgram P letterP).run (tok, (((wins, ws), L), pieces)) =
      transTokC (couponTokens NT b wins ws) (fun w => min w L)
        (capTokensT (fun q => letterP.run (portFirstLetter b wins q)) L pieces) tok := by
  obtain ⟨tg, a, s, t⟩ := tok
  simp only [transTokCProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, capTokensProgram_run, transTokProgram_run]
  unfold transTokC
  by_cases h : tg = 3 <;> simp [h]

variable {K : Type} [Field K] [StarRing K]

/-- The context of the node expressions with compiled caps: that of the node expressions and the cuts with the
addresses of their pieces. -/
abbrev NCtxC := NCtx × List (StrandStart × (ℕ × ℕ × ℕ))
/-- The bit encoding of the node context with circle cuts. -/
abbrev nCtxCB : BitEncoding NCtxC := prodBitEncoding nCtxB (listBitEncoding StB)

/-- The branch of an owner with compiled caps, input `((recipe, row), (ctx, cuts with their pieces))`. -/
def ownerBranchC (P : NodeTablePrograms NT b) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program ((SymPlGH.Record.Direct.Expr × List (ℕ × Bool)) × NCtxC) (List CToken)
      (prodBitEncoding (prodBitEncoding exprBits RB) nCtxCB) TB :=
  let I := prodBitEncoding (prodBitEncoding exprBits RB) nCtxCB
  let recipe : Program _ SymPlGH.Record.Direct.Expr I exprBits := (projectFirst exprBits RB).comp (projectFirst _ _)
  let nctx : Program _ NCtx I nCtxB := (projectFirst nCtxB _).comp (projectSecond _ _)
  let ws : Program _ WordProgram I WPB := (projectFirst WPB wIsB).comp ((projectFirst _ _).comp nctx)
  let wins : Program _ (List WInfo) I wIsB := (projectSecond WPB wIsB).comp ((projectFirst _ _).comp nctx)
  let L : Program _ ℕ I NB := (projectSecond tableB NB).comp ((projectSecond _ _).comp nctx)
  let pieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    (projectSecond nCtxB _).comp (projectSecond _ _)
  let toks : Program _ (List Token) I (listBitEncoding tokenBits) := exprTokensProgram.comp recipe
  (flattenFramedList ctokenBits).comp ((mapFramedList (transTokCProgram P letterP)).comp
    ((attachRetainedToFramedList tokenBits
      (prodBitEncoding (prodBitEncoding (prodBitEncoding wIsB WPB) NB) (listBitEncoding StB))).comp
      (toks.fanout (((wins.fanout ws).fanout L).fanout pieces))))

/-- **The tokens of the expression of a node with compiled caps**, input `(v, (((ws, windows), (ribbon table, L)),
cuts with their pieces))`. -/
def nodeTokensProgramC (P : NodeTablePrograms NT b) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (MacroVertex × NCtxC) (List CToken) (prodBitEncoding macroVertexBits nCtxCB) TB :=
  let I := prodBitEncoding macroVertexBits nCtxCB
  let v : Program _ MacroVertex I macroVertexBits := projectFirst _ _
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) I _ :=
    kindProgram.comp ((projectFirst _ RB).comp v)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp v
  let ctxC : Program _ NCtxC I nCtxCB := projectSecond _ _
  let ctx : Program _ NCtx I nCtxB := (projectFirst nCtxB _).comp ctxC
  optCase ((projectSecond _ _).comp kinds) (.identity 0)
    ((ownerBranchC P letterP).comp (((projectFirst exprBits I).fanout (row.comp (projectSecond exprBits I))).fanout
      (ctxC.comp (projectSecond exprBits I))))
    ((nodeTokensProgram P).comp (v.fanout ctx))

/-- Running the program `nodeTokensProgramC P letterP` on `(v, (((ws, wins), (atb, L)), pieces))`
returns the value of `nodeTokensTC` given in the statement. -/
theorem nodeTokensProgramC_run (P : NodeTablePrograms NT b) (T : ReplayTable K)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (v : MacroVertex) (ws : WordProgram) (wins : List WInfo)
    (atb : List (ℕ × ℕ)) (L : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) :
    (nodeTokensProgramC P letterP).run (v, (((ws, wins), (atb, L)), pieces)) =
      nodeTokensTC NT T b wins ws atb L (capTokensT (fun q => letterP.run (portFirstLetter b wins q)) L pieces) v := by
  obtain ⟨kind, row⟩ := v
  simp only [nodeTokensProgramC]
  rw [optCase_run]
  cases kind with
  | inl l =>
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inl,
      Program.fanout_run, optionSome_run, constant_run]
    rw [nodeTokensProgram_run (T := T)]
    rfl
  | inr recipe =>
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inr,
      Program.fanout_run, optionSome_run, constant_run, ownerBranchC, mapFramedList_run, exprTokensProgram_run,
      flattenFramedList_run, attachRetainedToFramedList_run, List.map_map, Function.comp_def, transTokCProgram_run,
      nodeTokensTC]
    simp [List.flatMap_def]

/-! ## The nodes and the compiled expression -/

/-- The node entries with compiled caps: a vertex with the context of its expression and of its reads. -/
abbrev nodeInCB : BitEncoding (MacroVertex × (NCtxC × (List (StrandStart × (ℕ × ℕ × ℕ)) × RCtx))) :=
  prodBitEncoding vertB (prodBitEncoding nCtxCB (prodBitEncoding (listBitEncoding StB) RCtxB))

/-- The node of the elimination of a vertex with compiled caps: its row and the tokens of its expression with its
reads. -/
def nodeEntryProgramC (P : NodeTablePrograms NT b) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (MacroVertex × (NCtxC × (List (StrandStart × (ℕ × ℕ × ℕ)) × RCtx))) TNode nodeInCB NodeB :=
  let I := nodeInCB
  let v : Program _ MacroVertex I vertB := projectFirst _ _
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp v
  let nctxC : Program _ NCtxC I nCtxCB := (projectFirst nCtxCB _).comp (projectSecond _ _)
  let pieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    (projectFirst _ RCtxB).comp ((projectSecond nCtxCB _).comp (projectSecond _ _))
  let rctx : Program _ RCtx I RCtxB := (projectSecond _ RCtxB).comp ((projectSecond nCtxCB _).comp (projectSecond _ _))
  row.fanout (appP ((nodeTokensProgramC P letterP).comp (v.fanout nctxC)) ((readsProgram b letterP).comp
    (row.fanout (pieces.fanout rctx))))

/-- Running the node entry program with circle cuts returns the node row and its tokens. -/
theorem nodeEntryProgramC_run (P : NodeTablePrograms NT b) (T : ReplayTable K)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (v : MacroVertex) (ws : WordProgram) (wins : List WInfo)
    (atb : List (ℕ × ℕ)) (L : ℕ) (cps : List (StrandStart × (ℕ × ℕ × ℕ)))
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (z : ℕ) (ends : List (Bool × Bool)) :
    (nodeEntryProgramC P letterP).run (v, ((((ws, wins), (atb, L)), cps), (pieces, (z, (atb, (wins, ends)))))) =
      (v.2, nodeTokensTC NT T b wins ws atb L (capTokensT (fun q => letterP.run (portFirstLetter b wins q)) L cps) v ++
        readsT (fun q => letterP.run (portFirstLetter b wins q)) (endFrom ends) z (tableAddr atb) v.2 pieces) := by
  simp only [nodeEntryProgramC, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    nodeTokensProgramC_run (T := T), readsProgram_run]

/-- The table of the addresses of the cuts as a program, input `(cuts, L)`. -/
def cutTableProgram : Program (List (ℕ × ℕ) × ℕ) (List (ℕ × ℕ))
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB) tableB :=
  let E := prodBitEncoding (prodBitEncoding NB NB) NB
  let a : Program ((ℕ × ℕ) × ℕ) ℕ E NB := (projectFirst NB NB).comp (projectFirst _ _)
  (mapFramedList (a.fanout (minP a (projectSecond _ _)))).comp (attachRetainedToFramedList (prodBitEncoding NB NB) NB)

/-- Running the program `cutTableProgram` on `(cuts, L)` returns `cutTable L cuts`. -/
theorem cutTableProgram_run (cuts : List (ℕ × ℕ)) (L : ℕ) : cutTableProgram.run (cuts, L) = cutTable L cuts := by
  simp [cutTableProgram, cutTable, Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, minP_run]

/-- The encoding of the input of the compilation with the cuts: the cuts and the state. -/
abbrev circInB : BitEncoding (List (ℕ × ℕ) × MacroState) :=
  prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) MSB

/-- **The tokens of the compressed expression of a state with the readers at the cuts of the circles**, input
`(cuts, p)`. -/
def compressTokensProgramC (P : NodeTablePrograms NT b) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (List (ℕ × ℕ) × MacroState) (List CToken) circInB TB :=
  let I := circInB
  let cuts : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) := projectFirst _ _
  let p : Program _ MacroState I MSB := projectSecond _ _
  let m : Program _ Macro I macroBits := (projectFirst _ _).comp p
  let table : Program _ (List (ℕ × ℕ)) I tableB := (projectFirst tableB _).comp ((projectSecond _ _).comp m)
  let verts : Program _ (List MacroVertex) I (listBitEncoding vertB) :=
    (projectSecond tableB _).comp ((projectSecond _ _).comp m)
  let bound : Program _ ℕ I NB := drawingRaBoundProgram.comp p
  let circ : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) I cutOutB :=
    cutsProgram.comp ((drawingProgProgram.comp p).fanout
      ((cutTableProgram.comp (cuts.fanout bound)).fanout (cuts.fanout bound)))
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp circ
  let cpieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    (zipFramedListsWithDefault (prodBitEncoding NB NB) CodeB (0, 0, 0)).comp
      (cuts.fanout ((projectSecond _ _).comp circ))
  let atbP : Program _ (List (ℕ × ℕ)) I tableB := drawingAddrProgram.comp p
  let strands : Program _ (List StrandStart) I (listBitEncoding (prodBitEncoding NB NB)) := labelStartsProgram.comp p
  let z : Program _ ℕ I NB := (lengthFramedList decoNodeBits).comp ps
  let psE : Program _ DecoProgram I decoProgramBits :=
    (appendFramedList decoNodeBits).comp (ps.fanout (constant I decoProgramBits [DecoNode.empty]))
  let cut : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) I cutOutB :=
    cutsProgram.comp (psE.fanout (atbP.fanout (strands.fanout z)))
  let ws : Program _ WordProgram I WPB := eraseProgram.comp ((projectFirst _ _).comp cut)
  let wins : Program _ (List WInfo) I wIsB := (windowsProgram b).comp ws
  let pieces : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    (zipFramedListsWithDefault (prodBitEncoding NB NB) CodeB (0, 0, 0)).comp
      (strands.fanout ((projectSecond _ _).comp cut))
  let nctxC : Program _ NCtxC I nCtxCB := ((ws.fanout wins).fanout (atbP.fanout bound)).fanout cpieces
  let ends : Program _ (List (Bool × Bool)) I EndsB := endsProgram.comp ws
  let rctx : Program _ RCtx I RCtxB := z.fanout (atbP.fanout (wins.fanout ends))
  let nodes : Program _ (List TNode) I nodesB :=
    (mapFramedList (nodeEntryProgramC P letterP)).comp ((attachRetainedToFramedList vertB _).comp
      (verts.fanout (nctxC.fanout (pieces.fanout rctx))))
  let ctxE : Program _ Ctx I CtxB := ctxProgram.comp (z.fanout atbP)
  let markers : Program _ (List Unit) I (listBitEncoding unitBitEncoding) :=
    (mapFramedList (constant (prodBitEncoding NB NB) unitBitEncoding ())).comp table
  let entries : Program _ (List Ctx) I (listBitEncoding CtxB) :=
    (repeatFramedListByMarkers CtxB).comp (((singletonFramedList CtxB).comp ctxE).fanout markers)
  closeProgram.comp (z.fanout (eliminateFold.comp (nodes.fanout entries)))

/-- The run of the token program with the cuts in closed form. -/
theorem compressTokensProgramC_eq (P : NodeTablePrograms NT b) (T : ReplayTable K)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (cuts : List (ℕ × ℕ)) (p : MacroState) :
    (compressTokensProgramC P letterP).run (cuts, p) =
      closeNodesT (drawingProgCut (fun _ => cuts) p).length
        (eliminateT (drawingProgCut (fun _ => cuts) p).length (tableAddr (drawingAddrTable p)) p.1.2.1.length
          (p.1.2.2.map fun v => (v.2,
            nodeTokensTC NT T b (windowsOf b (compressWords (drawingProgCut fun _ => cuts) drawingAddr p))
                (compressWords (drawingProgCut fun _ => cuts) drawingAddr p) (drawingAddrTable p) p.1.1.length
                (capTokensT (fun q => letterP.run (portFirstLetter b
                    (windowsOf b (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)) q)) p.1.1.length
                  (cutPieces (fun _ => cuts) p)) v ++
              readsT (fun q => letterP.run (portFirstLetter b
                  (windowsOf b (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)) q))
                (endFrom (endsOf (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)))
                (drawingProgCut (fun _ => cuts) p).length (tableAddr (drawingAddrTable p)) v.2
                (startPieces (drawingProgCut fun _ => cuts) drawingAddr p)))) := by
  have haddr : tableAddr (drawingAddrTable p) = drawingAddr p :=
    funext fun r => by rw [tableAddr_drawingAddrTable]; rfl
  have hcirc : cutStarts p.1.1.length (tableAddr (cutTable p.1.1.length cuts)) (drawingProg p) cuts =
      cutStarts p.1.1.length (drawingRa p) (drawingProg p) cuts := cutStarts_cutTable p cuts
  have hcp : (cuts.mapIdx fun i a => (a, ((cutStarts p.1.1.length (drawingRa p) (drawingProg p) cuts).2)[i]?.getD
      (0, 0, 0))) = cutPieces (fun _ => cuts) p :=
    mapIdx_getD_eq_zip _ _ _ (length_cutStarts _ _ _ _).symm
  have rep : ∀ (z : ℕ) (tb : List (ℕ × ℕ)), (List.replicate (p.1.2.1.map fun _ => ()).length
      [(z, (tb.map Prod.fst, tb.map Prod.snd))]).flatten =
        List.replicate p.1.2.1.length (z, (tb.map Prod.fst, tb.map Prod.snd)) := by
    intro z tb
    simp
  simp only [compressTokensProgramC, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, appendFramedList_run, constant_run, cutsProgram_run, cutTableProgram_run,
    drawingRaBoundProgram_run, drawingAddrProgram_run, labelStartsProgram_run, eraseProgram_run, windowsProgram_run,
    endsProgram_run, zipFramedListsWithDefault_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map,
    Function.comp_def, nodeEntryProgramC_run (T := T), ctxProgram_run, singletonFramedList_run, constant_run_fun,
    repeatFramedListByMarkers_run, closeProgram_run]
  have hdp : drawingProgProgram.run p = drawingProg p := rfl
  rw [hdp, hcirc, hcp, rep, eliminateFold_run, ctxAddr_ctx, haddr]
  unfold compressWords compressDeco startPieces drawingProgCut
  rw [mapIdx_getD_eq_zip _ _ _ (length_cutStarts _ _ _ _).symm]

/-- **The tokens of the compressed expression with the cuts are those of `compressReplayC`** over the program of the
drawing with the cuts and the compiled caps of the route. -/
theorem compressTokensProgramC_run (P : NodeTablePrograms NT b) (T : ReplayTable K) (hb : 1 ≤ b)
    {X : CompressedExpansion S} (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (X.letterOf x).val) (cuts : List (ℕ × ℕ)) (p : MacroState) :
    (compressTokensProgramC P letterP).run (cuts, p) =
      (compressReplayC X NT T (drawingProgCut fun _ => cuts) drawingAddr drawingRa
        (routeCutCap (fun _ => cuts) X) p).tokens := by
  rw [compressTokensProgramC_eq P T]
  unfold compressReplayC
  rw [tokens_closeNodes_eliminate]
  simp only [drawingNodes, List.map_map, Function.comp_def, mapSnd, nodeExprReadsC, tokens_withReads]
  have haddr : tableAddr (drawingAddrTable p) = drawingAddr p :=
    funext fun r => by rw [tableAddr_drawingAddrTable]; rfl
  have hl : (p.1.ribbonNames).length = p.1.2.1.length := by simp [Macro.ribbonNames]
  rw [hl]
  congr 2
  apply List.map_congr_left
  intro v _
  simp only [Prod.mk.injEq, true_and]
  have e := nodeTokensTC_eq P hb T p.1.1 (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)
    (drawingAddrTable p) p.1.1.length (routeCutCap (fun _ => cuts) X p) v
  rw [haddr] at e
  have hra : drawingRa p = fun w => min w p.1.1.length := rfl
  rw [hra, ← e, haddr]
  have hcap : (capTokensT (fun q => letterP.run (portFirstLetter b
      (windowsOf b (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)) q)) p.1.1.length
        (cutPieces (fun _ => cuts) p)) = fun w => (routeCutCap (fun _ => cuts) X p w).tokens := by
    funext w
    rw [capTokensT_eq, routeCutCap, tokens_cutCap, capPiecesAt_eq]
    congr 1
    funext q
    rw [hletter, portFirstLetter_eq hb]
  have hlet : (fun q => letterP.run (portFirstLetter b
      (windowsOf b (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)) q)) =
        fun q => (X.letterOf ((portWordAt (compressWords (drawingProgCut fun _ => cuts) drawingAddr p) q).headD
          (0, false))).val := by
    funext q
    rw [hletter, portFirstLetter_eq hb]
  have hends : endFrom (endsOf (compressWords (drawingProgCut fun _ => cuts) drawingAddr p)) =
      readEnd (compressDeco (drawingProgCut fun _ => cuts) drawingAddr p) :=
    funext fun a => endsOf_readEnd _ a
  rw [hcap, hlet, hends]

end SymPlGH.Record.Direct.CompileProg

namespace SymPlGH.Record.Direct.EvenDatumCore

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH.Record.Direct.CompileProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation}

end SymPlGH.Record.Direct.EvenDatumCore
