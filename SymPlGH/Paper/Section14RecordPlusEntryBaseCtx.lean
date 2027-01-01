module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoBase
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Paper.Section14RecordPlusEntryDecoRuns

/-!
# The base program of the walk on the expansion `D⁺` (Section 14.10, proof of Lemma 14.23)

The base of the walk of an entry of the table of `D⁺` is read off its input `(x, y)` by a program (`plusBaseP`): the
expression and its decorated program `P₀` come from the program of the expression with its decorated program; the
base program of the environment (`EvenProg.envBaseProgram`) is run at the typed decorated program of `P₀`, the tuple, the
typed values of the decorations (`typedDecoValsProgram`, from the values of the decorations and the twists), the typed nodes
with their selected letters at the reading of the start marks (`typedXsProgram`, `xsProgram`), and the two typed oracle tables:
the table of the turn slots at the left lifts of the word nodes, the leaves flagged by a program, and the table of the
inputs at the lifts of the inputs of the word nodes (`tdOTabMixP`).

* `plusBaseCtx_plusBaseP`: the base has the data of the walk (`PlusBaseCtx`) at `P₀`, at the reading of the start
  marks, with the values of the decorations and the twists that the programs give;
* `plusBaseCtx_plusBaseP_plusDeco`: the same at the decorated program of the expansion of a closed record
  (`Record.plusDecoProgram`) and the marks of its variables (`varMarks`, the reading `plusReading`);
* `plusBaseP_turns`, `plusBaseP_inputs`: its oracle tables are the typed tables of the listed oracle and inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits tokensP tokensP_run
  letterSlots Slot EnvBase tdEnv envBaseProgram envBase_tdEnv OTab EIn einBits TDBase tdBaseBits xsProgram xsProgram_run nodeSlots'
  otabBits lsBits decoSelBits)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {d : ℕ} (code : RT.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trFbP : Program (Word × ℕ × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks K : ℕ)
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  {Ctx : Type} (cb : BitEncoding Ctx)
  (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))

variable
  (vzP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))))
  (kappaP : Program (Ctx × List (Fin d)) (List H) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (liftBits H)))
  (marksProgram : Program (Ctx × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (turnsProgram insP : Program (Ctx × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))))
  (tvP ivProgram : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))))
  (leafFP : Program ℕ Bool NB BB)

/-! ## The parts of the input -/

/-- **The decorated program of an entry**, the second part of the expression with its decorated program. -/
def plusP0P : Program (Ctx × List (Fin d)) DecoProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) decoProgramBits :=
  (projectSecond _ _).comp (exprDecoP.comp (projectFirst _ _))

@[simp] theorem plusP0P_run (z : Ctx × List (Fin d)) :
    (plusP0P cb exprDecoP (d := d)).run z = (exprDecoP.run z.1).2 := by
  simp only [plusP0P, Program.comp_run, projectFirst_run, projectSecond_run]

/-- **The expression of an entry**, the first part of the expression with its decorated program. -/
def plusCP : Program (Ctx × List (Fin d)) (CExpr R₀.signature) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) compressBits :=
  (projectFirst _ _).comp (exprDecoP.comp (projectFirst _ _))

@[simp] theorem plusCP_run (z : Ctx × List (Fin d)) :
    (plusCP cb exprDecoP (d := d)).run z = (exprDecoP.run z.1).1 := by
  simp only [plusCP, Program.comp_run, projectFirst_run]

/-- The tokens of the expression of an entry. -/
def plusToksP : Program (Ctx × List (Fin d)) (List CToken) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding ctokenBits) :=
  (tokensP (R := R₀)).comp (plusCP cb exprDecoP)

@[simp] theorem plusToksP_run (z : Ctx × List (Fin d)) :
    (plusToksP cb exprDecoP (d := d)).run z = (exprDecoP.run z.1).1.tokens := by
  simp only [plusToksP, Program.comp_run, tokensP_run, plusCP_run]

/-- The word program of the decorated program of an entry. -/
def plusWsP : Program (Ctx × List (Fin d)) WordProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding wordNodeBits) :=
  eraseProgram.comp (plusP0P cb exprDecoP)

@[simp] theorem plusWsP_run (z : Ctx × List (Fin d)) :
    (plusWsP cb exprDecoP (d := d)).run z = eraseDecorated (exprDecoP.run z.1).2 := by
  simp only [plusWsP, Program.comp_run, eraseProgram_run, plusP0P_run]

/-! ## The data of the base -/

include act vzP kappaP in
/-- **The typed values of the decorations of an entry**, from the values of the decorations and the twists. -/
def plusValsP : Program (Ctx × List (Fin d)) (List RT.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))) :=
  (typedDecoValsProgram act).comp ((vzP.fanout (plusP0P cb exprDecoP)).fanout kappaP)

theorem plusValsP_run (z : Ctx × List (Fin d)) :
    (plusValsP act cb exprDecoP vzP kappaP).run z =
      typedDecoVals (fun h => (vzP.run z).getD h 1) (exprDecoP.run z.1).2 act (fun i => (kappaP.run z).getD i 1) := by
  simp only [plusValsP, Program.comp_run, Program.fanout_run, plusP0P_run]
  exact typedDecoValsProgram_run act _ _ _

include T hreaders X letterP letter_run tl tlP htl slot0 loProgram marksProgram in
/-- **The typed nodes of an entry with their selected letters** at the context of the start marks of its tuple. -/
def plusXsP : Program (Ctx × List (Fin d)) (List (DecoNode × Option (Slot RT × Slot RT))) (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) :=
  (typedXsProgram T hreaders X letterP letter_run tl tlP htl).comp ((xsProgram slot0 loProgram).comp
    ((plusP0P cb exprDecoP).fanout (routeSlotCtxP (projectSecond _ _) marksProgram)))

include T hreaders X letterP letter_run turnsProgram tvP leafFP in
/-- **The typed table of the turn slots of an entry**: the listed oracle with its members read as values, typed from
the left lifts of the word nodes, the leaves flagged by `leafFP`. -/
def plusOTabP : Program (Ctx × List (Fin d)) (OTab RT) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (otabBits RT) :=
  (tdOTabMixP T hreaders).comp ((turnsProgram.fanout tvP).fanout
    ((((wordLeftLiftsProgram T X letterP letter_run).comp
        ((plusToksP cb exprDecoP).fanout (plusWsP cb exprDecoP))).fanout
      ((wordLeafFlagsProgram leafFP).comp (plusToksP cb exprDecoP))).fanout
      (((wordPermTableProgram T X letterP letter_run).comp (plusWsP cb exprDecoP)).fanout
        (wordLensProgram.comp (plusWsP cb exprDecoP)))))

include T hreaders X letterP letter_run insP ivProgram in
/-- **The typed table of the inputs of an entry**: the listed inputs with their members read as values, typed from the
lifts of the inputs of the word nodes. -/
def plusITabP : Program (Ctx × List (Fin d)) (OTab RT) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (otabBits RT) :=
  (tdOTabMixP T hreaders).comp ((insP.fanout ivProgram).fanout
    ((((wordInLiftsProgram T X letterP letter_run).comp
        ((plusToksP cb exprDecoP).fanout (plusWsP cb exprDecoP))).fanout
      (constant _ (listBitEncoding BB) [])).fanout
      (((wordPermTableProgram T X letterP letter_run).comp (plusWsP cb exprDecoP)).fanout
        (wordLensProgram.comp (plusWsP cb exprDecoP)))))

theorem plusOTabP_run (z : Ctx × List (Fin d)) :
    (plusOTabP T hreaders X letterP letter_run cb exprDecoP turnsProgram tvP leafFP).run z =
      tdOTabMix T X.letterOf hreaders (exprDecoP.run z.1).2
        ((turnsProgram.run z).map fun p => (p.1, p.2.map fun k => (tvP.run z).getD k 1))
        (wordLeftOffsets T X (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1)
        (wordLeafFlags (fun l => leafFP.run l) (exprDecoP.run z.1).1) := by
  simp only [plusOTabP, Program.comp_run, Program.fanout_run, plusToksP_run, plusWsP_run,
    wordLeftLiftsProgram_run, wordLeafFlagsProgram_run leafFP (fun l => leafFP.run l) (fun _ => rfl),
    wordPermTableProgram_run, wordLensProgram_run]
  exact tdOTabMixProgram_run T X hreaders _ _ _ _ _

theorem plusITabP_run (z : Ctx × List (Fin d)) :
    (plusITabP T hreaders X letterP letter_run cb exprDecoP insP ivProgram).run z =
      tdOTabMix T X.letterOf hreaders (exprDecoP.run z.1).2
        ((insP.run z).map fun p => (p.1, p.2.map fun k => (ivProgram.run z).getD k 1))
        (wordInOffsets T X (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1) [] := by
  simp only [plusITabP, Program.comp_run, Program.fanout_run, plusToksP_run, plusWsP_run, wordInLiftsProgram_run,
    constant_run, wordPermTableProgram_run, wordLensProgram_run]
  exact tdOTabMixProgram_run T X hreaders _ _ _ _ _

include T hreaders X letterP letter_run tl tlP htl act slot0 loProgram vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP in
/-- **The data of the base of an entry**: an expression (the base does not read it), the typed decorated program,
the tuple, the typed values of the decorations, the typed nodes with their selected letters and the two typed tables. -/
def plusBaseInP : Program (Ctx × List (Fin d)) (EIn RT d) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (einBits RT d) :=
  (((constant _ compressBits (CExpr.identity (0, false) : CExpr RT.signature)).fanout
      ((typedDecoProgramProgram T X letterP letter_run tl tlP htl).comp (plusP0P cb exprDecoP))).fanout
      (projectSecond _ _)).fanout
    ((plusValsP act cb exprDecoP vzP kappaP).fanout
      ((plusXsP T hreaders X letterP letter_run tl tlP htl slot0 loProgram cb exprDecoP marksProgram).fanout
        ((plusOTabP T hreaders X letterP letter_run cb exprDecoP turnsProgram tvP leafFP).fanout
          (plusITabP T hreaders X letterP letter_run cb exprDecoP insP ivProgram))))

include code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP htl act slot0 loProgram vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP in
/-- **The base program of the walk on the expansion**: the base program of the environment at the data of the base. -/
def plusBaseP : Program (Ctx × List (Fin d)) (TDBase Tb Gl) (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (tdBaseBits Tb LB Gl) :=
  (envBaseProgram Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).comp
    (plusBaseInP T hreaders X letterP letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram
      insP tvP ivProgram leafFP)

theorem plusBaseP_run (z : Ctx × List (Fin d)) :
    (plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl tlP
        htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run z =
      (envBaseProgram Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K).run
        (((CExpr.identity (0, false), typedDecoProgram T X.letterOf tl (exprDecoP.run z.1).2), z.2),
          ((plusValsP act cb exprDecoP vzP kappaP).run z,
            ((plusXsP T hreaders X letterP letter_run tl tlP htl slot0 loProgram cb exprDecoP marksProgram).run z,
              ((plusOTabP T hreaders X letterP letter_run cb exprDecoP turnsProgram tvP leafFP).run z,
                (plusITabP T hreaders X letterP letter_run cb exprDecoP insP ivProgram).run z)))) := by
  simp only [plusBaseP, plusBaseInP, Program.comp_run, Program.fanout_run, constant_run, projectSecond_run,
    plusP0P_run, typedDecoProgramProgram_run]

/-! ## The base has the data of the walk -/

/-- **The base program gives the base of the walk** (`PlusBaseCtx`): at the decorated program `P₀` of the input, the
reading of the start marks at the tuple, and the values of the decorations and the twists that the programs give, the
base holds the typed decorated program with the lengths of its nodes and the typed values of its decorations, and the
slot data of every node at the typed reading. -/
theorem plusBaseCtx_plusBaseP (hlo : ∀ a, loProgram.run a = X.letterOf a) {loT : Letter → Fin RT.letters}
    {un : Fin RT.letters → Fin R₀.letters} (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunt : ∀ l a, un (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hKs : 1 ≤ Ks)
    (vals₀ : ℕ → R₀.Perms) (x : Ctx) (y : List (Fin d)) :
    PlusBaseCtx Tb Gl R₀ H T un X act tl loT (marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀) hcount
      (fun h => (vzP.run (x, y)).getD h 1) (fun i => (kappaP.run (x, y)).getD i 1) (exprDecoP.run x).2 Ks
      ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
        tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run (x, y)) := by
  set P₀ := (exprDecoP.run x).2 with hP₀
  set D₀ := marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀
  set vz : ℕ → RT.Perms := fun h => (vzP.run (x, y)).getD h 1
  set κ : ℕ → H := fun i => (kappaP.run (x, y)).getD i 1
  have hxs2 : ∀ q ∈ P₀.map (fun n =>
      (n, nodeSlots' X.letterOf slot0 (y, ((marksProgram.run (x, y)).map Prod.fst, (marksProgram.run (x, y)).map Prod.snd)) n)),
      q.2 = letterSlots D₀ q.1 := by
    intro q hq
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hq
    exact (letterSlots_marksReading X.letterOf slot0 (marksProgram.run (x, y)) y vals₀ n).symm
  have hxsP : (plusXsP T hreaders X letterP letter_run tl tlP htl slot0 loProgram cb exprDecoP marksProgram).run (x, y) =
      (typedDecoProgram T X.letterOf tl P₀).map
        fun nd => (nd, letterSlots (typedDecoReading D₀ loT un hcount (fun _ => 1) P₀ act κ) nd) := by
    have h1 := typedXsProgram_run T hreaders X letterP letter_run tl tlP htl D₀ hcount (fun _ => 1) P₀ act κ hloT hunt
      hdual hmate _ hxs2
    have hP : (P₀.map fun n => (n, nodeSlots' X.letterOf slot0
        (y, ((marksProgram.run (x, y)).map Prod.fst, (marksProgram.run (x, y)).map Prod.snd)) n)).map Prod.fst = P₀ := by
      rw [List.map_map]
      exact List.map_id _
    rw [hP] at h1
    rw [← h1]
    simp only [plusXsP, Program.comp_run, Program.fanout_run, plusP0P_run, routeSlotCtxProgram_run, projectSecond_run,
      xsProgram_run X.letterOf slot0 loProgram hlo]
    rfl
  have EB := envBase_tdEnv Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K (CExpr.identity (0, false))
    (typedDecoProgram T X.letterOf tl P₀) y (typedDecoVals vz P₀ act κ)
    ((typedDecoProgram T X.letterOf tl P₀).map
      fun nd => (nd, letterSlots (typedDecoReading D₀ loT un hcount (fun _ => 1) P₀ act κ) nd))
    ((plusOTabP T hreaders X letterP letter_run cb exprDecoP turnsProgram tvP leafFP).run (x, y))
    ((plusITabP T hreaders X letterP letter_run cb exprDecoP insP ivProgram).run (x, y))
    (tdReading D₀ loT un hcount vz P₀ act κ) (fun k => (typedDecoVals_getD vz P₀ act κ k).symm)
    (by rw [List.map_map]; exact List.map_id _) (fun q hq => by
      obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hq
      exact (letterSlots_tdReading D₀ loT un hcount vz (fun _ => 1) P₀ act κ nd).symm) hKs
    (CExpr.identity (0, false)) []
  rw [plusBaseP_run, plusValsP_run, hxsP]
  exact ⟨EB.ctx, EB.slots, EB.ks⟩


/-- **The base program gives the base of the walk at the decorated program of the expansion of a closed record**
(`Record.plusDecoProgram`), at the reading of the marks of its variables (`varMarks N`, the reading `plusReading`),
when the input carries that decorated program and those marks. -/
theorem plusBaseCtx_plusBaseP_plusDeco (hlo : ∀ a, loProgram.run a = X.letterOf a) {loT : Letter → Fin RT.letters}
    {un : Fin RT.letters → Fin R₀.letters} (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
    (hloT : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (hunt : ∀ l a, un (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hKs : 1 ≤ Ks)
    {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (Kit : RecordKit) (r : Record) (N : ℕ)
    (vals₀ : ℕ → R₀.Perms) (x : Ctx) (y : List (Fin d))
    (hdeco : (exprDecoP.run x).2 = Record.plusDecoProgram Cat wl Kit r) (hmarks : marksProgram.run (x, y) = varMarks N) :
    PlusBaseCtx Tb Gl R₀ H T un X act tl loT (marksReading X.letterOf slot0 (varMarks N) y vals₀) hcount
      (fun h => (vzP.run (x, y)).getD h 1) (fun i => (kappaP.run (x, y)).getD i 1)
      (Record.plusDecoProgram Cat wl Kit r) Ks
      ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
        tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run (x, y)) := by
  have h := plusBaseCtx_plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP
    letter_run tl tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hlo hcount hloT hunt hdual
    hmate hKs vals₀ x y
  rw [hdeco, hmarks] at h
  exact h

/-- **The oracle table of the turn slots of the base** is the typed table of the listed oracle, from the left lifts
of the word nodes, the leaves flagged by `leafFP`. -/
theorem plusBaseP_turns (z : Ctx × List (Fin d)) :
    ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
        tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run z).2.2.1 =
      tdOTabMix T X.letterOf hreaders (exprDecoP.run z.1).2
        ((turnsProgram.run z).map fun p => (p.1, p.2.map fun k => (tvP.run z).getD k 1))
        (wordLeftOffsets T X (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1)
        (wordLeafFlags (fun l => leafFP.run l) (exprDecoP.run z.1).1) := by
  rw [plusBaseP_run]
  simp only [envBaseProgram, Program.comp_run, projectSecond_run, EvenProg.envProgram_run]
  exact plusOTabP_run T hreaders X letterP letter_run cb exprDecoP turnsProgram tvP leafFP z

/-- **The oracle table of the inputs of the base** is the typed table of the listed inputs, from the lifts of the
inputs of the word nodes. -/
theorem plusBaseP_inputs (z : Ctx × List (Fin d)) :
    ((plusBaseP Tb LB Gl code trProgram leafP LK cupFbP capFbP clP trFbP FbW Ks K T hreaders X letterP letter_run tl
        tlP htl act slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP).run z).2.2.2 =
      tdOTabMix T X.letterOf hreaders (exprDecoP.run z.1).2
        ((insP.run z).map fun p => (p.1, p.2.map fun k => (ivProgram.run z).getD k 1))
        (wordInOffsets T X (eraseDecorated (exprDecoP.run z.1).2) (exprDecoP.run z.1).1) [] := by
  rw [plusBaseP_run]
  simp only [envBaseProgram, Program.comp_run, projectSecond_run, EvenProg.envProgram_run]
  exact plusITabP_run T hreaders X letterP letter_run cb exprDecoP insP ivProgram z

end SymPlGH.Paper.Section14Record
