module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprParts
public import SymPlGH.Paper.Section14RecordPlusPrintedExpansions

/-!
# The parts of the private expression with its decorated program, printed (Section 14.10; Lemma 14.37)

From the programs of the catalogue, of the evaluation data and of the kit, every part of the printer of the evaluation
expression with its decorated program and the input references (`privExprDecoInP`) is a program printing its part at
every record of the run with a face, listed and old words and a well-typed covered content of the plane: the
evaluation expression (`privEvalCP`), the evaluation program (`privEvalWsP`), the words of the island cores
(`privIslWP`), the decorated program of `D⁺` at private variables (`privPlusDecoP`), the word nodes of the two
expressions with their tags (`privWTP`, `pubWTP`), the labels of the leaves of their own (`privExLabP`), the leaf
entries with their words (`privCoresKP`), the labels of their copies (`privCopyLabKP`), the strip entries with their
ports (`privStripsKP`), and the labels of the fresh letters (`privIn0KP`, `privInYKP`). With them the length of the
decorated prefix of the walk (`privBaseKP`) and the address read by an island entry (`privCopyBaseKP`) are printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB WPB ifProgram ifProgram_run eraseProgram eraseProgram_run lensProgram
  lensProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Ev : EvalData (P := P)} (EP : Ev.Programs)
  {K : RecordKit} (KP : K.PlusPrograms)
  (dZP : Program (Bool × ℕ) Word (prodBitEncoding BB NB) WB) (dLP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)
  (clP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB) (lofP : Program Letter ℕ PB NB)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (slLP dlLP : Program ℕ Bool NB BB) (wb : ℕ)

/-! ## The programs -/

/-- **The evaluation expression with readers at the starts of the runs**, as a program. -/
abbrev privEvalCP : Program Record (CExpr P.R.signature) recordData compressBits := evalRunsP CP EP KP dZP dLP clP lofP

/-- **The evaluation program**, as a program. -/
abbrev privEvalWsP : Program Record WordProgram recordData WPB := evalProgramP CP EP KP dZP flLetterP (K.arity + 1)

/-- **The words of the island cores**, as a program. -/
abbrev privIslWP : Program Record WordProgram recordData WPB := islWordsP CP EP KP dZP (K.arity + 1)

/-- **The decorated program of `D⁺`**, labelled by the search for the starts of the ribbons, as a program. -/
abbrev pubDecoP : Program Record DecoProgram recordData decoProgramBits :=
  plusDecoRunP Cat flLetterP (labSearchP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP)

/-- **The decorated program of `D⁺` at private variables** (`Record.privPlusDeco`), its variables read by `vP`, as a
program. -/
abbrev privPlusDecoP : Program Record DecoProgram recordData decoProgramBits :=
  relabelProgP vP (pubDecoP CP KP lofP flLetterP)

/-- **The word nodes of the evaluation expression with their tags**, as a program. -/
abbrev privWTP : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB) :=
  wordTagsP (pairsP ((tokensP (R := P.R)).comp (privEvalCP CP EP KP dZP dLP clP lofP))
    (privTagsP CP EP KP dZP dLP clP (legDP Cat K CP KP lofP K.arity)))

/-- **The word nodes of `D⁺` with their tags**, as a program. -/
abbrev pubWTP : Program Record (List (ℕ × ℕ × CToken × CToken)) recordData (listBitEncoding WTTB) :=
  wordTagsP (pairsP ((tokensP (R := P.R)).comp (plusRunsP CP KP lofP)) (pubTagsP CP KP (legDP Cat K CP KP lofP K.arity)))

/-- **The labels of the leaves of their own of the evaluation expression** (`Record.privExtraLab`), as a program. -/
abbrev privExLabP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  privLabP (privWTP CP EP KP dZP dLP clP lofP) (pubWTP CP KP lofP)
    (labVarP (exLabRP (lensProgram.comp (pubDecoP CP KP lofP flLetterP))
      (xlabTableP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP)
      (xlabBendP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP)) vP)

/-- **The leaf entries of the evaluation expression with their words** (`Record.privCores`), as a program on the
windows of length `wb`. -/
abbrev privCoresKP : Program Record (List (ℕ × Word)) recordData CsB :=
  islandCoresP (privEvalWsP CP EP KP dZP flLetterP) Cat.transLabel slLP dlLP wb
    ((tokensP (R := P.R)).comp (privEvalCP CP EP KP dZP dLP clP lofP))

/-- **The strip entries of the evaluation expression with the ports of their cups** (`Record.privStripCores`), as a
program. -/
abbrev privStripsKP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB) :=
  privStripCoresP Cat.transLabel slLP (privWTP CP EP KP dZP dLP clP lofP) (pubWTP CP KP lofP)
    ((tokensP (R := P.R)).comp (privEvalCP CP EP KP dZP dLP clP lofP))

/-- The program of the private variables in the context of a letter of a copy. -/
abbrev copyVarP : Program (ℕ × ((ℕ × ℕ) × Record)) ℕ (prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB NB)
    recordData)) NB :=
  vP.comp ((projectFirst NB _).fanout ((projectSecond (prodBitEncoding NB NB) recordData).comp (projectSecond NB _)))

/-- **The labels of the copies of the leaf entries** (`Record.privCopyLab`), as a program. -/
abbrev privCopyLabKP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB :=
  privCopyLabP Cat slLP dlLP (privEvalCP CP EP KP dZP dLP clP lofP) (privEvalWsP CP EP KP dZP flLetterP)
    (pubDecoP CP KP lofP flLetterP) (privWTP CP EP KP dZP dLP clP lofP) (pubWTP CP KP lofP) (copyVarP vP)

/-- **The decorated program of the evaluation expression with the copies and the strip nodes**, as a program. -/
abbrev privP0CKP : Program Record DecoProgram recordData decoProgramBits :=
  privP0CP (privEvalCP CP EP KP dZP dLP clP lofP) (privExLabP CP EP KP dZP dLP clP lofP flLetterP vP)
    (privPlusDecoP CP KP lofP flLetterP vP) (privIslWP CP EP KP dZP) (privEvalWsP CP EP KP dZP flLetterP)
    (privCoresKP CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb)
    (privCopyLabKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP)
    (privStripsKP CP EP KP dZP dLP clP lofP slLP)

/-- **The label of the fresh letter of the first source letter** at a word node, as a program. -/
abbrev privIn0KP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  privIn0P Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP (privWTP CP EP KP dZP dLP clP lofP)
    (pubWTP CP KP lofP) vP (privEvalCP CP EP KP dZP dLP clP lofP) (privEvalWsP CP EP KP dZP flLetterP)
    (privPlusDecoP CP KP lofP flLetterP vP)

/-- **The label of the fresh letter after the left word of the concatenation read by a transport**, as a program. -/
abbrev privInYKP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB :=
  privInYP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP (privWTP CP EP KP dZP dLP clP lofP)
    (pubWTP CP KP lofP) vP (privEvalCP CP EP KP dZP dLP clP lofP) (privEvalWsP CP EP KP dZP flLetterP)
    (privPlusDecoP CP KP lofP flLetterP vP)
    (eraseProgram.comp (privP0CKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb))

/-- **The length of the decorated prefix of the walk**, as a program on the record with a tuple. -/
abbrev privBaseKP {Y : Type} {eY : BitEncoding Y} : Program (Record × Y) ℕ (prodBitEncoding recordData eY) NB :=
  privPrefixLenTP (privPlusDecoP CP KP lofP flLetterP vP) (privIslWP CP EP KP dZP)

/-- **The address read by the island entry at an offset** (`Record.privCopyBase`), as a program on the offset and the
record with a tuple. -/
abbrev privCopyBaseKP {Y : Type} {eY : BitEncoding Y} :
    Program (ℕ × (Record × Y)) ℕ (prodBitEncoding NB (prodBitEncoding recordData eY)) NB :=
  privCopyBaseTP (privPlusDecoP CP KP lofP flLetterP vP) (privIslWP CP EP KP dZP)
    (privEvalCP CP EP KP dZP dLP clP lofP) (privExLabP CP EP KP dZP dLP clP lofP flLetterP vP)
    (privEvalWsP CP EP KP dZP flLetterP) (privCoresKP CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb)
    (privCopyLabKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP) (privStripsKP CP EP KP dZP dLP clP lofP slLP)

/-! ## The run equations -/

section Runs

variable (wl : ℕ → Word) (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (r : Record) (hinv : RunInv K r) (hf : r.faces ≠ []) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length)
  (hflat : Cat.flat r.program = flatD wl r.program)
  (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
  (hZ : DecZReads (Cat := Cat) (Ev := Ev) (K := K) dZP r)
  (hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := Cat) (Ev := Ev) (K := K) dZP dLP clP r.program t w)
  (varOf : ℕ → ℕ) (hv : ∀ v, vP.run (v, r) = varOf v)

include hinv hl hold hcov hroot in
/-- `D⁺` has an expansion at its content of the plane. -/
theorem privPrinted_hsQ :
    ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome := by
  obtain ⟨c, hc⟩ := Record.plusAt_rootNode Cat (Record.runStarts Cat K r) K r hl hold hinv.typed hcov hroot
  rw [show (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
    (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some c from hc]
  rfl

include hlof hinv hf hsP hZ hR in
theorem privEvalCP_run :
    (privEvalCP CP EP KP dZP dLP clP lofP).run r = (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 :=
  evalRunsP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR

include hfl hflat hZ in
theorem privEvalWsP_run : (privEvalWsP CP EP KP dZP flLetterP).run r = Record.evalProgram Cat Ev K r :=
  evalProgramP_run CP EP KP dZP flLetterP (K.arity + 1) wl hfl r hflat hZ

include hZ in
theorem privIslWP_run : (privIslWP CP EP KP dZP).run r = Record.privIsl Cat Ev K r :=
  islWordsP_run CP EP KP dZP (K.arity + 1) r hZ

include hlof hfl hinv hf hl hold hcov hroot hflat in
theorem pubDecoP_run : (pubDecoP CP KP lofP flLetterP).run r = Record.plusDecoProgram Cat wl K r := by
  have hwith := plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof
  have htag := plusTaggedP_run CP KP r hinv hf hl hold hcov hroot
  exact plusDecoRunP_run Cat wl K flLetterP _ r hfl hflat
    (fun i _ _ k => labSearchP_run Cat wl K (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP r hfl hflat htag
      hwith i k)

include hlof hfl hinv hf hl hold hcov hroot hflat hv in
theorem privPlusDecoP_run :
    (privPlusDecoP CP KP lofP flLetterP vP).run r = Record.privPlusDeco Cat wl K varOf r :=
  relabelProgP_privPlusDeco Cat wl K varOf _ vP r
    (pubDecoP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat) hv

include hlof hinv hf hsP hZ hR in
theorem privWTP_run :
    (privWTP CP EP KP dZP dLP clP lofP).run r = Record.privWordTags Cat Ev K (Record.runStarts Cat K r) r := by
  have hleg : ∀ i j o a, (legDP Cat K CP KP lofP K.arity).run ((i, (j, (o, a))), r) =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a).tokens :=
    fun i j o a => legDP_run Cat K CP KP lofP K.arity hlof r i j o a hinv.fixedArity
  exact privWordTags_run Cat Ev K _ _ r (privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (privTagsP_run CP EP KP dZP dLP clP (legDP Cat K CP KP lofP K.arity)
      (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r hinv
      (below_rootNode_nodup r hinv hf) hleg hZ hR) hsP

include hlof hfl hinv hf hl hold hcov hroot hflat in
theorem pubWTP_run : (pubWTP CP KP lofP).run r = Record.pubWordTags Cat K r := by
  have hleg : ∀ i j o a, (legDP Cat K CP KP lofP K.arity).run ((i, (j, (o, a))), r) =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a).tokens :=
    fun i j o a => legDP_run Cat K CP KP lofP K.arity hlof r i j o a hinv.fixedArity
  exact pubWordTags_run Cat K _ _ r (plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof)
    (pubTagsP_run CP KP (legDP Cat K CP KP lofP K.arity)
      (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r hinv
      (below_rootNode_nodup r hinv hf) hleg)
    (privPrinted_hsQ r hinv hl hold hcov hroot)

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv in
theorem privExLabP_run (e : ℕ × ℕ × CExpr P.R.signature) :
    (privExLabP CP EP KP dZP dLP clP lofP flLetterP vP).run ((e.1, e.2.1, nodeTok e.2.2), r) =
      Record.privExtraLab Cat Ev K (Record.runStarts Cat K r) varOf r e := by
  have hwith := plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof
  have htag := plusTaggedP_run CP KP r hinv hf hl hold hcov hroot
  have hdec := pubDecoP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat
  have hlens : ∀ s : ℕ × Bool, ((lensProgram.comp (pubDecoP CP KP lofP flLetterP)).run r).getD s.1 0 =
      (portWordAt (Record.tws Cat K r) s).length := by
    intro s
    rw [Program.comp_run, hdec, lensProgram_run, CompileProg.lensOf_getD]
    show ((Record.plusDecoProgram Cat wl K r).word s.1).length = _
    have := congrArg List.length (word_eraseDecorated (Record.plusDecoProgram Cat wl K r) s.1)
    rw [List.length_map, eraseDecorated_recordPlusDeco Cat wl K r hflat] at this
    rw [this, show Record.tws Cat K r = Cat.plusProgram r.program from rfl]
    unfold portWordAt
    split_ifs <;> simp [length_dualWord]
  refine privLabP_run Cat Ev K (Record.runStarts Cat K r) _ _ _ r
    (privWTP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (pubWTP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat) varOf ?_
    (privPrinted_hsQ r hinv hl hold hcov hroot) e
  intro e' he'
  rw [labVarP_run, wordExtraLab_eq_exLab Cat K r _ _ _
    (fun o m => xlabTableP_run Cat wl K _ _ flLetterP r hfl hflat htag hwith o m)
    (fun o => xlabBendP_run Cat wl K _ _ flLetterP r hfl hflat htag hwith o) hlens he', hv]

/-- The windows of length `wb` take the targets of the leaves of the evaluation expression off the transports. -/
def LeafWindows (slL dlL : ℕ → Bool) (wb : ℕ) (r : Record) : Prop :=
  ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 0 0, ∀ l s t,
    e.2.2 = .table l s t → l ≠ Cat.transLabel → slL l = false → dlL l = true →
      ((Record.evalProgram Cat Ev K r).word t.1).length ≤ wb

include hlof hfl hinv hf hsP hZ hR hflat in
theorem privCoresKP_run (slL dlL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) (hdl : ∀ l, dlLP.run l = dlL l)
    (hwin : LeafWindows (Cat := Cat) (Ev := Ev) (K := K) slL dlL wb r) :
    (privCoresKP CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb).run r =
      Record.privCores Cat Ev K (Record.runStarts Cat K r) slL dlL r := by
  have hs : slLP.run = slL := funext hsl
  have hd : dlLP.run = dlL := funext hdl
  have hc := privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR
  have hws := privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ
  rw [islandCoresP_run _ _ _ _ _ _ (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 r
    (by rw [Program.comp_run, tokensP_run, hc]) (by rw [hws, hs, hd]; exact hwin), hws, hs, hd]

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR in
theorem privStripsKP_run (slL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) :
    (privStripsKP CP EP KP dZP dLP clP lofP slLP).run r =
      Record.privStripCores Cat Ev K (Record.runStarts Cat K r) slL r := by
  have hs : slLP.run = slL := funext hsl
  have hc := privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR
  have hsQ := privPrinted_hsQ r hinv hl hold hcov hroot
  rw [← hs]
  exact privStripCoresP_run slLP _ _ _ Cat Ev K _ r r (by rw [Program.comp_run, tokensP_run, hc])
    (privWTP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (pubWTP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat)
    (le_of_eq (privTags_tagOK Cat Ev K _ r hsP).1.1) (le_of_eq (pubTags_tagOK Cat K r hsQ).1.1)

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv in
theorem privCopyLabKP_run (slL dlL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) (hdl : ∀ l, dlLP.run l = dlL l)
    (off k : ℕ) :
    (privCopyLabKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP).run ((off, k), r) =
      Record.privCopyLab Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r off k := by
  have hs : slLP.run = slL := funext hsl
  have hd : dlLP.run = dlL := funext hdl
  rw [← hs, ← hd]
  exact privCopyLabP_run Cat Ev wl K _ varOf slLP dlLP _ _ _ _ _ _ r off k
    (privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ)
    (pubDecoP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat)
    (privWTP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (pubWTP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat)
    (fun v => by simp [Program.comp_run, Program.fanout_run, hv]) hsP
    (privPrinted_hsQ r hinv hl hold hcov hroot)

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv in
theorem privP0CKP_run (slL dlL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) (hdl : ∀ l, dlLP.run l = dlL l)
    (hwin : LeafWindows (Cat := Cat) (Ev := Ev) (K := K) slL dlL wb r) :
    (privP0CKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb).run r =
      Record.privP0C Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r :=
  privP0CP_run Cat Ev wl K _ varOf _ _ slL dlL _ _ _ _ _ _ r
    (privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (privPlusDecoP_run CP KP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat varOf hv)
    (privIslWP_run CP EP KP dZP r hZ) (privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ)
    (fun e _ => privExLabP_run CP EP KP dZP dLP clP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat
      hsP hZ hR varOf hv e)
    (privCoresKP_run CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb wl hlof hfl r hinv hf hflat hsP hZ hR slL dlL
      hsl hdl hwin)
    (fun cw _ k _ => privCopyLabKP_run CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wl hlof hfl r hinv hf hl hold
      hcov hroot hflat hsP hZ hR varOf hv slL dlL hsl hdl cw.1 k)
    (privStripsKP_run CP EP KP dZP dLP clP lofP flLetterP slLP wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ
      hR slL hsl)

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv in
theorem privIn0KP_run (e : ℕ × ℕ × CExpr P.R.signature) :
    (privIn0KP CP EP KP dZP dLP clP lofP flLetterP vP).run ((e.1, e.2.1, nodeTok e.2.2), r) =
      Record.privInLab Cat Ev wl K (Record.runStarts Cat K r) varOf r e.1 e.2.1 0 := by
  rw [privInLabP_run Cat Ev wl K _ _ _ flLetterP _ _ vP varOf r hfl hflat
    (plusTaggedP_run CP KP r hinv hf hl hold hcov hroot) (plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof)
    (privWTP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (pubWTP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat)
    (privPrinted_hsQ r hinv hl hold hcov hroot) hv _ _ _
    (privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ)
    (privPlusDecoP_run CP KP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat varOf hv)
    (natProgram 0) _ e.2.1, natProgram_run]

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv in
theorem privInYKP_run (slL dlL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) (hdl : ∀ l, dlLP.run l = dlL l)
    (hwin : LeafWindows (Cat := Cat) (Ev := Ev) (K := K) slL dlL wb r) (e : ℕ × ℕ × CExpr P.R.signature) (a b : ℕ)
    (h : (eraseDecorated (Record.privP0C Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r)).getD
      (nodeTok e.2.2).2.2.1.1 .empty = .cat a b) :
    (privInYKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb).run ((e.1, e.2.1, nodeTok e.2.2), r) =
      Record.privInLab Cat Ev wl K (Record.runStarts Cat K r) varOf r e.1 e.2.1
        ((eraseDecorated (Record.privP0C Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r)).word a).length := by
  have hew : (eraseProgram.comp (privP0CKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb)).run r =
      eraseDecorated (Record.privP0C Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r) := by
    rw [Program.comp_run, eraseProgram_run, privP0CKP_run CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb wl hlof
      hfl r hinv hf hl hold hcov hroot hflat hsP hZ hR varOf hv slL dlL hsl hdl hwin]
  rw [privInLabP_run Cat Ev wl K _ _ _ flLetterP _ _ vP varOf r hfl hflat
    (plusTaggedP_run CP KP r hinv hf hl hold hcov hroot) (plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof)
    (privWTP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (pubWTP_run CP KP lofP flLetterP wl hlof hfl r hinv hf hl hold hcov hroot hflat)
    (privPrinted_hsQ r hinv hl hold hcov hroot) hv _ _ _
    (privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ)
    (privPlusDecoP_run CP KP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat varOf hv) _ _ e.2.1,
    privLeftLenP_run _ _ r a b (by rw [hew]; exact h), hew]

include hlof hfl hinv hf hl hold hcov hroot hflat hZ hv in
theorem privBaseKP_run {Y : Type} {eY : BitEncoding Y} (y : Y) :
    (privBaseKP CP EP KP dZP lofP flLetterP vP (eY := eY)).run (r, y) =
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length :=
  privPrefixLenTP_run Cat Ev wl K varOf _ _ r y
    (privPlusDecoP_run CP KP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat varOf hv)
    (privIslWP_run CP EP KP dZP r hZ)

include hlof hfl hinv hf hl hold hcov hroot hflat hsP hZ hR hv in
theorem privCopyBaseKP_run (slL dlL : ℕ → Bool) (hsl : ∀ l, slLP.run l = slL l) (hdl : ∀ l, dlLP.run l = dlL l)
    (hwin : LeafWindows (Cat := Cat) (Ev := Ev) (K := K) slL dlL wb r) {Y : Type} {eY : BitEncoding Y} (y : Y)
    (off : ℕ) :
    (privCopyBaseKP CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wb (eY := eY)).run (off, (r, y)) =
      Record.privCopyBase Cat Ev wl K (Record.runStarts Cat K r) slL dlL varOf r off :=
  privCopyBaseTP_run Cat Ev wl K _ varOf _ _ slL dlL _ _ _ _ _ _ r y
    (privEvalCP_run CP EP KP dZP dLP clP lofP hlof r hinv hf hsP hZ hR)
    (privPlusDecoP_run CP KP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat varOf hv)
    (privIslWP_run CP EP KP dZP r hZ) (privEvalWsP_run CP EP KP dZP flLetterP wl hfl r hflat hZ)
    (fun e _ => privExLabP_run CP EP KP dZP dLP clP lofP flLetterP vP wl hlof hfl r hinv hf hl hold hcov hroot hflat
      hsP hZ hR varOf hv e)
    (privCoresKP_run CP EP KP dZP dLP clP lofP flLetterP slLP dlLP wb wl hlof hfl r hinv hf hflat hsP hZ hR slL dlL
      hsl hdl hwin)
    (fun cw _ k _ => privCopyLabKP_run CP EP KP dZP dLP clP lofP flLetterP vP slLP dlLP wl hlof hfl r hinv hf hl hold
      hcov hroot hflat hsP hZ hR varOf hv slL dlL hsl hdl cw.1 k)
    (privStripsKP_run CP EP KP dZP dLP clP lofP flLetterP slLP wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ
      hR slL hsl) off

end Runs

end SymPlGH.Paper.Section14Record
