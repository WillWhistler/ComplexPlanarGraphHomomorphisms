module

public import SymPlGH.Paper.Section14RecordPlusDecoRunSearch
public import SymPlGH.Paper.Section14RecordPlusDecoRunMainR

/-!
# The labels of `D⁺` from the search, as programs (Section 14.10, Lemma 14.47; Lemma 14.23)

The context of the search of a record is computed from the expansions with markers and with readers, the program of
the expansion and the number of flattened nodes (`srP`, `srP_run`). On it run the search programs of the starts of the
ribbons and of the leaves of their own of the word nodes: the label of the letter `k` of a node (`labSearchP`, from
the start of the ribbon of its letter node `Record.spellNode`), the label of the reader after a transport
(`xlabTableP`) and the label of the normalised start found for a letter (`xlabBendP`). With them the decorated
program of the walk with read caps is a program (`plusP0RSearchP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run wordLens wordLensProgram wordLensProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  addP addP_run subP subP_run optCaseE optCaseE_run tokensP tokensP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))

/-! ## The context of the search as a program -/

/-- The number of flattened nodes of a record, as a program. -/
def n0P : Program Record ℕ recordData NB :=
  lengthProgram (decoFlatP (programP (Program.identity recordData)) flLetterP (constant _ LabB (0, 0)))

/-- The context of the chains of an expression, as a program. -/
def cctxRP (cP : Program Record (CExpr P.R.signature) recordData compressBits) : Program Record CCtx recordData CCtxB :=
  let ws := plusWsRP Cat flLetterP
  ws.fanout ((wordLensProgram.comp ws).fanout ((n0P flLetterP).fanout ((tokensP (R := P.R)).comp cP)))

/-- **The context of the search of a record, as a program.** -/
def srP : Program Record SrC recordData SrCB :=
  ((sctxProgram P.R.signature).comp (cctxRP Cat flLetterP withCP)).fanout
    ((cctxRP Cat flLetterP withCP).fanout (cctxRP Cat flLetterP tagCP))

section Run

variable (r : Record) (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : Cat.flat r.program = flatD wl r.program)
include hfl hflat

theorem plusWsRP_run : (plusWsRP Cat flLetterP).run r = Cat.plusProgram r.program := by
  rw [plusWsRP, Program.comp_run, eraseProgram_run,
    plusDecoP_runG Cat wl flLetterP (natProgram 0) hfl r (fun _ _ => 0) (fun _ _ _ _ => by simp [natProgram_run]) hflat,
    eraseDecorated_plusDeco Cat wl _ r.program hflat]

theorem n0P_run : (n0P flLetterP).run r = Cat.n0 r.program := by
  rw [n0P, lengthProgram_run, decoFlatP_run wl _ flLetterP _ hfl, length_decoFlat_flatD, PlusCatalogue.n0, hflat]
  rfl

theorem cctxRP_run (cP : Program Record (CExpr P.R.signature) recordData compressBits) :
    (cctxRP Cat flLetterP cP).run r = cctxOf (Record.tws Cat K r) (cP.run r) (Cat.n0 r.program) := by
  simp only [cctxRP, Program.fanout_run, Program.comp_run, plusWsRP_run Cat wl flLetterP r hfl hflat,
    wordLensProgram_run, n0P_run Cat wl flLetterP r hfl hflat, tokensP_run, cctxOf]
  rfl

omit hfl hflat in
theorem sctxP_cctx {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (n0 : ℕ) :
    (sctxProgram S).run (cctxOf ws c n0) = sctxOf ws c := by
  simp only [sctxProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, Program.identity_run,
    filterWithProgram_run, isLeafTokP_run, entProgram_run, cctxOf, sctxOf]
  rw [flatPairsP_run _ _ S ws c _ rfl rfl]

/-- **The program computes the context of the search** of a record, from its expansions with markers and with
readers. -/
theorem srP_run (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2) :
    (srP Cat tagCP withCP flLetterP).run r = Record.srCtx Cat K r := by
  simp only [srP, Program.fanout_run, Program.comp_run, cctxRP_run Cat wl K flLetterP r hfl hflat, hwith, htag,
    Record.srCtx]
  rw [sctxP_cctx]

end Run

/-! ## The search on a record -/

section Search

variable {X : Type} {eX : BitEncoding X} (rP : Program X Record eX recordData)

/-- The context of the search of the record of an input. -/
abbrev srOf : Program X SrC eX SrCB := (srP Cat tagCP withCP flLetterP).comp rP

/-- **The start of the ribbon of `ℓ`, as a program on a record.** -/
def startSeedP (ℓP : Program X ℕ eX NB) : Program X (Option (ℕ × ℕ)) eX (optionBitEncoding NNB) :=
  startSeedS (P := P) (srOf Cat tagCP withCP flLetterP rP) ℓP

/-- **The label of a start, as a program on a record.** -/
def startLabelP (xP : Program X (ℕ × ℕ) eX NNB) : Program X ℕ eX NB :=
  startLabelS (srOf Cat tagCP withCP flLetterP rP) xP

/-- **The search for a letter, as a program on a record.** -/
def letterWalkP (xP : Program X (ℕ × ℕ) eX NNB) : Program X (Option ((ℕ × ℕ) × List SSC)) eX (optionBitEncoding WCB) :=
  letterWalkS (P := P) (srOf Cat tagCP withCP flLetterP rP) xP

/-- **The reader after a transport, as a program on a record.** -/
def bankWalkP (oP mP : Program X ℕ eX NB) : Program X (Option ((ℕ × ℕ) × List SSC)) eX (optionBitEncoding WCB) :=
  bankWalkS (srOf Cat tagCP withCP flLetterP rP) oP mP

/-- **The normalised start, as a program on a record.** -/
def normStartP (wP : Program X ((ℕ × ℕ) × List SSC) eX WCB) : Program X (Option ((ℕ × ℕ) × List SSC)) eX
    (optionBitEncoding WCB) :=
  normStartS (srOf Cat tagCP withCP flLetterP rP) wP

variable (x : X) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat (rP.run x).program = flatD wl (rP.run x).program)
  (htag : tagCP.run (rP.run x) = (Record.plusTagged Cat K (rP.run x)).2)
  (hwith : withCP.run (rP.run x) = (Record.plusWith Cat (Record.runStarts Cat K (rP.run x)) K (rP.run x)).2)
include hfl hflat htag hwith

theorem srOf_run : (srOf Cat tagCP withCP flLetterP rP).run x = Record.srCtx Cat K (rP.run x) := by
  rw [Program.comp_run]; exact srP_run Cat wl K tagCP withCP flLetterP _ hfl hflat htag hwith

theorem startSeedP_run (ℓP : Program X ℕ eX NB) :
    (startSeedP Cat tagCP withCP flLetterP rP ℓP).run x = Record.startSeed Cat K (rP.run x) (ℓP.run x) :=
  startSeedS_record Cat K _ _ ℓP x (srOf_run Cat wl K tagCP withCP flLetterP rP x hfl hflat htag hwith)

theorem startLabelP_run (xP : Program X (ℕ × ℕ) eX NNB) :
    (startLabelP Cat tagCP withCP flLetterP rP xP).run x = Record.startLabel Cat K (rP.run x) (xP.run x) :=
  startLabelS_record Cat K _ _ xP x (srOf_run Cat wl K tagCP withCP flLetterP rP x hfl hflat htag hwith)

theorem letterWalkP_run (xP : Program X (ℕ × ℕ) eX NNB) :
    (letterWalkP Cat tagCP withCP flLetterP rP xP).run x = (Record.letterWalk Cat K (rP.run x) (xP.run x)).map chainCode :=
  letterWalkS_record Cat K _ _ xP x (srOf_run Cat wl K tagCP withCP flLetterP rP x hfl hflat htag hwith)

theorem bankWalkP_run (oP mP : Program X ℕ eX NB) :
    (bankWalkP Cat tagCP withCP flLetterP rP oP mP).run x =
      (Record.bankWalk Cat K (rP.run x) (oP.run x) (mP.run x)).map chainCode :=
  bankWalkS_record Cat K _ _ oP mP x (srOf_run Cat wl K tagCP withCP flLetterP rP x hfl hflat htag hwith)

theorem normStartP_run (wP : Program X ((ℕ × ℕ) × List SSC) eX WCB) (w : (ℕ × ℕ) × List StartStep)
    (hw : wP.run x = chainCode w) :
    (normStartP Cat tagCP withCP flLetterP rP wP).run x = (Record.normStart Cat K (rP.run x) w).map chainCode :=
  normStartS_record Cat K _ _ wP x (srOf_run Cat wl K tagCP withCP flLetterP rP x hfl hflat htag hwith) w hw

end Search

/-! ## The labels from the search -/

section Labels

/-- The letter node of the letter `k` of the node `i` of a record, as a program (`Record.spellNode`). -/
def spellNodeP : Program LX ℕ LXB NB :=
  let i := (projectFirst NB NB).comp (projectFirst LabB recordData)
  let k := (projectSecond NB NB).comp (projectFirst LabB recordData)
  let prog := programP lRec
  let code := wordNodeCodeProgram.comp (getDP i prog .empty)
  let t := (projectFirst NB _).comp code
  ifProgram (orB (isNatProgram t 1) (isNatProgram t 2))
    (addP (addP (addP (natProgram 1) (sumP (mapWithProgram (takeP i prog) (blockLenProgram flLetterP))))
      (natMulProgram (natProgram 3) (subP (subP (lengthProgram (flLetterP.comp (codeLetterP code))) (natProgram 1)) k))) (natProgram 1))
    (natProgram 0)

theorem blocksLen_eq : ∀ ws : WordProgram, blocksLen wl ws = (ws.map (blockLen wl)).sum
  | [] => rfl
  | n :: ws => by simp [blocksLen, blocksLen_eq ws]

theorem spellNodeP_run (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (i k : ℕ) (r : Record) :
    (spellNodeP flLetterP).run ((i, k), r) = Record.spellNode wl r i k := by
  unfold spellNodeP Record.spellNode
  simp only [orB, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, getDP_run, programP_run, constant_run, addP_run, natProgram_run, sumP_run, mapWithProgram_run,
    takeP_run, blockLenProgram_run wl flLetterP hfl, natMulProgram_run, subP_run, lengthProgram_run, codeLetterP, Program.fanout_run,
    hfl, blocksLen_eq]
  cases r.program.getD i .empty with
  | letter c o => cases o <;> simp [Direct.wordNodeCode] <;> omega
  | _ => simp [Direct.wordNodeCode]

/-- A start or the letter `(0, 0)`, as a program. -/
abbrev getDOptP {Y : Type} {eY : BitEncoding Y} (o : Program Y (Option (ℕ × ℕ)) eY (optionBitEncoding NNB)) :
    Program Y (ℕ × ℕ) eY NNB :=
  optCaseE o (entProgram NNB) (constant _ NNB (0, 0))

theorem getDOptP_run {Y : Type} {eY : BitEncoding Y} (o : Program Y (Option (ℕ × ℕ)) eY (optionBitEncoding NNB))
    (y : Y) : (getDOptP o).run y = (o.run y).getD (0, 0) := by
  rw [getDOptP, optCaseE_run]; cases o.run y <;> simp [constant_run]

/-- The context of the search of the record of a label. -/
abbrev srL : Program LX SrC LXB SrCB := srOf Cat tagCP withCP flLetterP lRec

/-- **The labels of the letters of the spellings from the search**: the label of the start of the ribbon of the
letter node. -/
def labSearchP : Program LX ℕ LXB NB :=
  startLabelS (srL Cat tagCP withCP flLetterP)
    (getDOptP (startSeedS (P := P) (srL Cat tagCP withCP flLetterP) (spellNodeP flLetterP)))

/-- **The label of the reader after a transport, from the search.** -/
def xlabTableP : Program LX ℕ LXB NB :=
  startLabelS (srL Cat tagCP withCP flLetterP)
    (getDOptP (startOfP (bankWalkS (srL Cat tagCP withCP flLetterP)
      ((projectFirst NB NB).comp (projectFirst LabB recordData)) ((projectSecond NB NB).comp (projectFirst LabB recordData)))))

/-- **The label of the normalised start found for a letter, from the search.** -/
def xlabBendP : Program LX ℕ LXB NB :=
  startLabelS (srL Cat tagCP withCP flLetterP)
    (getDOptP (startOfP (letterNormS (P := P) (srL Cat tagCP withCP flLetterP) (projectFirst LabB recordData))))

variable (r : Record) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
  (hflat : Cat.flat r.program = flatD wl r.program) (htag : tagCP.run r = (Record.plusTagged Cat K r).2)
  (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
include hfl hflat htag hwith

theorem srL_run (lab : ℕ × ℕ) : (srL Cat tagCP withCP flLetterP).run (lab, r) = Record.srCtx Cat K r :=
  srOf_run Cat wl K tagCP withCP flLetterP lRec (lab, r) hfl hflat htag hwith

theorem labSearchP_run (i k : ℕ) :
    (labSearchP Cat tagCP withCP flLetterP).run ((i, k), r) = (Record.plusLab Cat wl K r i k).1 := by
  have hs := srL_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith (i, k)
  rw [labSearchP, startLabelS_record Cat K r _ _ _ hs, getDOptP_run,
    startSeedS_record Cat K r _ _ _ hs, spellNodeP_run wl flLetterP hfl]
  rfl

theorem xlabTableP_run (o m : ℕ) : (xlabTableP Cat tagCP withCP flLetterP).run ((o, m), r) =
    Record.startLabel Cat K r (((Record.bankWalk Cat K r o m).map Prod.fst).getD (0, 0)) := by
  have hs := srL_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith (o, m)
  rw [xlabTableP, startLabelS_record Cat K r _ _ _ hs, getDOptP_run, startOfP_run,
    bankWalkS_record Cat K r _ _ _ _ hs, Option.map_map]
  rfl

theorem xlabBendP_run (o : ℕ) : (xlabBendP Cat tagCP withCP flLetterP).run ((o, 0), r) =
    Record.startLabel Cat K r ((((Record.letterWalk Cat K r (o, 0)).bind (Record.normStart Cat K r)).map
      Prod.fst).getD (0, 0)) := by
  have hs := srL_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith (o, 0)
  rw [xlabBendP, startLabelS_record Cat K r _ _ _ hs, getDOptP_run, startOfP_run,
    letterNormS_record Cat K r _ _ _ hs, Option.map_map]
  rfl

/-- **The decorated program of the walk with read caps is a program** (`Record.plusP0R`), labelled by the search for
the starts of the ribbons (`labSearchP`), for the readers after a transport (`xlabTableP`) and for the normalised
starts of the letters (`xlabBendP`). -/
theorem plusP0RSearchP_run :
    (plusP0RRunP Cat withCP flLetterP (labSearchP Cat tagCP withCP flLetterP) (xlabTableP Cat tagCP withCP flLetterP)
      (xlabBendP Cat tagCP withCP flLetterP)).run r = Record.plusP0R Cat wl K r :=
  plusP0RRunP_run Cat wl K withCP flLetterP _ _ _ r hwith hfl hflat
    (fun i _ _ k => labSearchP_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith i k)
    (fun o m => xlabTableP_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith o m)
    (fun o => xlabBendP_run Cat wl K tagCP withCP flLetterP r hfl hflat htag hwith o)

end Labels

end SymPlGH.Paper.Section14Record
