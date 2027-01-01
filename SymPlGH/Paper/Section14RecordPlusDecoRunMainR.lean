module

public import SymPlGH.Paper.Section14RecordPlusDecoRunMain
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowTurns
public import SymPlGH.Paper.Section14RecordPlusDecoRunTurns

/-!
# The decorated program of the walk on `D⁺` with read caps as a program (Section 14.10, Lemma 14.47;
Lemma 14.23)

The leaves of their own of the word nodes of `D⁺` with read caps (`wordExtras`) are a map over the tokens of the word
nodes: the letter of a cup or a cap is the first letter of the word of its port, the letter of a table entry the first
letter of its target (`exLetterRP`), read off the windows of length one of the words of the program; the label of a
table entry is the variable of the start of the run of the letter after its source, read with the lengths of the
words of the program, and the label of the other word nodes the variable of the start of the run of their first letter
(`exLabRP`). The decorated program of the walk on the expansion of a closed record with read caps (`Record.plusP0R`) is
then printed by `plusP0RRunP` (`plusP0RRunP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run matePort matePort_run eraseProgram eraseProgram_run
  windowsProgram windowsProgram_run WInfo WIB winfo windowsOf windowsOf_getD flipL lensProgram lensProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run getDP getDP_run isNatProgram isNatProgram_run tokensP tokensP_run)

/-! ## The letters and the labels of the leaves of their own from the tokens -/

/-- **The label of the leaf of its own of a word node with read caps, from its token**: at a table entry the label
`labT` of the letter after its source, elsewhere the label `labB` of the first letter. -/
def wordExtraLabT (labT labB : ℕ × ℕ → ℕ) (lens : List ℕ) (t : CToken) (o : ℕ) : ℕ × ℕ :=
  if t.1 = 2 then (labT (o, lens.getD t.2.2.1.1 0), 0) else (labB (o, 0), 0)

section Tok

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L₀}

theorem wordExtraLab_nodeTok (labT labB : ℕ × ℕ → ℕ) (lens : List ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      wordExtraLabT labT labB lens (nodeTok e.2.2) e.2.1 =
        (match e.2.2 with | .table _ s _ => (labT (e.2.1, lens.getD s.1 0), 0) | _ => (labB (e.2.1, 0), 0))
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact wordExtraLab_nodeTok labT labB lens f _ _ e h
      · exact wordExtraLab_nodeTok labT labB lens g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact wordExtraLab_nodeTok labT labB lens f _ _ e h
      · exact wordExtraLab_nodeTok labT labB lens g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLabT, nodeTok, CExpr.tokens]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLabT, nodeTok, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLabT, nodeTok, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLabT, nodeTok, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

end Tok

/-! ## The leaves of their own with read caps as a program -/

section ExtrasProg

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L₀}
  {I : Type} {eI : BitEncoding I}
  (cP : Program I (CExpr R₀.signature) eI compressBits) (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (lensP : Program I (List ℕ) eI LNB) (xlabTP xlabBP : Program ((ℕ × ℕ) × I) ℕ (prodBitEncoding LabB eI) NB)

/-- The leaf of the context of a word node. -/
abbrev exLeaf : Program (EX I) ℕ (EXB eI) NB := (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram _))

/-- **The label of the leaf of its own with read caps** in the context of a word node. -/
def exLabRP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB :=
  ifProgram (isNatProgram (tagP exTok) 2)
    ((xlabTP.comp ((exLeaf.fanout (getDP ((projectFirst NB BB).comp exPort) (inProgram lensP) 0)).fanout
      (projectSecond _ eI))).fanout (natProgram 0))
    ((xlabBP.comp ((exLeaf.fanout (natProgram 0)).fanout (projectSecond _ eI))).fanout (natProgram 0))

theorem exLabRP_run (i : I) (e : ℕ × ℕ × CToken) :
    (exLabRP lensP xlabTP xlabBP).run (e, i) =
      wordExtraLabT (fun x => xlabTP.run (x, i)) (fun x => xlabBP.run (x, i)) (lensP.run i) e.2.2 e.2.1 := by
  unfold exLabRP wordExtraLabT
  by_cases h2 : e.2.2.1 = 2 <;> simp [h2, getDP_run, inProgram_run, exPort, exTok]

/-- **The labels of the leaves of their own with read caps** from the program of the labels. -/
theorem exLabRP_wordNodes (cP : Program I (CExpr R₀.signature) eI compressBits) (i : I) :
    ∀ e ∈ wordNodesFrom (cP.run i) 0 0, (exLabRP lensP xlabTP xlabBP).run ((e.1, e.2.1, nodeTok e.2.2), i) =
      (match e.2.2 with
        | .table _ s _ => (xlabTP.run ((e.2.1, (lensP.run i).getD s.1 0), i), 0)
        | _ => (xlabBP.run ((e.2.1, 0), i), 0)) := fun e he => by
  rw [exLabRP_run]
  exact wordExtraLab_nodeTok (fun x => xlabTP.run (x, i)) (fun x => xlabBP.run (x, i)) (lensP.run i) (cP.run i) 0 0 e
    he

end ExtrasProg

/-! ## The decorated program of the walk with read caps -/

section P0R

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (faR : Program (WordProgram × ℕ) ℕ (prodBitEncoding programBits NB) NB)
  (fixedP : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB UVB) (optionBitEncoding NB))
  (wlP : Program Letter Word PB (listBitEncoding PB))
  (detSrcP : Program (RTree × (WordProgram × ℕ)) Word (prodBitEncoding rtreeBits (prodBitEncoding programBits NB))
    (listBitEncoding PB))
  (sideP : Program Letter Bool PB BB) (rwP : Program (Bool × ℕ) Letter (prodBitEncoding BB NB) PB)
  (labSP : Program LX ℕ LXB NB) (xlabTP xlabBP : Program ((ℕ × ℕ) × Record) ℕ (prodBitEncoding LabB recordData) NB)

/-- **The decorated program of the walk on the expansion of a record with read caps, as a program**: the decorated
program of the expansion, labelled by `labSP`, then the leaves of their own of the word nodes with read caps,
labelled by `xlabTP` at the tables and by `xlabBP` elsewhere. -/
def plusP0RRunP : Program Record DecoProgram recordData decoProgramBits :=
  appP (plusDecoRunP Cat flLetterP labSP)
    (wordExtrasP withCP (plusWsRP Cat flLetterP)
      (exLabRP (lensProgram.comp (plusDecoRunP Cat flLetterP labSP)) xlabTP xlabBP))

/-- **The program prints the decorated program of the walk with read caps** (`Record.plusP0R`), when `labSP` gives the
labels of the starts of the ribbons (`Record.plusLab`), `xlabTP` the label of the reader after a transport
(`Record.bankWalk`) and `xlabBP` the label of the normalised start found for a letter (`Record.letterWalk`,
`Record.normStart`), both by `Record.startLabel`. -/
theorem plusP0RRunP_run (r : Record)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : Cat.flat r.program = flatD wl r.program)
    (hlab : ∀ i < r.program.length, (∃ c o, r.program.getD i .empty = .letter c o) →
      ∀ k, labSP.run ((i, k), r) = (Record.plusLab Cat wl K r i k).1)
    (hxT : ∀ o m, xlabTP.run ((o, m), r) =
      Record.startLabel Cat K r (((Record.bankWalk Cat K r o m).map Prod.fst).getD (0, 0)))
    (hxB : ∀ o, xlabBP.run ((o, 0), r) = Record.startLabel Cat K r
      ((((Record.letterWalk Cat K r (o, 0)).bind (Record.normStart Cat K r)).map Prod.fst).getD (0, 0))) :
    (plusP0RRunP Cat withCP flLetterP labSP xlabTP xlabBP).run r = Record.plusP0R Cat wl K r := by
  have hdec := plusDecoRunP_run Cat wl K flLetterP labSP r hfl hflat hlab
  unfold plusP0RRunP Record.plusP0R
  rw [appP_run, hdec, wordExtrasP_run withCP (plusWsRP Cat flLetterP) _ r _ (exLabRP_wordNodes _ xlabTP xlabBP withCP r)]
  have hws : (plusWsRP Cat flLetterP).run r = Cat.plusProgram r.program := by
    rw [plusWsRP, Program.comp_run, eraseProgram_run,
      plusDecoP_runG Cat wl flLetterP (natProgram 0) hfl r (fun _ _ => 0) (fun _ _ _ _ => by simp [natProgram_run]) hflat,
      eraseDecorated_plusDeco Cat wl _ r.program hflat]
  have hlens : ∀ s : ℕ × Bool, (lensProgram.run (Record.plusDecoProgram Cat wl K r)).getD s.1 0 =
      (portWordAt (Cat.plusProgram r.program) s).length := by
    intro s
    rw [lensProgram_run, CompileProg.lensOf_getD]
    show ((Record.plusDecoProgram Cat wl K r).word s.1).length = _
    have := congrArg List.length (word_eraseDecorated (Record.plusDecoProgram Cat wl K r) s.1)
    rw [List.length_map, eraseDecorated_recordPlusDeco Cat wl K r hflat] at this
    rw [this]
    unfold portWordAt
    split_ifs <;> simp [length_dualWord]
  rw [Program.comp_run, hdec, hws, hwith]
  congr 1
  unfold wordExtras
  apply List.map_congr_left
  intro e _
  obtain ⟨off, o, c⟩ := e
  cases c <;> simp only [Record.wordExtraLab, Record.extraSeed, Record.extraWalk, hxT, hxB, hlens] <;> rfl

end P0R

end SymPlGH.Paper.Section14Record
