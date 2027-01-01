module

public import SymPlGH.Paper.Section14RecordAssemblyFinalPrinter
public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchLabels
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Evaluation.Odd.Record.ColourCodes

/-!
# The expansions with markers and with readers printed by programs (Section 14.10; Lemma 14.37)

The expansion `D⁺` of a record with a marker on every leg (`Record.plusTagged`) and the expansion with readers at the
starts of the runs (`Record.plusWith` at `Record.runStarts`, which is `Record.plus`) are printed by the program of the
expansion of a record (`plusP`), with the pieces at the legs printed by `legTagP` (the marker of a leg,
`PlusCatalogue.legTag`) and by `legDP` (the legs of `D⁺`). Both are the expansions at every closed record of the run
(`plusTaggedP_run`, `plusRunsP_run`). From them the search for the starts of the ribbons labels the decorated program
of the walk with read caps (`Record.plusP0R`, `plusP0RSearchP_run`), and the expansion of the outcomes of the run with
this decorated program is a program (`Section14Pieces.plusDecoOutcomeP_run`, `Section14Pieces.plusDecoProgramWith_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run)
open SymPlGH.Evaluation.Odd.Record (natPairProgram natPairProgram_run)

/-! ## The marker of a leg as a program -/

section Tag

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)

/-- The code of the leg of a leg context, as a program. -/
def legCodeP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) ℕ LegCtxB natBitEncoding :=
  natPairProgram.comp (lgI.fanout (natPairProgram.comp (lgJ.fanout lgO)))

theorem legCodeP_run (r : Record) (i j o : ℕ) (a : Letter) :
    legCodeP.run ((i, (j, (o, a))), r) = legCode i j o := by
  simp only [legCodeP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    natPairProgram_run, legCode]

/-- **The marker of a leg as a program**: the token of the crossing of the dual leaf of the letter of the leg with
itself, labelled by the code of the leg. -/
def legTagP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken) LegCtxB TB :=
  let port : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (ℕ × Bool) LegCtxB PB :=
    (leafAddrP CP (programP lgR) lgA).fanout (constant LegCtxB BB true)
  singleProgram ((constant LegCtxB natBitEncoding 2).fanout (legCodeP.fanout (port.fanout port)))

/-- **The program prints the marker of every leg.** -/
theorem legTagP_run (r : Record) (i j o : ℕ) (a : Letter) :
    (legTagP CP).run ((i, (j, (o, a))), r) = (Cat.legTag r.program i j o a).tokens := by
  simp only [legTagP, singleProgram_run, Program.fanout_run, constant_run, legCodeP_run, leafAddrP_run, programP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, PlusCatalogue.legTag, CExpr.tokens]

end Tag

/-! ## The two expansions as programs -/

section Expansions

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (lofP : Program Letter ℕ PB natBitEncoding)

/-- **The expansion of a record with a marker on every leg, as a program.** -/
def plusTaggedP : Program Record (CExpr P.R.signature) recordData compressBits :=
  plusP CP KP (legTagP CP) (K.arity + 1)

/-- **The expansion of a record with readers at the starts of its runs, as a program.** -/
def plusRunsP : Program Record (CExpr P.R.signature) recordData compressBits :=
  plusP CP KP (legDP Cat K CP KP lofP K.arity) (K.arity + 1)

/-- **The program prints the expansion with a marker on every leg** at every record of the run with a face whose
words are listed and old and whose content of the plane is a well-typed covered node. -/
theorem plusTaggedP_run (r : Record) (hinv : RunInv K r) (hf : r.faces ≠ []) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length) :
    (plusTaggedP CP KP).run r = (Record.plusTagged Cat K r).2 := by
  obtain ⟨src, tgt, hlg, -⟩ := hinv.typed r.rootNode hroot
  obtain ⟨c, hc⟩ := Record.plusFrom_some hl hold hinv.typed hcov hlg
  have hs : ((Cat.plusFrom r.program ((fun r : Record => Cat.legTag r.program) r) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome := by
    rw [show (Cat.plusFrom r.program ((fun r : Record => Cat.legTag r.program) r) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none = some c from hc]
    rfl
  exact plusP_run_of_faces CP KP (legTagP CP) (fun r => Cat.legTag r.program) r hinv hf hs
    (fun i j o a => legTagP_run CP r i j o a)

/-- **The program prints the expansion with readers at the starts of the runs** (`Record.plus`) at every record of
the run with a face whose words are listed and old and whose content of the plane is a well-typed covered node. -/
theorem plusRunsP_run (r : Record) (hinv : RunInv K r) (hf : r.faces ≠ []) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length)
    (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) :
    (plusRunsP CP KP lofP).run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 := by
  obtain ⟨c, hroot'⟩ := Record.plusAt_rootNode Cat (Record.runStarts Cat K r) K r hl hold hinv.typed hcov hroot
  have hs : ((Cat.plusFrom r.program ((fun r : Record =>
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome := by
    rw [show (Cat.plusFrom r.program ((fun r : Record =>
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none = some c from hroot']
    rfl
  exact plusP_run_of_faces CP KP (legDP Cat K CP KP lofP K.arity)
    (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r hinv hf hs
    (fun i j o a => legDP_run Cat K CP KP lofP K.arity hlof r i j o a hinv.fixedArity)

end Expansions

/-! ## The decorated program of the walk on the expansions -/

section Deco

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (lofP : Program Letter ℕ PB natBitEncoding) (flLetterP : Program Letter Word PB (listBitEncoding PB))

/-- **The expansion `D⁺` of a record with the decorated program of the walk with read caps, as a program**: the
expansion with readers at the starts of the runs, and the decorated program labelled by the search for the starts of
the ribbons on the two expansions. -/
def plusP0RPairP : Program Record (CExpr P.R.signature × DecoProgram) recordData
    (prodBitEncoding compressBits decoProgramBits) :=
  (plusRunsP CP KP lofP).fanout
    (plusP0RRunP Cat (plusRunsP CP KP lofP) flLetterP
      (labSearchP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP)
      (xlabTableP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP)
      (xlabBendP Cat (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP))

/-- **The program prints the expansion `D⁺` with the decorated program of the walk with read caps** at every record
of the run with a face whose words are listed and old and whose content of the plane is a well-typed covered node. -/
theorem plusP0RPairP_run (wl : ℕ → Word) (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hinv : RunInv K r) (hf : r.faces ≠ []) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length) :
    (plusP0RPairP CP KP lofP flLetterP).run r =
      ((Record.plusWith Cat (Record.runStarts Cat K r) K r).2, Record.plusP0R Cat wl K r) := by
  have hwith := plusRunsP_run CP KP lofP r hinv hf hl hold hcov hroot hlof
  have htag := plusTaggedP_run CP KP r hinv hf hl hold hcov hroot
  rw [plusP0RPairP, Program.fanout_run, hwith,
    plusP0RSearchP_run Cat wl K (plusTaggedP CP KP) (plusRunsP CP KP lofP) flLetterP r hfl hflat htag hwith]

end Deco

/-! ## The expansion of the outcomes of the run -/

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- The record read when there is no outcome. -/
def outcomeBlank : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩

/-- **The record of an outcome of the run, as a program.** -/
def outcomeRecordP : Program (Option (Record × ℕ)) Record
    (optionBitEncoding (prodBitEncoding recordData natBitEncoding)) recordData :=
  (projectFirst recordData natBitEncoding).comp
    (optionGetD (prodBitEncoding recordData natBitEncoding) (outcomeBlank, 0))

@[simp] theorem outcomeRecordP_run (r : Record) (root : ℕ) : outcomeRecordP.run (some (r, root)) = r := by
  simp [outcomeRecordP, Program.comp_run, optionGetD_run, projectFirst_run]

/-- **The closed record of an outcome of the run has what the programs of the expansions need**: the invariants of
the run, a face, listed and old words, and a well-typed covered content of the plane. -/
theorem outcome_printFacts
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    {x : Input D} {r : Record} {root : ℕ} (hout : (S.run x).outcome = some (r, root)) :
    RunInv S.K r ∧ r.faces ≠ [] ∧ S.cat.WordsListed r.program ∧ r.Covered S.cat S.K ∧
      r.rootNode < r.exprs.length := by
  obtain ⟨hcl, -, -, -, hi, hp, -, -, hlt, -, -⟩ := S.outcome_spec hout
  obtain ⟨_, _, _, hpc⟩ := hv
  obtain ⟨hc, -⟩ := hpc x r root hout
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; simp
  exact ⟨hi, hf, hc.listed, hp.covered, hlt⟩

variable (CP : S.cat.Programs) (KP : S.K.PlusPrograms) (lofP : Program Letter ℕ PB natBitEncoding)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))

/-- **The expansion `D⁺` of the outcomes of the run with the decorated program of the walk with read caps, as a
program** on the outcomes. -/
def plusDecoOutcomeP : Program (Option (Record × ℕ)) (CExpr S.plusData.R.signature × DecoProgram)
    (optionBitEncoding (prodBitEncoding recordData natBitEncoding)) (prodBitEncoding compressBits decoProgramBits) :=
  (plusP0RPairP CP KP lofP flLetterP).comp outcomeRecordP

/-- **The program prints the expansion `D⁺` of the closed record of every outcome of the run with the decorated
program of the walk with read caps** (`Record.plusP0R`). -/
theorem plusDecoOutcomeP_run (wl : ℕ → Word) (hlof : ∀ a, lofP.run a = (S.plusData.X.letterOf a).val)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : ∀ ws, S.cat.flat ws = flatD wl ws)
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program)
    {x : Input D} {r : Record} {root : ℕ} (hout : (S.run x).outcome = some (r, root)) :
    (S.plusDecoOutcomeP CP KP lofP flLetterP).run (some (r, root)) =
      ((Record.plus S.plusData S.cat S.K r).2, Record.plusP0R S.cat wl S.K r) := by
  obtain ⟨hinv, hf, hl, hcov, hroot⟩ := S.outcome_printFacts hv hout
  rw [plusDecoOutcomeP, Program.comp_run, outcomeRecordP_run]
  exact plusP0RPairP_run CP KP lofP flLetterP wl hlof hfl r (hflat r.program) hinv hf hl (hold x r root hout) hcov
    hroot

include CP KP in
/-- **The expansion of the outcomes of the run with its decorated program is computed in polynomial time**
(`PlusDecoProgramWith` at `Record.plus`), from programs of the catalogue, of the kit, of the letters of the datum and
of the strings of the letters, with the facts of the catalogue on the programs of the outcomes. -/
theorem plusDecoProgramWith_of (wl : ℕ → Word) (hlof : ∀ a, lofP.run a = (S.plusData.X.letterOf a).val)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : ∀ ws, S.cat.flat ws = flatD wl ws)
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program) :
    PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData :=
  ⟨S.plusDecoOutcomeP CP KP lofP flLetterP, fun _ _ _ hout => by
    rw [S.plusDecoOutcomeP_run CP KP lofP flLetterP wl hlof hfl hflat hv hold hout]⟩

include CP KP in
/-- **The expression of every input with the decorated program of the walk with read caps is computed in polynomial
time**: a program on the inputs whose value at every input with an outcome `(r, root)` of the run is the expansion
`D⁺` of `r` with `Record.plusP0R`. -/
theorem exists_exprDecoP_plusP0R (wl : ℕ → Word) (hlof : ∀ a, lofP.run a = (S.plusData.X.letterOf a).val)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : ∀ ws, S.cat.flat ws = flatD wl ws)
    (hv : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)))
    (hold : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program) :
    ∃ exprDecoP : Program (Input D) (CExpr S.plusData.R.signature × DecoProgram) (InputBits D)
        (prodBitEncoding compressBits decoProgramBits),
      ∀ x r root, (S.run x).outcome = some (r, root) →
        exprDecoP.run x = ((Record.plus S.plusData S.cat S.K r).2, Record.plusP0R S.cat wl S.K r) := by
  obtain ⟨outP, hout⟩ := S.runOutcomeProgram
  refine ⟨(S.plusDecoOutcomeP CP KP lofP flLetterP).comp outP, fun x r root h => ?_⟩
  rw [Program.comp_run, hout, h, S.plusDecoOutcomeP_run CP KP lofP flLetterP wl hlof hfl hflat hv hold h]

end Section14Pieces

end SymPlGH.Paper.Section14Record
