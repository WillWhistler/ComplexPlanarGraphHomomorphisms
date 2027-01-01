module

public import SymPlGH.Paper.Section14RecordPlusDecoRunLegsD
public import SymPlGH.Paper.Section14DiscLinkedDefs
public import SymPlGH.Even.Direct.Compile.CompileProgramElim

/-!
# The legs of the discs as a program (Lemma 14.36)

The start of a run of the discs at a leg (`Record.discStarts`) is read off the node of the leg: at a map of a rotated
form the sources `o = 0` of the local tensors `(i, 0)` and `(i, 1)`, elsewhere the start of `Record.runStarts`
(`discStartLP`, `discStartLP_run`). A program of starts `stP` gives the tokens of the leg with the selection of the label
at an output read forwards, a reader at a start of `stP`, the identity of the leaf of the letter elsewhere
(`legTokWithP`); they are the tokens of the standard leg at the tests the program computes (`legOfWith`,
`legTokWithP_run`), for every record. So the expressions are printed in `compressBits` (`legWithP`). At the starts of
the discs this is the program of the legs of the discs (`discLegP`); where the fixed tensors of the record have at
most `b` letters, it prints `Record.discLeg` (`discLegP_run_discLeg`). At the starts of `Record.runStarts` it prints
the legs of `D⁺` (`runLegP`, `runLegP_run_stdLegS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run tokOn tokOn_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run
  singleProgram singleProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (CP : Cat.Programs) (KP : K.PlusPrograms) (lofP : Program Letter ℕ PB NB) (b : ℕ)

/-- The bound of the words of the fixed tensors of a record. -/
abbrev FixedWordsLE (b : ℕ) (r : Record) : Prop :=
  ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
    | _ => True

/-- The outputs read forwards of a leg, as a program. -/
abbrev lgFwdP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB :=
  fwdOutP lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP)

/-- The starts of `Record.runStarts` at a leg, as a program. -/
abbrev lgStartP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB :=
  legStartP Cat lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP)

theorem lgFwdP_run (r : Record) (hb : FixedWordsLE b r) (i j o : ℕ) (a : Letter) :
    (lgFwdP Cat K CP KP b).run ((i, (j, (o, a))), r) = Record.fwdOut Cat K r i j o := by
  have hdet : ∀ t w, r.exprs.getD i (.cup 0) = .detached t w →
      (lgWords Cat K CP KP).run ((i, (j, (o, a))), r) = Record.legWords Cat K r i j :=
    fun t w hn => detWordsP_run Cat K lgR lgI lgJ KP.detSrc CP.side CP.wl CP.readoutWire ((i, (j, (o, a))), r)
      KP.detSrc_run CP.side_run CP.wl_run CP.readoutWire_run t w hn
  have hF := fwdOutP_run Cat K lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP) ((i, (j, (o, a))), r)
    CP.fixed_run CP.wl_run hb hdet
  simp only [lgR, lgI, lgJ, lgO, projectFirst_run, projectSecond_run, Program.comp_run] at hF
  exact hF

theorem lgStartP_run (r : Record) (hb : FixedWordsLE b r) (i j o : ℕ) (a : Letter) :
    (lgStartP Cat K CP KP b).run ((i, (j, (o, a))), r) = Record.runStarts Cat K r i j o := by
  have hdet : ∀ t w, r.exprs.getD i (.cup 0) = .detached t w →
      (lgWords Cat K CP KP).run ((i, (j, (o, a))), r) = Record.legWords Cat K r i j :=
    fun t w hn => detWordsP_run Cat K lgR lgI lgJ KP.detSrc CP.side CP.wl CP.readoutWire ((i, (j, (o, a))), r)
      KP.detSrc_run CP.side_run CP.wl_run CP.readoutWire_run t w hn
  have hS := legStartP_run Cat K lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP) ((i, (j, (o, a))), r)
    CP.fixed_run CP.wl_run hb hdet
  simp only [lgR, lgI, lgJ, lgO, projectFirst_run, projectSecond_run, Program.comp_run] at hS
  exact hS

/-! ## The starts of the runs of the discs -/

/-- **The start of a run of the discs at a leg, as a program**: at a map of a rotated form (tag `15`) the sources
`o = 0` of the local tensors `0` and `1`, elsewhere the start of `Record.runStarts`. -/
def discStartLP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB :=
  ifProgram (isNatProgram ((projectFirst NB _).comp (nodeFP lgR lgI)) 15)
    (andP (ltP lgJ (natProgram 2)) (eqNP lgO (natProgram 0)))
    (lgStartP Cat K CP KP b)

theorem discStartLP_run (r : Record) (hb : FixedWordsLE b r) (i j o : ℕ) (a : Letter) :
    (discStartLP Cat K CP KP b).run ((i, (j, (o, a))), r) = Record.discStarts Cat K r i j o := by
  have hS := lgStartP_run Cat K CP KP b r hb i j o a
  have hnode0 : (getDP lgI (exprsP lgR) (.cup 0)).run ((i, (j, (o, a))), r) =
      r.exprs.getD i (.cup 0) := by
    simp only [getDP_run, exprsP_run, lgR, lgI, projectFirst_run, projectSecond_run, Program.comp_run]
  unfold discStartLP Record.discStarts
  rw [ifProgram_run, hS]
  generalize r.exprs.getD i (.cup 0) = N at hnode0 ⊢
  simp only [isNatProgram_run, Program.comp_run, nodeFP, enodeFieldsP_run, hnode0, projectFirst_run,
    projectSecond_run, andP_run, ltP_run, eqNP_run, natProgram_run, constant_run, lgJ, lgO]
  cases N <;> simp [ENode.fields] <;> (by_cases ho : o = 0 <;> simp [ho] <;> omega)

/-! ## The legs at a program of starts -/

section With

variable (stP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB)

/-- **The tokens of a leg at a program of starts**: the selection of the label at an output read forwards, a reader at
a start of `stP`, the identity of the leaf of the letter elsewhere. -/
def legTokWithP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken) LegCtxB TB :=
  let lt (tag : ℕ) : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) CToken LegCtxB ctokenBits :=
    (constant LegCtxB NB tag).fanout ((lofP.comp lgA).fanout
      ((constant LegCtxB PB (0, false)).fanout (constant LegCtxB PB (0, false))))
  ifProgram (lgFwdP Cat K CP KP b)
    (EvenProg.consP (constant LegCtxB ctokenBits (6, 0, (0, false), (0, false))) (singleProgram (lt 7)))
    (ifProgram stP
      (singleProgram (lt 1))
      (singleProgram (tokOn 3 (portP (leafAddrP CP (programP lgR) lgA) false))))

/-- **The leg at the tests of the programs**: the standard leg with the selection at the outputs read forwards of
`lgFwdP` and the readers at the starts of `stP`. -/
def legOfWith (r : Record) (i j o : ℕ) (a : Letter) : CExpr P.R.signature :=
  Cat.stdLegS r.program (fun i' j' o' => (lgFwdP Cat K CP KP b).run ((i', (j', (o', a))), r))
    (fun i' j' o' => stP.run ((i', (j', (o', a))), r)) i j o a

/-- **The program prints the tokens of the leg at the tests of the programs**, at every record. -/
theorem legTokWithP_run (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (i j o : ℕ) (a : Letter) :
    (legTokWithP Cat K CP KP lofP b stP).run ((i, (j, (o, a))), r) = (legOfWith Cat K CP KP b stP r i j o a).tokens := by
  unfold legTokWithP legOfWith PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [ifProgram_run]
  cases hf : (lgFwdP Cat K CP KP b).run ((i, (j, (o, a))), r)
  · rw [ifProgram_run]
    cases hs : stP.run ((i, (j, (o, a))), r) <;>
      simp [singleProgram_run, tokOn_run, portP_run, leafAddrP_run, programP_run, CExpr.tokens, hlof, constant_run,
        hs, hf, lgR, lgA, projectFirst_run, projectSecond_run, Program.comp_run]
  · simp [EvenProg.consP_run, singleProgram_run, CExpr.tokens, CExpr.letterTok, hlof, constant_run, hf, lgA,
      projectFirst_run, projectSecond_run, Program.comp_run]

/-- **The legs at a program of starts, as a program of expressions** (in `compressBits`). -/
def legWithP (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) :
    Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits :=
  exprOfTokens (legTokWithP Cat K CP KP lofP b stP)
    (fun x => legOfWith Cat K CP KP b stP x.2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)
    (fun x => by
      obtain ⟨⟨i, j, o, a⟩, r⟩ := x
      exact legTokWithP_run Cat K CP KP lofP b stP hlof r i j o a)

theorem legWithP_run (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (i j o : ℕ) (a : Letter) :
    (legWithP Cat K CP KP lofP b stP hlof).run ((i, (j, (o, a))), r) = legOfWith Cat K CP KP b stP r i j o a := rfl

end With

/-! ## The legs of the discs -/

/-- **The legs of the discs, as a program.** -/
def discLegP (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) :
    Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits :=
  legWithP Cat K CP KP lofP b (discStartLP Cat K CP KP b) hlof

/-- The expressions that `discLegP` prints, at every record. -/
abbrev discLegOfP (r : Record) : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature :=
  legOfWith Cat K CP KP b (discStartLP Cat K CP KP b) r

/-- **The program of the legs of the discs prints its expressions** at every record (the hypothesis `hleg` of the
programs of the nodes, with `legOf := discLegOfP`). -/
theorem discLegP_run (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (i j o : ℕ) (a : Letter) :
    (discLegP Cat K CP KP lofP b hlof).run ((i, (j, (o, a))), r) = discLegOfP Cat K CP KP b r i j o a := rfl

/-- **The expressions of the program are the legs of the discs** at a record whose fixed tensors have at most `b`
letters. -/
theorem discLegOfP_eq (r : Record) (hb : FixedWordsLE b r) :
    discLegOfP Cat K CP KP b r = Record.discLeg Cat K r := by
  funext i j o a
  unfold discLegOfP legOfWith Record.discLeg
  congr 1
  · funext i' j' o'
    exact lgFwdP_run Cat K CP KP b r hb i' j' o' a
  · funext i' j' o'
    exact discStartLP_run Cat K CP KP b r hb i' j' o' a

/-- **The program prints the legs of the discs** at a record whose fixed tensors have at most `b` letters. -/
theorem discLegP_run_discLeg (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (hb : FixedWordsLE b r)
    (i j o : ℕ) (a : Letter) :
    (discLegP Cat K CP KP lofP b hlof).run ((i, (j, (o, a))), r) = Record.discLeg Cat K r i j o a := by
  rw [discLegP_run, discLegOfP_eq Cat K CP KP b r hb]

/-! ## The legs of `D⁺` -/

/-- **The legs of `D⁺`, as a program of expressions.** -/
def runLegP (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) :
    Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits :=
  legWithP Cat K CP KP lofP b (lgStartP Cat K CP KP b) hlof

/-- The expressions that `runLegP` prints, at every record. -/
abbrev runLegOfP (r : Record) : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature :=
  legOfWith Cat K CP KP b (lgStartP Cat K CP KP b) r

theorem runLegP_run (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (i j o : ℕ) (a : Letter) :
    (runLegP Cat K CP KP lofP b hlof).run ((i, (j, (o, a))), r) = runLegOfP Cat K CP KP b r i j o a := rfl

/-- **The program prints the legs of `D⁺`** at a record whose fixed tensors have at most `b` letters. -/
theorem runLegP_run_stdLegS (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (hb : FixedWordsLE b r)
    (i j o : ℕ) (a : Letter) :
    (runLegP Cat K CP KP lofP b hlof).run ((i, (j, (o, a))), r) =
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a := by
  rw [runLegP_run]
  unfold runLegOfP legOfWith
  congr 1
  · funext i' j' o'
    exact lgFwdP_run Cat K CP KP b r hb i' j' o' a
  · funext i' j' o'
    exact lgStartP_run Cat K CP KP b r hb i' j' o' a

end SymPlGH.Paper.Section14Record
