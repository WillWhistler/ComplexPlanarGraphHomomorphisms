module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceItems

/-! The symbolic node program for placing a cup (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run entProgram entProgram_run
  wordLensProgram wordLensProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
  {I : Type} {eI : BitEncoding I}


variable (expansion : Program Record WordProgram recordData programBits)

/-- The tag-3 branch of the symbolic step on a node. -/
def sPlaceCupStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  let ctx : Program (SIn P) SDiscCtx (sinBits P) sctxBits := projectSecond _ _
  let recP := (projectFirst recordData _).comp ctx
  let ls := (projectSecond recordData _).comp ctx
  let legs := (projectFirst LAccB _).comp ls
  let gl := (projectSecond LAccB _).comp ls
  let f : Program (SIn P) ((ℕ × ENode) × List (TokParts P)) (sinBits P)
      (prodBitEncoding (prodBitEncoding NB enodeBits) (LTB P)) := projectFirst _ _
  let e := (projectSecond NB enodeBits).comp ((projectFirst _ _).comp f)
  let acc := (projectSecond _ (LTB P)).comp f
  placeItemsPartsP CP (programP recP) (expansion.comp recP)
    ((projectSecond LNB LNB).comp gl) ((projectFirst LNB LNB).comp gl)
    (numP e 0) (numP e 2) (envLP legs e 1) (getDP (numP e 1) acc tokNone)

/-- The place-cup program is correct on any sound input, including a
missing child or failed cut. -/
theorem sPlaceCupStepP_spec (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program) (p a n : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (sPlaceCupStepP CP expansion) (.placeCup p a n) := by
  intro c sl i hc
  have he : (sl.map (SNodeParts.toks Cat c.1.program)).getD a tokNone =
      (sl.getD a sNone).toks Cat c.1.program :=
    List.getD_map sl sNone (SNodeParts.toks Cat c.1.program)
  unfold sPlaceCupStepP
  dsimp only
  rw [placeItemsPartsP_run CP _ _ _ _ _ _ _ _ _ (sl.getD a sNone)]
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run, programP_run, envLP_run,
      numP_run, ENode.fields, sNodeParts, sPlaceCupParts, SDiscCtx.legs]
    rfl
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run, programP_run, hW]
  · exact hc
  · simp only [getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, programP_run,
      numP_run, ENode.fields]
    exact he

theorem sPlaceCupStepP_plusWs (K : RecordKit)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (wl : ℕ → Word)
    (fl : Program Letter Word PB (listBitEncoding PB))
    (hfl : ∀ a, fl.run a = flatLetter wl a) (hflat : ∀ ws, Cat.flat ws = flatD wl ws)
    (p a n : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (sPlaceCupStepP CP (plusWsRP Cat fl)) (.placeCup p a n) :=
  sPlaceCupStepP_spec CP _ K legOf (fun r => plusWsRP_run Cat wl fl r hfl (hflat r.program)) p a n


end SymPlGH.Paper.Section14Record
