module

public import SymPlGH.Paper.Section14PlusDiscFamilyCompParts
public import SymPlGH.Paper.Section14PlusDiscFamilyBlockCode
public import SymPlGH.Paper.Section14PlusDiscFamilyPortCode
public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled

/-!
# The programs of the nodes of a scalar, a transport, an application, a cup and an identity (Lemma 14.36)

Each prints the tokens of the symbolic parts of its node (`StepProgSpec`): a scalar times a node the parts of the node,
a transport none, an application the composite of the local tensor in the port of the node with the construction
(C1) of the map, a cup the disc of the bend of the string of its node, an identity its string as a leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run singleProgram singleProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)

/-! ## The parts of the input -/

/-- The context of the input. -/
abbrev siCtx : Program (SIn P) SDiscCtx (sinBits P) sctxBits := projectSecond _ _
/-- The record of the input. -/
abbrev siRec : Program (SIn P) Record (sinBits P) recordData := (projectFirst recordData _).comp siCtx
/-- The lengths of the words of the program of the expansion. -/
abbrev siLens : Program (SIn P) (List ℕ) (sinBits P) LNB :=
  (projectSecond LNB LNB).comp ((projectSecond LAccB _).comp ((projectSecond recordData _).comp siCtx))
/-- The node of the input. -/
abbrev siNode : Program (SIn P) ENode (sinBits P) enodeBits :=
  (projectSecond NB enodeBits).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The tokens of the parts of the earlier nodes. -/
abbrev siAcc : Program (SIn P) (List (TokParts P)) (sinBits P) (LTB P) := (projectSecond _ (LTB P)).comp (projectFirst _ _)
/-- The tokens of the parts of the node named by the number `k` of the fields. -/
abbrev siPartsAt (k : ℕ) : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  getDP (numP siNode k) siAcc tokNone

theorem getD_map_toks' (ws : WordProgram) (sl : List (SNodeParts P)) (j : ℕ) :
    (sl.map (SNodeParts.toks Cat ws)).getD j tokNone = (sl.getD j sNone).toks Cat ws :=
  List.getD_map sl sNone (SNodeParts.toks Cat ws)

/-! ## The programs -/

/-- **The program of a scalar times a node**: the parts of the node. -/
def scalarStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) := siPartsAt 1

theorem scalarStepP_spec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (c0 a : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (scalarStepP (P := P)) (.scalar c0 a) := by
  intro c sl i _
  simp only [scalarStepP, getDP_run, numP_run, Program.comp_run, projectFirst_run, projectSecond_run, ENode.fields,
    List.getD_cons_succ, List.getD_cons_zero, sNodeParts]
  exact getD_map_toks' _ sl a

/-- **The program of a transport**: no part. -/
def transportStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) := tokNoneP

theorem transportStepP_spec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (p w : ℕ)
    (inv : Bool) : StepProgSpec Cat legOf (sNodeParts Cat K) (transportStepP (P := P)) (.transport p w inv) := by
  intro c sl i _
  rfl

/-- **The program of a map applied to a node**: the composite of the local tensor in the port of the node with the
construction (C1) of the map. -/
def applyStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  compPartsTP siLens ((projectSecond _ _).comp ((projectSecond _ _).comp (siPartsAt 1)))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (siPartsAt 0)))

theorem applyStepP_spec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (m a : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (applyStepP (P := P)) (.apply m a) := by
  intro c sl i hc
  simp only [sNodeParts]
  refine compPartsTP_run Cat c.1.program siLens _ _ (((i, .apply m a), sl.map (SNodeParts.toks Cat c.1.program)), c)
    hc _ _ ?_ ?_
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, numP_run, ENode.fields,
      List.getD_cons_succ, List.getD_cons_zero, getD_map_toks', SNodeParts.toks]
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run, getDP_run, numP_run, ENode.fields,
      List.getD_cons_zero, getD_map_toks', SNodeParts.toks]

/-- The symbolic string of the node of a cup or an identity. -/
def siNodeW : Program (SIn P) (List SItem) (sinBits P) RB := sNodeWP CP (programP siRec) (numP siNode 0)

/-- **The program of the cup of a node**: the disc of the bend of its string. -/
def cupStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  let X := siNodeW CP
  let XL := sWLenP siLens X
  let disc : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
    singleProgram (sdtokP (constant _ NB 3)
      (Evaluation.Odd.Record.EvenProg.consP (constant _ swBits []) (singleProgram X)) (constant _ _ none)
      (constant _ _ []) (addP XL XL))
  ((optionSome _).comp disc).fanout (((optionSome _).comp (bodyOneP disc)).fanout
    ((optionSome _).comp (atomToksP (sCupPieceP X))))

theorem cupStepP_spec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (p : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (cupStepP CP) (.cup p) := by
  intro c sl i hc
  have hX : (siNodeW CP).run (((i, .cup p), sl.map (SNodeParts.toks Cat c.1.program)), c) = sNodeW Cat c.1.program p := by
    simp [siNodeW, sNodeWP_run, numP_run, ENode.fields]
  have hd : (singleProgram (sdtokP (constant _ NB 3)
      (Evaluation.Odd.Record.EvenProg.consP (constant _ swBits []) (singleProgram (siNodeW CP))) (constant _ _ none)
      (constant _ _ []) (addP (sWLenP siLens (siNodeW CP)) (sWLenP siLens (siNodeW CP))))).run
        (((i, .cup p), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      Disc.stoks Cat c.1.program (.bend (sNodeW Cat c.1.program p)) := by
    simp only [singleProgram_run, sdtokP_run, constant_run, Evaluation.Odd.Record.EvenProg.consP_run, addP_run]
    rw [sWLenP_run c.1.program siLens _ (((i, .cup p), sl.map (SNodeParts.toks Cat c.1.program)), c) hc, hX]
    rfl
  simp only [cupStepP, Program.fanout_run, Program.comp_run, optionSome_run, sNodeParts, sCupParts, SNodeParts.toks,
    Option.map_some]
  rw [bodyOneP_run c.1.program _ _ _ hd, hd, atomToksP_run, sCupPieceP_run, hX]
  rfl

/-- **The program of the identity of a node**: its string as a leg. -/
def identStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  let X := siNodeW CP
  (constant _ _ none).fanout
    (((optionSome _).comp (Evaluation.Odd.Record.EvenProg.consP
      (sdtokP (constant _ NB 8) (singleProgram X) (constant _ _ none) (constant _ _ []) (constant _ NB 0))
      (singleProgram (constant _ (dtokBits P) tokBodyNil)))).fanout
    ((optionSome _).comp (identToksP X)))

theorem identStepP_spec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (p : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (identStepP CP) (.ident p) := by
  intro c sl i hc
  have hX : (siNodeW CP).run (((i, .ident p), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      sNodeW Cat c.1.program p := by
    simp [siNodeW, sNodeWP_run, numP_run, ENode.fields]
  simp only [identStepP, Program.fanout_run, Program.comp_run, optionSome_run, constant_run, sNodeParts, sIdentParts,
    SNodeParts.toks, Option.map_some, Option.map_none, Evaluation.Odd.Record.EvenProg.consP_run, singleProgram_run,
    sdtokP_run, identToksP_run, hX]
  rfl

end SymPlGH.Paper.Section14Record
