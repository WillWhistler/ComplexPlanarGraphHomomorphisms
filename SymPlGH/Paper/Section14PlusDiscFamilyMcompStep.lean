module

public import SymPlGH.Paper.Section14PlusDiscFamilyGapsCode
public import SymPlGH.Paper.Section14PlusDiscFamilyCompParts
public import SymPlGH.Paper.Section14PlusDiscFamilyPlaceStep
public import SymPlGH.Paper.Section14PlusDiscFamilyAssembled

/-!
# The program of a node that composes two nodes (Lemma 14.36)

A composite of two nodes whose second is a regrouping of the front of the disc of the first keeps that disc when the
local tensor in the port of the second has no part and a cup can be placed at every gap of its items; otherwise it is
the composite of the two nodes (`sRegroupParts`). The program (`sMcompStepP`) reads the tokens of the parts of the two
nodes, decides both conditions on the tokens (`atomTokP_run`, `sGapsOKP_run`) and prints the tokens of the parts of
the node (`sMcompStepP_spec`), the composite of two nodes printed by `compPartsTP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run andP andP_run notP notP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run
  natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} {I : Type} {eI : BitEncoding I}

/-! ## No part in a composite, on its tokens -/

/-- Whether a list of tokens has a token of a part. -/
def atomTokP (ts : Program I (List (DTok P)) eI (dtoksBits P)) : Program I Bool eI BB :=
  memP (natProgram 9) (mapWithProgram ts ((projectFirst NB _).comp (entProgram (dtokBits P))))

theorem atomTokP_run (ts : Program I (List (DTok P)) eI (dtoksBits P)) (x : I) (l : STerm P)
    (h : ts.run x = Term.stoks l) : (atomTokP ts).run x = decide (0 < l.atoms) := by
  simp only [atomTokP, memP_run, mapWithProgram_run, natProgram_run, h, ← atoms_stoks, Program.comp_run,
    entProgram_run, projectFirst_run, List.mem_map, List.countP_pos_iff, isAtomTok, decide_eq_true_eq]

/-! ## The program -/

variable (CP : Cat.Programs) (expansion : Program Record WordProgram recordData programBits)

/-- The input of the core of the program: the tokens of the parts of the two nodes, the items of the second node,
the record and the lengths of the words of the program of the expansion. -/
abbrev McIn (P : PlusData) : Type :=
  (TokParts P × TokParts P) × (Option (List Item × List Item) × (Record × List ℕ))

/-- The encoding of the input of the core. -/
abbrev mcInBits (P : PlusData) : BitEncoding (McIn P) :=
  prodBitEncoding (prodBitEncoding (tokPartsBits P) (tokPartsBits P)) (prodBitEncoding OLegsB
    (prodBitEncoding recordData LNB))

/-- **The core of the program of a node composing two nodes**, on the tokens of the parts of the two nodes. -/
def sMcompCoreP : Program (McIn P) (TokParts P) (mcInBits P) (tokPartsBits P) :=
  let tt : Program (McIn P) (TokParts P × TokParts P) (mcInBits P) _ := projectFirst _ _
  let ta := (projectFirst _ _).comp tt
  let tb := (projectSecond _ _).comp tt
  let rest : Program (McIn P) (Option (List Item × List Item) × (Record × List ℕ)) (mcInBits P) _ :=
    projectSecond _ _
  let lO := (projectFirst OLegsB _).comp rest
  let recP := (projectFirst recordData LNB).comp ((projectSecond OLegsB _).comp rest)
  let lensP := (projectSecond recordData LNB).comp ((projectSecond OLegsB _).comp rest)
  let dO := (projectFirst _ _).comp ta
  let pO := (projectSecond _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp tb)
  let dT := (optionGetD (dtoksBits P) []).comp dO
  let pT := (optionGetD (dtoksBits P) []).comp pO
  let tT := (projectSecond ItemsB ItemsB).comp ((optionGetD LegsB ([], [])).comp lO)
  let gaps := sGapsOKP CP (programP recP) (expansion.comp recP) lensP dT tT
  let cond := andP ((optionIsSome _).comp dO) (andP ((optionIsSome _).comp pO)
    (andP ((optionIsSome _).comp lO) (andP (notP (atomTokP pT)) gaps)))
  let discOut : Program (McIn P) (TokParts P) (mcInBits P) (tokPartsBits P) :=
    ((optionSome _).comp dT).fanout (((optionSome _).comp (bodyOneP dT)).fanout
      (constant _ (optionBitEncoding (dtoksBits P)) none))
  ifProgram cond discOut (compPartsTP lensP
    ((projectSecond _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp ta))
    ((projectFirst _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp tb)))

/-- **The core prints the tokens of the symbolic parts of a regrouping.** -/
theorem sMcompCoreP_run (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (r : Record) (na nb : SNodeParts P) (lg : Option (List Item × List Item)) :
    (sMcompCoreP CP expansion).run
        ((na.toks Cat r.program, nb.toks Cat r.program), (lg, (r, wordLens (Cat.plusProgram r.program)))) =
      (sRegroupParts Cat r.program na nb (lg.map Prod.snd)).toks Cat r.program := by
  unfold sMcompCoreP
  dsimp only
  have hc := (compPartsTP_run (Cat := Cat) r.program (X := McIn P) (eX := mcInBits P)
    ((projectSecond recordData LNB).comp ((projectSecond OLegsB _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp
      ((projectFirst _ _).comp (projectFirst _ _))))
    ((projectFirst _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp
      ((projectSecond _ _).comp (projectFirst _ _))))
    ((na.toks Cat r.program, nb.toks Cat r.program), (lg, (r, wordLens (Cat.plusProgram r.program))))
    (by simp) na nb (by simp [SNodeParts.toks]) (by simp [SNodeParts.toks]))
  simp only [ifProgram_run, hc]
  simp only [andP_run, notP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, optionIsSome_run, optionGetD_run, optionSome_run, constant_run, SNodeParts.toks]
  unfold sRegroupParts
  rcases hd : na.disc with _ | Δ
  · simp
  rcases hp : nb.port with _ | t
  · simp
  rcases lg with _ | ⟨L, T⟩
  · simp
  rw [sGapsOKP_run CP _ _ _ _ _ _ Δ (by simp [programP_run, hW]) (by simp [programP_run])
    (by simp [programP_run]), atomTokP_run _ _ t (by simp)]
  simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, programP_run,
    Program.comp_run, projectFirst_run, projectSecond_run]
  by_cases h1 : t.atoms = 0 <;> by_cases h2 : sGapsOK Cat r.program Δ T = true
  · simp only [h1, h2, sDiscParts, Nat.lt_irrefl, decide_false]
    rw [bodyOneP_run (Cat := Cat) r.program _ _ Δ (by simp [Program.comp_run, projectFirst_run, optionGetD_run])]
    simp [h2]
  · simp [h1, h2]
  · simp [h1, h2, Nat.pos_of_ne_zero h1]
  · simp [h1, h2, Nat.pos_of_ne_zero h1]

/-- The input of the core read off the input of the program of a node composing two nodes. -/
def mcInP : Program (SIn P) (McIn P) (sinBits P) (mcInBits P) :=
  let ctx : Program (SIn P) SDiscCtx (sinBits P) sctxBits := projectSecond _ _
  let ls := (projectSecond recordData _).comp ctx
  let f : Program (SIn P) ((ℕ × ENode) × List (TokParts P)) (sinBits P)
      (prodBitEncoding (prodBitEncoding NB enodeBits) (LTB P)) := projectFirst _ _
  let e := (projectSecond NB enodeBits).comp ((projectFirst _ _).comp f)
  let acc := (projectSecond _ (LTB P)).comp f
  ((getDP (numP e 0) acc tokNone).fanout (getDP (numP e 1) acc tokNone)).fanout
    ((envLP ((projectFirst LAccB _).comp ls) e 1).fanout (((projectFirst recordData _).comp ctx).fanout
      ((projectSecond LNB LNB).comp ((projectSecond LAccB _).comp ls))))

/-- **The program of a node composing two nodes.** -/
def sMcompStepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  (sMcompCoreP CP expansion).comp mcInP

/-- **The program of a node composing two nodes prints the tokens of its symbolic parts**, at every sound context. -/
theorem sMcompStepP_spec (K : RecordKit) (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (a b : ℕ) :
    StepProgSpec Cat legOf (sNodeParts Cat K) (sMcompStepP CP expansion) (.mcomp a b) := by
  intro c sl i hc
  have ha : (sl.map (SNodeParts.toks Cat c.1.program)).getD a tokNone = (sl.getD a sNone).toks Cat c.1.program :=
    List.getD_map sl sNone (SNodeParts.toks Cat c.1.program)
  have hb : (sl.map (SNodeParts.toks Cat c.1.program)).getD b tokNone = (sl.getD b sNone).toks Cat c.1.program :=
    List.getD_map sl sNone (SNodeParts.toks Cat c.1.program)
  have hin : (mcInP (P := P)).run (((i, .mcomp a b), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (((sl.getD a sNone).toks Cat c.1.program, (sl.getD b sNone).toks Cat c.1.program),
        (c.legs b, (c.1, wordLens (Cat.plusProgram c.1.program)))) := by
    simp only [mcInP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run,
      numP_run, envLP_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha, hb]
    rw [← hc]; rfl
  rw [sMcompStepP, Program.comp_run, hin, sMcompCoreP_run CP expansion hW]
  rfl

end SymPlGH.Paper.Section14Record
