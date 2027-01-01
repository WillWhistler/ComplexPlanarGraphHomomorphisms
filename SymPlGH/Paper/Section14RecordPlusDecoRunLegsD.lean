module

public import SymPlGH.Paper.Section14RecordPlusDecoRunTree
public import SymPlGH.Paper.Section14RecordPlusDecoProgramCross
public import SymPlGH.Paper.Section14RecordPlusDecoProgramNodes

/-!
# The legs of `D⁺` as a program (Section 14.10)

The outputs read forwards of the fixed tensors and the listed readouts (`Record.fwdOut`) are read off the words of
the local tensor (`Record.legWords`) and the numbers of the readout leaves of a detached tree (`fwdOutP`). The leg of
`D⁺` at `(i, j, o)` with the letter `a` (`PlusCatalogue.stdLegS` at `Record.fwdOut` and `Record.runStarts`) is printed
by `legDP`: the selection of the label at an output read forwards, a reader at a start, the identity of the leaf of
the letter elsewhere (`legDP_run`).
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run tokOn tokOn_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run memNP memNP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run notP notP_run appP
  appP_run singleProgram singleProgram_run optCaseE optCaseE_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

section Fwd

variable {J : Type} {eJ : BitEncoding J}

/-- **An output read forwards, from the words of its tensor, as a program.** -/
def fwdOutLegP (uvP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB)) (oP : Program J ℕ eJ NB) :
    Program J Bool eJ BB :=
  let u : Program ((Word × Word) × J) Word (prodBitEncoding UVB eJ) (listBitEncoding PB) :=
    (projectFirst _ _).comp (entProgram UVB)
  let w := appP u ((projectSecond (listBitEncoding PB) _).comp (entProgram UVB))
  let c := getDP (inProgram oP) w (0, false)
  optCaseE uvP
    (andP (notP (ltP (inProgram oP) (lengthProgram u))) (andP (ltP (inProgram oP) (lengthProgram w)) (notP ((projectSecond NB BB).comp c))))
    (constant eJ BB false)

theorem fwdOutLegP_run (uvP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB)) (oP : Program J ℕ eJ NB)
    (x : J) : (fwdOutLegP uvP oP).run x = match uvP.run x with
      | some uv => fwdOutLeg uv.1 uv.2 (oP.run x)
      | none => false := by
  unfold fwdOutLegP
  rw [optCaseE_run]
  cases uvP.run x with
  | none => simp [constant_run]
  | some uv =>
      simp only [andP_run, ltP_run, inProgram_run, lengthProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        entProgram_run, appP_run, getDP_run, notP_run, fwdOutLeg, List.length_append]
      by_cases h1 : oP.run x < uv.1.length <;> by_cases h2 : oP.run x < uv.1.length + uv.2.length <;>
        simp [h1, h2] <;> omega

variable (rP : Program J Record eJ recordData) (iP jProgram oP : Program J ℕ eJ NB)
  (fixedP : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB UVB) (optionBitEncoding NB))
  (wlP : Program Letter Word PB (listBitEncoding PB)) (b : ℕ)
  (detP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB))

/-- The tree of the node `i` of the expressions (a corner where the node is no detached tree). -/
def nodeTreeP : Program J RTree eJ rtreeBits :=
  (optionGetD rtreeBits (.corner 0)).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp (nodeFP rP iP)))))

/-- **The node of the leg carries no wire across**, as a program: a fixed tensor, or a detached tree whose readout
leaves number the local tensor `j`. -/
def fwdKindP : Program J Bool eJ BB :=
  let t := (projectFirst NB _).comp (nodeFP rP iP)
  ifProgram (orB (isNatProgram t 0) (isNatProgram t 8)) (constant eJ BB true)
    (ifProgram (isNatProgram t 10)
      (memNP jProgram (mapWithProgram (readoutLegsP (constant eJ (listBitEncoding wordNodeBits) []) (nodeTreeP rP iP))
        ((projectFirst NB NB).comp (entProgram _))))
      (constant eJ BB false))

/-- **The outputs read forwards of the local tensors that carry no wire across, as a program.** -/
def fwdOutP : Program J Bool eJ BB :=
  andP (fwdKindP rP iP jProgram) (fwdOutLegP (legWordsP rP iP jProgram fixedP wlP b detP) oP)

theorem fwdOutP_run (x : J) (hfix : ∀ t u v, fixedP.run (t, (u, v)) = (Cat.fixed t u v).map Fin.val)
    (hwl : ∀ a, wlP.run a = Cat.wl a)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    (hdet : ∀ t w, (rP.run x).exprs.getD (iP.run x) (.cup 0) = .detached t w →
      detP.run x = Record.legWords Cat K (rP.run x) (iP.run x) (jProgram.run x)) :
    (fwdOutP rP iP jProgram oP fixedP wlP b detP).run x =
      Record.fwdOut Cat K (rP.run x) (iP.run x) (jProgram.run x) (oP.run x) := by
  rw [fwdOutP, andP_run, fwdOutLegP_run, legWordsP_run Cat K rP iP jProgram fixedP wlP b detP x hfix hwl hb hdet]
  unfold Record.fwdOut
  congr 1
  unfold Record.fwdNode
  have hnode0 : (getDP iP (exprsP rP) (.cup 0)).run x = (rP.run x).exprs.getD (iP.run x) (.cup 0) := by
    simp only [getDP_run, exprsP_run]
  have hbk : Backward ((constant eJ (listBitEncoding wordNodeBits) []).run x) := by
    intro i h; simp [constant_run] at h
  unfold fwdKindP nodeTreeP
  simp only [ifProgram_run, orB, isNatProgram_run, Program.comp_run, nodeFP, enodeFieldsP_run, hnode0, projectFirst_run,
    projectSecond_run, constant_run, memNP_run, mapWithProgram_run, entProgram_run, readoutLegsP_run _ _ x hbk,
    optionGetD_run]
  generalize (rP.run x).exprs.getD (iP.run x) (.cup 0) = N
  cases N <;> simp [ENode.fields]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true, List.mem_map, beq_iff_eq]

end Fwd

/-! ## The legs of `D⁺` -/

section Legs

variable (CP : Cat.Programs) (KP : K.PlusPrograms) (lofP : Program Letter ℕ PB NB) (b : ℕ)

/-- The context of a leg: the leg and its letter, and the record. -/
abbrev LegCtxB : BitEncoding ((ℕ × (ℕ × (ℕ × Letter))) × Record) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData

/-- The record of a leg. -/
abbrev lgR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Record LegCtxB recordData := projectSecond _ _
/-- The node of a leg. -/
abbrev lgI : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) ℕ LegCtxB NB :=
  (projectFirst NB _).comp (projectFirst _ recordData)
/-- The local tensor of a leg. -/
abbrev lgJ : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) ℕ LegCtxB NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp (projectFirst _ recordData))
/-- The position of a leg. -/
abbrev lgO : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) ℕ LegCtxB NB :=
  (projectFirst NB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectFirst _ recordData)))
/-- The letter of a leg. -/
abbrev lgA : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Letter LegCtxB PB :=
  (projectSecond NB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectFirst _ recordData)))

/-- The words of the local tensor of a leg, as a program. -/
abbrev lgWords : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (Option (Word × Word)) LegCtxB (optionBitEncoding UVB) :=
  detWordsP Cat lgR lgI lgJ KP.detSrc CP.side CP.wl CP.readoutWire

/-- **The leg of `D⁺` as a program**: the tokens of the selection of the label at an output read forwards, of a
reader at a start, and of the identity of the leaf of the letter elsewhere. -/
def legDP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken) LegCtxB TB :=
  let lt (tag : ℕ) : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) CToken LegCtxB ctokenBits :=
    (constant LegCtxB NB tag).fanout ((lofP.comp lgA).fanout
      ((constant LegCtxB PB (0, false)).fanout (constant LegCtxB PB (0, false))))
  ifProgram (fwdOutP lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP))
    (EvenProg.consP (constant LegCtxB ctokenBits (6, 0, (0, false), (0, false))) (singleProgram (lt 7)))
    (ifProgram (legStartP Cat lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP))
      (singleProgram (lt 1))
      (singleProgram (tokOn 3 (portP (leafAddrP CP (programP lgR) lgA) false))))

/-- **The program prints the leg of `D⁺`** at every leg of a record whose fixed tensors have at most `b` letters. -/
theorem legDP_run (hlof : ∀ a, lofP.run a = (P.X.letterOf a).val) (r : Record) (i j o : ℕ) (a : Letter)
    (hb : ∀ e ∈ r.exprs, match e with
      | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ b
      | _ => True) :
    (legDP Cat K CP KP lofP b).run ((i, (j, (o, a))), r) =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a).tokens := by
  have hdet : ∀ t w, r.exprs.getD i (.cup 0) = .detached t w →
      (lgWords Cat K CP KP).run ((i, (j, (o, a))), r) = Record.legWords Cat K r i j :=
    fun t w hn => detWordsP_run Cat K lgR lgI lgJ KP.detSrc CP.side CP.wl CP.readoutWire ((i, (j, (o, a))), r)
      KP.detSrc_run CP.side_run CP.wl_run CP.readoutWire_run t w hn
  have hF := fwdOutP_run Cat K lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP) ((i, (j, (o, a))), r)
    CP.fixed_run CP.wl_run hb hdet
  have hS := legStartP_run Cat K lgR lgI lgJ lgO CP.fixed CP.wl b (lgWords Cat K CP KP) ((i, (j, (o, a))), r)
    CP.fixed_run CP.wl_run hb hdet
  simp only [lgR, lgI, lgJ, lgO, projectFirst_run, projectSecond_run, Program.comp_run] at hF hS
  unfold legDP
  rw [ifProgram_run, hF]
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  cases hf : Record.fwdOut Cat K r i j o
  · rw [ifProgram_run, hS]
    cases hs : Record.runStarts Cat K r i j o <;>
      simp [singleProgram_run, tokOn_run, portP_run, leafAddrP_run, programP_run, CExpr.tokens, hlof, constant_run]
  · simp [EvenProg.consP_run, singleProgram_run, CExpr.tokens, CExpr.letterTok, hlof, constant_run]

end Legs

end SymPlGH.Paper.Section14Record
