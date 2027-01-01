module

public import SymPlGH.Paper.Section14RecordProgramShadedRecordRun
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The steps on a content of a face by machines, with their bounds (proof of Lemma 14.23)

Placing a cup in the content of a face (`Record.cupFace`) and closing it (`Record.sbClose`) both write two nodes on
the stored form of the content, make the second the content and the first its map (`Record.faceTwo`). Machines
compute both steps on every record (`cupStepProgram_run`, `closeStepFP_run`); each step writes at most three more of width
and numbers below the numbers of the record, of the step and the number of expressions (`faceTwo_allLe`,
`faceTwo_width`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  isNatProgram isNatProgram_run)

/-- **Two nodes written on the stored form of the content of the face `fi`**: the second becomes the content, the
first its map. -/
def Record.faceTwo (r : Record) (fi : ℕ) (mk : BVForm → ENode × ENode) : Record :=
  match r.formOfNode (r.contentOf fi) with
  | none => r
  | some fm =>
    ((r.pushExprs [(mk fm).1, (mk fm).2]).setContent fi (r.exprs.length + 1)).setForm fm.node
      ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩

theorem cupFace_eq_faceTwo (r : Record) (P fi pos : ℕ) :
    r.cupFace P fi pos = r.faceTwo fi fun fm => (.placeCup P fm.map pos, .placeCup P fm.node pos) := rfl

theorem sbClose_eq_faceTwo (r : Record) (fi pos p : ℕ) (dual : Bool) :
    r.sbClose fi pos p dual =
      (if dual then { r with program := r.program ++ [.dual p] } else r).faceTwo fi fun fm =>
        (.close fm.map pos (if dual then r.program.length else p), .close fm.node pos (if dual then r.program.length else p)) := by
  cases dual <;> (unfold Record.sbClose Record.faceTwo; simp only [Bool.false_eq_true, if_false, if_true]) <;>
    (split <;> (rename_i h; simp only [h]))

section Machines

variable {J : Type} {eJ : BitEncoding J}

/-- **Two nodes on the stored form of a content**, by a machine. -/
def faceTwoP (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB)
    (mk₁ mk₂ : Program (BVForm × J) ENode (prodBitEncoding bvformBits eJ) enodeBits) : Program J Record eJ recordData :=
  let ms := formsOfNodeP r (contentOfP r fi)
  let fm := getDP (natProgram 0) ms ⟨0, none, none, 0⟩
  let n := lengthProgram (exprsP r)
  ifProgram (isNatProgram (lengthProgram ms) 0) r
    (recordP (graphP r) (vertexTreesP r) (stretchesP r) (setContentFacesP r fi (addP n (natProgram 1))) (programP r)
      (appP (exprsP r) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (mk₁.comp (fm.fanout (Program.identity eJ)))
        (singleProgram (mk₂.comp (fm.fanout (Program.identity eJ))))))
      (mapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram (fNodeP fm)))
        (inProgram (bvformP (addP n (natProgram 1)) (fRightP fm) (fLeftP fm) n)) (entProgram bvformBits)))
      (qP r))

theorem faceTwoP_run (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB)
    (mk₁ mk₂ : Program (BVForm × J) ENode (prodBitEncoding bvformBits eJ) enodeBits) (mk : J → BVForm → ENode × ENode)
    (h₁ : ∀ fm j, mk₁.run (fm, j) = (mk j fm).1) (h₂ : ∀ fm j, mk₂.run (fm, j) = (mk j fm).2) (j : J) :
    (faceTwoP r fi mk₁ mk₂).run j = (r.run j).faceTwo (fi.run j) (mk j) := by
  unfold Record.faceTwo
  rw [formOfNode_eq]
  by_cases h : ((r.run j).forms.filter fun fm => decide (fm.node = (r.run j).contentOf (fi.run j))).length = 0
  · simp only [faceTwoP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h, if_true,
      decide_true]
  · simp only [faceTwoP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h, if_false,
      decide_false, Bool.false_eq_true, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, setContentFacesP_run, addP_run, lengthProgram_run,
      exprsP_run, natProgram_run, programP_run, appP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, singleProgram_run,
      Program.comp_run, Function.comp_apply, Program.fanout_run, Program.identity_run, h₁, h₂, getDP_run,
      formsOfNodeP_run, contentOfP_run, mapWithProgram_run, formsP_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run,
      bvformP_run, fRightP_run, fLeftP_run, qProgram_run, Record.setForm, Record.setContent, Record.pushExprs_eq,
      decide_eq_true_eq]

/-- The input of a step of cups: the record, and the node of the string, the face and the letter. -/
abbrev CupStepIn := Record × (ℕ × ℕ × ℕ)

/-- The encoding of the input of a step of cups. -/
abbrev cupStepBits : BitEncoding CupStepIn := prodBitEncoding recordData (prodBitEncoding NB (prodBitEncoding NB NB))

/-- **A cup placed in the content of a face** (`Record.cupFace`), as a step on a record. -/
def cupStepProgram : Program CupStepIn Record cupStepBits recordData :=
  let r : Program CupStepIn Record cupStepBits recordData := projectFirst recordData _
  let Pp : Program CupStepIn ℕ cupStepBits NB := (projectFirst NB _).comp (projectSecond recordData _)
  let fi : Program CupStepIn ℕ cupStepBits NB :=
    (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond recordData _))
  let pos : Program CupStepIn ℕ cupStepBits NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond recordData _))
  faceTwoP r fi (cupNodeP (inProgram Pp) (fMapP (entProgram bvformBits)) (inProgram pos))
    (cupNodeP (inProgram Pp) (fNodeP (entProgram bvformBits)) (inProgram pos))

theorem cupStepProgram_run (r : Record) (P fi pos : ℕ) : cupStepProgram.run (r, (P, fi, pos)) = r.cupFace P fi pos := by
  rw [cupFace_eq_faceTwo]
  simp only [cupStepProgram]
  rw [faceTwoP_run _ _ _ _ (fun j fm => (.placeCup j.2.1 fm.map j.2.2.2, .placeCup j.2.1 fm.node j.2.2.2))
    (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- The input of a step of closings: the record, and the face, the letter, the node and whether its dual is written. -/
abbrev CloseStepIn := Record × (ℕ × ℕ × ℕ × Bool)

/-- The encoding of the input of a step of closings. -/
abbrev closeStepBits : BitEncoding CloseStepIn :=
  prodBitEncoding recordData (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB)))

/-- **A closing of the content of a face** (`Record.sbClose`), as a step on a record. -/
def closeStepFP : Program CloseStepIn Record closeStepBits recordData :=
  let r : Program CloseStepIn Record closeStepBits recordData := projectFirst recordData _
  let par := projectSecond recordData (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB)))
  let fi : Program CloseStepIn ℕ closeStepBits NB := (projectFirst NB _).comp par
  let pos : Program CloseStepIn ℕ closeStepBits NB := (projectFirst NB _).comp ((projectSecond NB _).comp par)
  let p : Program CloseStepIn ℕ closeStepBits NB :=
    (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp par))
  let dual : Program CloseStepIn Bool closeStepBits BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp par))
  let r₀ := ifProgram dual (recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r)
    (appP (programP r) (singleProgram (dualNodeP p))) (exprsP r) (formsP r) (qP r)) r
  let p₀ := ifProgram dual (lengthProgram (programP r)) p
  faceTwoP r₀ fi (closeNodeP (fMapP (entProgram bvformBits)) (inProgram pos) (inProgram p₀))
    (closeNodeP (fNodeP (entProgram bvformBits)) (inProgram pos) (inProgram p₀))

theorem closeStepFP_run (r : Record) (fi pos p : ℕ) (dual : Bool) :
    closeStepFP.run (r, (fi, pos, p, dual)) = r.sbClose fi pos p dual := by
  rw [sbClose_eq_faceTwo]
  unfold closeStepFP
  rw [faceTwoP_run _ _ _ _ (fun j fm => (.close fm.map j.2.2.1 (if j.2.2.2.2 then j.1.program.length else j.2.2.2.1),
      .close fm.node j.2.2.1 (if j.2.2.2.2 then j.1.program.length else j.2.2.2.1)))
    (fun fm j => by simp only [closeNodeP_run, fMapP_run, entProgram_run, inProgram_run, ifProgram_run, Program.comp_run,
      Function.comp_apply, projectSecond_run, projectFirst_run, lengthProgram_run, programP_run])
    (fun fm j => by simp only [closeNodeP_run, fNodeP_run, entProgram_run, inProgram_run, ifProgram_run, Program.comp_run,
      Function.comp_apply, projectSecond_run, projectFirst_run, lengthProgram_run, programP_run])]
  simp only [ifProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run, recordP_run,
    graphP_run, vertexTreesP_run, stretchesP_run, facesP_run, appP_run, programP_run, singleProgram_run, dualNodeP_run,
    exprsP_run, formsP_run, qProgram_run]

end Machines

end SymPlGH.Paper.Section14Record
