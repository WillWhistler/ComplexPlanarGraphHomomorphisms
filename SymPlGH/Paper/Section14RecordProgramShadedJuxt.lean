module

public import SymPlGH.Paper.Section14RecordProgramShadedCups

/-!
# The juxtaposition of the two contents of the shaded bigon by a machine (proof of Lemma 14.23)

The juxtaposition of the content of one face with that of another (`Record.sbJuxt`) is the juxtaposition of the
shaded doubled leaf (`slJuxtStep`) on the stored forms of the two contents, the first face holding the result
(`sbJuxt_eq`); a machine computes it on every input (`sbJuxtP_run`). So do the record with a face taken out
(`dropFaceP_run`) and the item of an item of a reading (`itemOfP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  isNatProgram isNatProgram_run notP notP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem sbJuxt_eq (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    r.sbJuxt ops fB fD = match r.formOfNode (r.contentOf fB), r.formOfNode (r.contentOf fD) with
      | some f₁, some f₂ =>
        { (slJuxtStep ops f₂ (r, f₁)).1 with
          faces := r.faces.modify fB fun f => (f.1, f.2.1, r.exprs.length + 4)
          forms := (r.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
            if h.node = f₁.node then (slJuxtStep ops f₂ (r, f₁)).2 else h }
      | _, _ => r := by
  unfold Record.sbJuxt
  rcases h1 : r.formOfNode (r.contentOf fB) with _ | f₁ <;>
    rcases h2 : r.formOfNode (r.contentOf fD) with _ | f₂
  · rfl
  · rfl
  · rfl
  · simp only [slJuxtStep, Record.pushExprs_eq_with, Record.sbWireNodes, Record.sbOptWires, slWireNodes,
      slOptWires]

/-- The item of an item of a reading (`Record.itemOf`): its node with the passage read. -/
theorem itemOf_eq_flag (r : Record) (it : RItem) :
    r.itemOf it = .node (r.slItemFlag it).1 (r.slItemFlag it).2 := by
  unfold Record.itemOf Record.slItemFlag
  rcases it.side with _ | _ | _ <;> rfl

section Machines

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {J : Type} {eJ : BitEncoding J}

/-- **The item of an item of a reading**, read on the crossings of the record. -/
def itemOfP (r : Program J Record eJ recordData) (it : Program J RItem eJ ritemBits) : Program J Item eJ itemBits :=
  slNodeItemP (itemFlagP (crossAllP r) it)

theorem itemOfP_run (r : Program J Record eJ recordData) (it : Program J RItem eJ ritemBits) (j : J) :
    (itemOfP r it).run j = (r.run j).itemOf (it.run j) := by
  rw [itemOf_eq_flag, itemOfP, slNodeItemP_run, itemFlagP_run]

/-- **A record with a face taken out.** -/
def dropFaceP (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB) : Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r) (eraseAtP (facesP r) fi) (programP r) (exprsP r) (formsP r) (qP r)

@[simp] theorem dropFaceP_run (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB) (j : J) :
    (dropFaceP r fi).run j = (r.run j).dropFace (fi.run j) := by
  simp [dropFaceP, Record.dropFace]

/-- **The juxtaposition of the content of the face `fB` with that of the face `fD`** (`Record.sbJuxt`). -/
def sbJuxtP (r : Program J Record eJ recordData) (fB fD : Program J ℕ eJ NB) : Program J Record eJ recordData :=
  let m₁ := formsOfNodeP r (contentOfP r fB)
  let m₂ := formsOfNodeP r (contentOfP r fD)
  let f₁ := getDP (natProgram 0) m₁ ⟨0, none, none, 0⟩
  let f₂ := getDP (natProgram 0) m₂ ⟨0, none, none, 0⟩
  let x := slJuxtStepP M f₂ r f₁
  let r' := (projectFirst recordData bvformBits).comp x
  let F := (projectSecond recordData bvformBits).comp x
  let n := lengthProgram (exprsP r)
  ifProgram (isNatProgram (lengthProgram m₁) 0) r (ifProgram (isNatProgram (lengthProgram m₂) 0) r
    (recordP (graphP r') (vertexTreesP r') (stretchesP r') (setContentFacesP r fB (addP n (natProgram 4))) (programP r')
      (exprsP r')
      (mapWithProgram (filterWithProgram (formsP r) (notP (eqP (fNodeP (entProgram bvformBits)) (inProgram (fNodeP f₂)))))
        (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram (fNodeP f₁))) (inProgram F) (entProgram bvformBits)))
      (qP r')))

theorem sbJuxtP_run (r : Program J Record eJ recordData) (fB fD : Program J ℕ eJ NB) (j : J) :
    (sbJuxtP M r fB fD).run j = (r.run j).sbJuxt ops (fB.run j) (fD.run j) := by
  rw [sbJuxt_eq, formOfNode_eq, formOfNode_eq]
  by_cases h₁ : ((r.run j).forms.filter fun fm => decide (fm.node = (r.run j).contentOf (fB.run j))).length = 0
  · simp only [sbJuxtP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h₁, decide_true,
      if_true]
  · by_cases h₂ : ((r.run j).forms.filter fun fm => decide (fm.node = (r.run j).contentOf (fD.run j))).length = 0
    · simp only [sbJuxtP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h₁, h₂, decide_true,
        decide_false, Bool.false_eq_true, if_true, if_false]
    · simp only [sbJuxtP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, h₁, h₂,
        decide_false, Bool.false_eq_true, if_false, recordP_run, Program.comp_run, Function.comp_apply,
        projectFirst_run, projectSecond_run, graphP_run, vertexTreesP_run, stretchesP_run, setContentFacesP_run,
        addP_run, exprsP_run, natProgram_run, programP_run, qProgram_run, slJuxtStepP_run, getDP_run, mapWithProgram_run,
        filterWithProgram_run, formsP_run, notP_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run]
      have hf : ∀ (R : Record), (slJuxtStep ops (((r.run j).forms.filter fun fm =>
          decide (fm.node = (r.run j).contentOf (fD.run j))).getD 0 ⟨0, none, none, 0⟩) (R, ((r.run j).forms.filter
          fun fm => decide (fm.node = (r.run j).contentOf (fB.run j))).getD 0 ⟨0, none, none, 0⟩)).1.faces = R.faces ∧
          (slJuxtStep ops (((r.run j).forms.filter fun fm =>
          decide (fm.node = (r.run j).contentOf (fD.run j))).getD 0 ⟨0, none, none, 0⟩) (R, ((r.run j).forms.filter
          fun fm => decide (fm.node = (r.run j).contentOf (fB.run j))).getD 0 ⟨0, none, none, 0⟩)).1.forms = R.forms := by
        intro R; simp [slJuxtStep, Record.pushExprs_eq_with]
      simp only [decide_not, decide_eq_true_eq]

end Machines

end SymPlGH.Paper.Section14Record
