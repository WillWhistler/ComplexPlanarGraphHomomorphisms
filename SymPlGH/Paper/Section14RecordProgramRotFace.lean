module

public import SymPlGH.Paper.Section14RecordProgramFormsEmit
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The rotation of a content by machines (proof of Lemma 14.23)

A rotation of the content of a face (`Record.rotFace`) writes the five nodes of `rotateNodes` and the form
`rotateForm`; both read the string of a node of the program only through the wire carried across it and the index of
the scalar (`KitFormOps.rotWire`, `KitFormOps.rotConst`). Given machines for these two at a node of a program
(`RotMachines`), the nodes, the form, the rotated record and the rotation by the first item are computed by machines
on every input (`rotateNodesP_run`, `rotateFormP_run`, `rotFaceP_run`, `rotItemFaceP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  entProgram entProgram_run eqP eqP_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run getDP getDP_run
  isNatProgram isNatProgram_run notP notP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The encoding of a program with a node. -/
abbrev progNodeBits : BitEncoding (WordProgram × ℕ) := prodBitEncoding programBits NB

/-- **Machines for the rotations of the kit at a node of a program**: the wire carried across the string of the node
`p` of the program `ws` on the side `s`, and the index of the scalar of a rotation with the wires `R`, `L` across
it. -/
structure RotMachines (ops : KitFormOps K Kt letters bank Gen) where
  wireAt : Program (Bool × (WordProgram × ℕ) × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding progNodeBits NB)) NB
  constAt : Program (Option ℕ × Option ℕ × (WordProgram × ℕ)) ℕ
    (prodBitEncoding optNB (prodBitEncoding optNB progNodeBits)) NB
  wireAt_run : ∀ s ws p b, wireAt.run (s, (ws, p), b) = ops.rotWire s (ws.word p) b
  constAt_run : ∀ R L ws p, constAt.run (R, L, (ws, p)) = ops.rotConst R L (ws.word p)

namespace RotMachines

variable {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops)
variable {J : Type} {eJ : BitEncoding J}

/-- The wire carried across the string of the node `p` of `ws`, for an optional wire. -/
def rotOptAtP (s : Bool) (ws : Program J WordProgram eJ programBits) (p : Program J ℕ eJ NB)
    (o : Program J (Option ℕ) eJ optNB) : Program J (Option ℕ) eJ optNB :=
  ifProgram ((optionIsSome NB).comp o)
    ((optionSome NB).comp (M.wireAt.comp ((constant _ BB s).fanout ((ws.fanout p).fanout ((optionGetD NB 0).comp o)))))
    (constant _ optNB none)

@[simp] theorem rotOptAtP_run (s : Bool) (ws : Program J WordProgram eJ programBits) (p : Program J ℕ eJ NB)
    (o : Program J (Option ℕ) eJ optNB) (j : J) :
    (M.rotOptAtP s ws p o).run j = (o.run j).map (ops.rotWire s ((ws.run j).word (p.run j))) := by
  simp only [rotOptAtP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, optionSome_run,
    Program.fanout_run, constant_run, optionGetD_run, M.wireAt_run]
  cases o.run j <;> rfl

/-- The node carrying one side of a form across the string of the node `p`. -/
def rotSideAtP (s : Bool) (ws : Program J WordProgram eJ programBits) (p : Program J ℕ eJ NB)
    (o : Program J (Option ℕ) eJ optNB) : Program J ENode eJ enodeBits :=
  ifProgram ((optionIsSome NB).comp o)
    (transportP p (M.wireAt.comp ((constant _ BB s).fanout ((ws.fanout p).fanout ((optionGetD NB 0).comp o))))
      ops.rotInv)
    (identP p)

@[simp] theorem rotSideAtP_run (s : Bool) (ws : Program J WordProgram eJ programBits) (p : Program J ℕ eJ NB)
    (o : Program J (Option ℕ) eJ optNB) (j : J) :
    (M.rotSideAtP s ws p o).run j = rotSideNode ops s ((ws.run j).word (p.run j)) (p.run j) (o.run j) := by
  simp only [rotSideAtP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, transportP_run,
    Program.fanout_run, constant_run, optionGetD_run, M.wireAt_run, identP_run]
  cases o.run j <;> rfl

/-- **The nodes of a rotation** of the node of the form `f` of the record `r` by its first `k` letters, across the
string of the node `p` (`rotateNodes`). -/
def rotateNodesP (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (p k : Program J ℕ eJ NB) :
    Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  let n := lengthProgram (exprsP r)
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP (M.rotSideAtP true (programP r) p (fRightP f))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (M.rotSideAtP false (programP r) p (fLeftP f))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (rotMapP n (addP n (natProgram 1)) (fMapP f) k)
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
          (scalarP (M.constAt.comp ((fRightP f).fanout ((fLeftP f).fanout ((programP r).fanout p))))
            (addP n (natProgram 2)))
          (singleProgram (rotateP (fNodeP f) k)))))

@[simp] theorem rotateNodesP_run (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits)
    (p k : Program J ℕ eJ NB) (j : J) :
    (M.rotateNodesP r f p k).run j = rotateNodes ops (r.run j) (f.run j) (p.run j) (k.run j) := by
  simp [rotateNodesP, rotateNodes, M.constAt_run]

/-- **The form of a rotation** (`rotateForm`). -/
def rotateFormP (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (p : Program J ℕ eJ NB) :
    Program J BVForm eJ bvformBits :=
  bvformP (addP (lengthProgram (exprsP r)) (natProgram 4)) (M.rotOptAtP true (programP r) p (fRightP f))
    (M.rotOptAtP false (programP r) p (fLeftP f)) (addP (lengthProgram (exprsP r)) (natProgram 3))

@[simp] theorem rotateFormP_run (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits)
    (p : Program J ℕ eJ NB) (j : J) :
    (M.rotateFormP r f p).run j = rotateForm ops (r.run j) (f.run j) (p.run j) := by
  simp [rotateFormP, rotateForm]

end RotMachines

/-! ## The rotated record -/

theorem Record.pushExprs_eq : ∀ (r : Record) (es : List ENode), r.pushExprs es = { r with exprs := r.exprs ++ es }
  | r, [] => by simp [Record.pushExprs]
  | r, e :: es => by
      rw [Record.pushExprs, Record.pushExprs_eq (r.pushExpr e) es]
      simp [Record.pushExpr]

theorem map_enum_eq_modify {α : Type} (l : List α) (i : ℕ) (g : α → α) :
    (l.mapIdx fun k a => (k, a)).map (fun x => if x.1 = i then g x.2 else x.2) = l.modify i g := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_modify]
  split_ifs <;> simp_all

theorem flatMap_ite_single_eq_filter {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.flatMap fun a => if p a then [a] else []) = l.filter p
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_single_eq_filter p l]
      cases p a <;> rfl

section Face

variable {J : Type} {eJ : BitEncoding J}

/-- The content of the face `fi` of a record. -/
def contentOfP (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  (projectSecond _ NB).comp ((projectSecond LNB _).comp (getDP fi (facesP r) ([], [], 0)))

@[simp] theorem contentOfP_run (r : Program J Record eJ recordData) (fi : Program J ℕ eJ NB) (j : J) :
    (contentOfP r fi).run j = (r.run j).contentOf (fi.run j) := by
  simp [contentOfP, Record.contentOf]

/-- The stored forms of a node. -/
def formsOfNodeP (r : Program J Record eJ recordData) (c : Program J ℕ eJ NB) :
    Program J (List BVForm) eJ (listBitEncoding bvformBits) :=
  flatMapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram c)) (singleProgram (entProgram bvformBits))
    (constant _ (listBitEncoding bvformBits) []))

theorem formsOfNodeP_run (r : Program J Record eJ recordData) (c : Program J ℕ eJ NB) (j : J) :
    (formsOfNodeP r c).run j = (r.run j).forms.filter fun fm => decide (fm.node = c.run j) := by
  simp only [formsOfNodeP, flatMapWithProgram_run, formsP_run, ifProgram_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run,
    singleProgram_run, constant_run]
  exact flatMap_ite_single_eq_filter _ _

theorem formOfNode_eq (r : Record) (c : ℕ) :
    r.formOfNode c = if (r.forms.filter fun fm => decide (fm.node = c)).length = 0 then none
      else some ((r.forms.filter fun fm => decide (fm.node = c)).getD 0 ⟨0, none, none, 0⟩) := by
  rw [Record.formOfNode, ← List.head?_filter]
  generalize List.filter (fun fm => decide (fm.node = c)) r.forms = l
  cases l <;> rfl

/-- The faces with the content of the face `fi` replaced by the node `c`. -/
def setContentFacesP (r : Program J Record eJ recordData) (fi c : Program J ℕ eJ NB) :
    Program J (List (List ℕ × List (List RItem) × ℕ)) eJ (listBitEncoding faceBits) :=
  let e : Program ((ℕ × (List ℕ × List (List RItem) × ℕ)) × J) (ℕ × (List ℕ × List (List RItem) × ℕ))
    (prodBitEncoding (prodBitEncoding NB faceBits) eJ) (prodBitEncoding NB faceBits) := entProgram _
  let f := (projectSecond NB faceBits).comp e
  mapWithProgram (enumProgram (facesP r)) (ifProgram (eqP ((projectFirst NB faceBits).comp e) (inProgram fi))
    (((projectFirst LNB _).comp f).fanout (((projectFirst _ NB).comp ((projectSecond LNB _).comp f)).fanout (inProgram c)))
    f)

theorem setContentFacesP_run (r : Program J Record eJ recordData) (fi c : Program J ℕ eJ NB) (j : J) :
    (setContentFacesP r fi c).run j = (r.run j).faces.modify (fi.run j) fun f => (f.1, f.2.1, c.run j) := by
  rw [← map_enum_eq_modify]
  simp only [setContentFacesP, mapWithProgram_run, enumProgram_run, facesP_run, ifProgram_run, eqP_run, Program.comp_run,
    Function.comp_apply, entProgram_run, projectFirst_run, projectSecond_run, inProgram_run, Program.fanout_run]
  congr 1; funext a
  by_cases h : a.1 = fi.run j <;> simp [h]

end Face

namespace RotMachines

variable {ops : KitFormOps K Kt letters bank Gen} (M : RotMachines ops)
variable {J : Type} {eJ : BitEncoding J}

/-- The rotated record when the content has a stored form `fm`. -/
def rotFaceSomeP (r : Program J Record eJ recordData) (fm : Program J BVForm eJ bvformBits) (fi p k : Program J ℕ eJ NB) :
    Program J Record eJ recordData :=
  let n := lengthProgram (exprsP r)
  recordP (graphP r) (vertexTreesP r) (stretchesP r) (setContentFacesP r fi (addP n (natProgram 4))) (programP r)
    (appP (exprsP r) (M.rotateNodesP r fm p k))
    (mapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram (fNodeP fm))) (inProgram (M.rotateFormP r fm p))
      (entProgram bvformBits)))
    (qP r)

/-- **The content of the face `fi` rotated by its first `k` letters across the string of the node `p`**
(`Record.rotFace`), by a machine. -/
def rotFaceP (r : Program J Record eJ recordData) (fi p k : Program J ℕ eJ NB) : Program J Record eJ recordData :=
  let ms := formsOfNodeP r (contentOfP r fi)
  ifProgram (isNatProgram (lengthProgram ms) 0) r (M.rotFaceSomeP r (getDP (natProgram 0) ms ⟨0, none, none, 0⟩) fi p k)

/-- **The machine computes the rotation of a content.** -/
theorem rotFaceP_run (r : Program J Record eJ recordData) (fi p k : Program J ℕ eJ NB) (j : J) :
    (M.rotFaceP r fi p k).run j = (r.run j).rotFace ops (fi.run j) (p.run j) (k.run j) := by
  unfold Record.rotFace
  rw [formOfNode_eq]
  simp only [rotFaceP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, contentOfP_run, decide_eq_true_eq]
  split_ifs with h
  · rfl
  · simp only [rotFaceSomeP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, setContentFacesP_run,
      addP_run, lengthProgram_run, exprsP_run, natProgram_run, programP_run, appP_run, rotateNodesP_run, getDP_run,
      mapWithProgram_run, formsP_run, ifProgram_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run, rotateFormP_run, qProgram_run,
      Record.setForm, Record.setContent, Record.pushExprs_eq, decide_eq_true_eq, formsOfNodeP_run, contentOfP_run]

/-- **The content of the face `fi` rotated by its first item** (`Record.rotItemFace`), the item given as a node with
an orientation, by a machine. -/
def rotNodeFaceP (r : Program J Record eJ recordData) (fi p : Program J ℕ eJ NB) (o : Program J Bool eJ BB) :
    Program J Record eJ recordData :=
  let len := getDP p (CoreProg.wordLensProgram.comp (programP r)) 0
  ifProgram o (M.rotFaceP r fi p len)
    (M.rotFaceP (recordP (graphP r) (vertexTreesP r) (stretchesP r) (facesP r)
        (appP (programP r) (singleProgram (dualNodeP p))) (exprsP r) (formsP r) (qP r)) fi (lengthProgram (programP r)) len)

theorem rotNodeFaceP_run (r : Program J Record eJ recordData) (fi p : Program J ℕ eJ NB) (o : Program J Bool eJ BB)
    (j : J) : (M.rotNodeFaceP r fi p o).run j = (r.run j).rotItemFace ops (fi.run j) (.node (p.run j) (o.run j)) := by
  simp only [rotNodeFaceP, ifProgram_run, rotFaceP_run, getDP_run, Program.comp_run, Function.comp_apply,
    CoreProg.wordLensProgram_run, programP_run, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, facesP_run,
    appP_run, singleProgram_run, dualNodeP_run, exprsP_run, formsP_run, qProgram_run, lengthProgram_run, ← CoreProg.word_length]
  cases o.run j
  · simp only [Record.rotItemFace, Record.pushWord, Bool.false_eq_true, if_false]
  · simp only [Record.rotItemFace, if_true]

end RotMachines

end SymPlGH.Paper.Section14Record
