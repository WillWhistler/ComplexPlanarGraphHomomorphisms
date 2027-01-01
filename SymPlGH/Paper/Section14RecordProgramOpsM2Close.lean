module

public import SymPlGH.Paper.Section14RecordProgramOpsDarts
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The machine of the closing of the contraction (Lemma 14.8 on records)

`m2CloseP` computes the closing of the cups against the old interval (`m2CloseStage`): one node of the program for
the dual of the string of the pieces, two closing nodes of the expressions, the content of the face and the form
moved to them (`m2CloseP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run)

/-- The input of the closing: whether it closes, the content, the letter, the node of the string, the record. -/
abbrev CloseIn := (Bool × ℕ × ℕ × ℕ) × Record

/-- The encoding of the input of the closing. -/
abbrev closeInBits : BitEncoding CloseIn := prodBitEncoding (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB NB)))
  recordData

namespace M2Close

/-- Whether the closing happens. -/
def clDeadP : Program CloseIn Bool closeInBits BB := (projectFirst BB _).comp (projectFirst _ recordData)
/-- The content of the face of `ra`. -/
def clTopP : Program CloseIn ℕ closeInBits NB :=
  (projectFirst NB _).comp ((projectSecond BB _).comp (projectFirst _ recordData))
/-- The letter of the closing. -/
def clPosP : Program CloseIn ℕ closeInBits NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (projectFirst _ recordData)))
/-- The node of the string of the pieces. -/
def clYP : Program CloseIn ℕ closeInBits NB :=
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp (projectFirst _ recordData)))
/-- The record. -/
def clRecP : Program CloseIn Record closeInBits recordData := projectSecond _ recordData

@[simp] theorem clDeadP_run (j : CloseIn) : clDeadP.run j = j.1.1 := rfl
@[simp] theorem clTopP_run (j : CloseIn) : clTopP.run j = j.1.2.1 := rfl
@[simp] theorem clPosP_run (j : CloseIn) : clPosP.run j = j.1.2.2.1 := rfl
@[simp] theorem clYP_run (j : CloseIn) : clYP.run j = j.1.2.2.2 := rfl
@[simp] theorem clRecP_run (j : CloseIn) : clRecP.run j = j.2 := rfl

section Forms

variable {I : Type} {eI : BitEncoding I}

/-- The fields of a base-vector form. -/
def clBvFieldsP (b : Program I BVForm eI bvformBits) :
    Program I (ℕ × Option ℕ × Option ℕ × ℕ) eI
      (prodBitEncoding NB (prodBitEncoding (optionBitEncoding NB) (prodBitEncoding (optionBitEncoding NB) NB))) :=
  (injOutP _ BVForm.toFields BVForm.toFields_injective).comp b

/-- A base-vector form from programs of its fields. -/
def clMkFormP (node : Program I ℕ eI NB) (right left : Program I (Option ℕ) eI (optionBitEncoding NB))
    (map : Program I ℕ eI NB) : Program I BVForm eI bvformBits :=
  castP bvformBits (node.fanout (right.fanout (left.fanout map))) (fun i => ⟨node.run i, right.run i, left.run i,
    map.run i⟩) fun _ => rfl

@[simp] theorem clMkFormP_run (node : Program I ℕ eI NB) (right left : Program I (Option ℕ) eI (optionBitEncoding NB))
    (map : Program I ℕ eI NB) (i : I) : (clMkFormP node right left map).run i = ⟨node.run i, right.run i, left.run i,
      map.run i⟩ := rfl

/-- The node of a form. -/
def clFNodeP (b : Program I BVForm eI bvformBits) : Program I ℕ eI NB := (projectFirst NB _).comp (clBvFieldsP b)
/-- The right wire of a form. -/
def clFRightP (b : Program I BVForm eI bvformBits) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  (projectFirst _ _).comp ((projectSecond NB _).comp (clBvFieldsP b))
/-- The left wire of a form. -/
def clFLeftP (b : Program I BVForm eI bvformBits) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond NB _).comp (clBvFieldsP b)))
/-- The map of a form. -/
def clFMapP (b : Program I BVForm eI bvformBits) : Program I ℕ eI NB :=
  (projectSecond _ NB).comp ((projectSecond _ _).comp ((projectSecond NB _).comp (clBvFieldsP b)))

@[simp] theorem clFNodeP_run (b : Program I BVForm eI bvformBits) (i : I) : (clFNodeP b).run i = (b.run i).node := rfl
@[simp] theorem clFRightP_run (b : Program I BVForm eI bvformBits) (i : I) : (clFRightP b).run i = (b.run i).right := rfl
@[simp] theorem clFLeftP_run (b : Program I BVForm eI bvformBits) (i : I) : (clFLeftP b).run i = (b.run i).left := rfl
@[simp] theorem clFMapP_run (b : Program I BVForm eI bvformBits) (i : I) : (clFMapP b).run i = (b.run i).map := rfl

end Forms

/-- The forms of the content. -/
def clMatchP : Program CloseIn (List BVForm) closeInBits (listBitEncoding bvformBits) :=
  flatMapWithProgram (formsP clRecP) (ifProgram (eqP (clFNodeP (entProgram bvformBits)) (inProgram clTopP)) (singleProgram (entProgram bvformBits))
    (constant _ (listBitEncoding bvformBits) []))

/-- The form of the content (`find?` with its default). -/
def clFmP : Program CloseIn BVForm closeInBits bvformBits :=
  getDP (natProgram 0) clMatchP ⟨0, none, none, 0⟩ |> fun p =>
    ifProgram (eqP (lengthProgram clMatchP) (natProgram 0)) (clMkFormP clTopP (constant _ _ none) (constant _ _ none) clTopP) p

theorem find?_eq_filter_head {α : Type} (p : α → Bool) (l : List α) (d : α) :
    (l.find? p).getD d = if (l.filter p).length = 0 then d else (l.filter p).getD 0 d := by
  rw [← List.head?_filter]
  rcases l.filter p with _ | ⟨a, l'⟩ <;> rfl

theorem flatMap_ite_eq_filter_gen {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.flatMap fun a => if p a then [a] else []) = l.filter p
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_eq_filter_gen p l]
      cases p a <;> rfl

theorem clMatchP_run (j : CloseIn) : clMatchP.run j = j.2.forms.filter fun fm => fm.node == j.1.2.1 := by
  simp only [clMatchP, flatMapWithProgram_run, formsP_run, clRecP_run, ifProgram_run, eqP_run, clFNodeP_run, entProgram_run, inProgram_run,
    clTopP_run, singleProgram_run, constant_run]
  rw [← flatMap_ite_eq_filter_gen]
  congr 1

theorem clFmP_run (j : CloseIn) :
    clFmP.run j = (j.2.forms.find? fun fm => fm.node == j.1.2.1).getD ⟨j.1.2.1, none, none, j.1.2.1⟩ := by
  rw [find?_eq_filter_head]
  simp only [clFmP, ifProgram_run, eqP_run, lengthProgram_run, natProgram_run, clMatchP_run, getDP_run, clMkFormP_run, clTopP_run,
    constant_run]
  split_ifs <;> simp_all

/-- The record after the closing. -/
def clClosedP : Program CloseIn Record closeInBits recordData :=
  let n : Program CloseIn ℕ closeInBits NB := lengthProgram (exprsP clRecP)
  let len : Program CloseIn ℕ closeInBits NB := lengthProgram (programP clRecP)
  let close (a : Program CloseIn ℕ closeInBits NB) : Program CloseIn ENode closeInBits enodeBits :=
    enodeP ((natProgram 5).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP a
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP clPosP (singleProgram len))).fanout ((constant _ LNB []).fanout
        ((constant _ LNB []).fanout (constant _ (optionBitEncoding rtreeBits) none)))))
      (fun j => .close (a.run j) j.1.2.2.1 j.2.program.length) fun j => by simp [ENode.fields]; rfl
  let face : Program ((List ℕ × List (List RItem) × ℕ) × CloseIn) (List ℕ × List (List RItem) × ℕ)
      (prodBitEncoding faceBits closeInBits) faceBits :=
    ifProgram (eqP ((projectSecond _ NB).comp ((projectSecond LNB _).comp (entProgram faceBits))) (inProgram clTopP))
      ((projectFirst LNB _).comp (entProgram faceBits) |>.fanout
        (((projectFirst _ NB).comp ((projectSecond LNB _).comp (entProgram faceBits))).fanout (addP (inProgram n) (natProgram 1))))
      (entProgram faceBits)
  let form : Program (BVForm × CloseIn) BVForm (prodBitEncoding bvformBits closeInBits) bvformBits :=
    ifProgram (eqP (clFNodeP (entProgram bvformBits)) (inProgram clTopP))
      (clMkFormP (addP (inProgram n) (natProgram 1)) (clFRightP (inProgram clFmP)) (clFLeftP (inProgram clFmP)) (inProgram n)) (entProgram bvformBits)
  recordP (graphP clRecP) (vertexTreesP clRecP) (stretchesP clRecP) (mapWithProgram (facesP clRecP) face)
    (appP (programP clRecP) (singleProgram (dualNodeP clYP)))
    (appP (exprsP clRecP) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (close (clFMapP clFmP)) (singleProgram (close clTopP))))
    (mapWithProgram (formsP clRecP) form) (qP clRecP)

/-- **The machine of the closing.** -/
def m2CloseP : Program CloseIn Record closeInBits recordData := ifProgram clDeadP clClosedP clRecP

theorem m2CloseP_run (dead : Bool) (top pos y : ℕ) (r : Record) :
    m2CloseP.run ((dead, top, pos, y), r) = m2CloseStage dead top pos y r := by
  unfold m2CloseStage
  cases dead
  · simp [m2CloseP]
  · simp only [m2CloseP, ifProgram_run, clDeadP_run, if_true]
    have hfm := clFmP_run ((true, top, pos, y), r)
    simp only at hfm
    simp only [clClosedP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, mapWithProgram_run, facesP_run,
      appP_run, programP_run, singleProgram_run, dualNodeP_run, exprsP_run, formsP_run, qProgram_run, clRecP_run, clYP_run,
      SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, enodeP_run, clFMapP_run, clTopP_run, hfm]
    congr 1
    · congr 1; funext f
      simp [ifProgram_run, eqP_run, entProgram_run, inProgram_run, clTopP_run, addP_run, natProgram_run, lengthProgram_run, exprsP_run, clRecP_run]
      by_cases h : f.2.2 = top <;> simp [h]
    · congr 1; funext g
      simp [ifProgram_run, eqP_run, clFNodeP_run, entProgram_run, inProgram_run, clTopP_run, clMkFormP_run, addP_run, natProgram_run,
        lengthProgram_run, exprsP_run, clRecP_run, clFRightP_run, clFLeftP_run, hfm]
      by_cases h : g.node = top <;> simp [h]

end M2Close

end SymPlGH.Paper.Section14Record
