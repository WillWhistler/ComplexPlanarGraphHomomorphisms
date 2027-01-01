module

public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The value of a free word at a list of leaves, as a program (for Lemma 14.36)

The maps on `Inv` in the proof of Lemma 14.36 are, on `Inv`, the images of starts or fixed slots under the values of
fixed free words at the stored lists of the leaves (Lemma 14.54 (ML3), `plusFreeLabel_eq`). This file computes such an
image by a program: the letters of the word, read off the list of the leaves, act on the slot one after the other,
from the last letter to the first, each by its permutation or the inverse.

* `freeWordSlot`: the image of a point under the value of the word `FreeGroup.mk w` at the leaves;
* `freeWordSlotP`, `freeWordSlotP_run`: **the program of the image**, a fold of finite state over the letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {Pt Sl : Type} [Fintype Pt] [Fintype Sl] (ePt : BitEncoding Pt) (eSl : BitEncoding Sl)
  (act : Pt → Equiv.Perm Sl) (dflt : Pt)

/-- **The image of a point under the value of a free word at a list of leaves**: every letter `j` acts by the
permutation of the leaf `j`. -/
def freeWordSlot (leaves : List Pt) (w : List (ℕ × Bool)) (x : Sl) : Sl :=
  (FreeGroup.lift (fun j => act (leaves.getD j dflt)) (FreeGroup.mk w)) x

/-- One letter acting on a point: by the permutation of its leaf, or by the inverse. -/
def freeWordStep (s : Sl × (Pt × Bool)) : Sl := if s.2.2 then act s.2.1 s.1 else (act s.2.1).symm s.1

/-- The step as a program of finite domain. -/
def freeWordStepP : Program (Sl × (Pt × Bool)) Sl (prodBitEncoding eSl (prodBitEncoding ePt boolBitEncoding)) eSl :=
  ofFiniteDomain _ eSl (freeWordStep act)

/-- The largest size of an encoded point. -/
def slSizeMax : ℕ := (Finset.univ : Finset Sl).sup eSl.size

theorem slSize_le (x : Sl) : eSl.size x ≤ slSizeMax eSl := Finset.le_sup (f := eSl.size) (Finset.mem_univ x)

theorem freeWordStep_bound :
    IntermediateStateSizeBound eSl (prodBitEncoding ePt boolBitEncoding) (freeWordStepP ePt eSl act).run
      (monomialMajorant (slSizeMax eSl) 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant, pow_zero, mul_one, Polynomial.eval_C]
  exact slSize_le eSl _

/-- The letters of a word paired with their leaves. -/
def freeWordLettersP :
    Program (List Pt × List (ℕ × Bool)) (List (Pt × Bool))
      (prodBitEncoding (listBitEncoding ePt) (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
      (listBitEncoding (prodBitEncoding ePt boolBitEncoding)) :=
  (mapFramedList ((getDP ((projectFirst _ _).comp (projectFirst _ _)) (projectSecond _ _) dflt).fanout
      ((projectSecond _ _).comp (projectFirst _ _)))).comp
    ((attachRetainedToFramedList (prodBitEncoding natBitEncoding boolBitEncoding) (listBitEncoding ePt)).comp
      (swapProduct _ _))

omit [Fintype Pt] in
theorem freeWordLettersP_run (leaves : List Pt) (w : List (ℕ × Bool)) :
    (freeWordLettersP ePt dflt).run (leaves, w) = w.map fun e => (leaves.getD e.1 dflt, e.2) := by
  simp [freeWordLettersP, getDP_run, Function.comp_def]

/-- **The program of the image of a point under the value of a free word at a list of leaves.** -/
def freeWordSlotP :
    Program ((List Pt × List (ℕ × Bool)) × Sl) Sl
      (prodBitEncoding (prodBitEncoding (listBitEncoding ePt)
        (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))) eSl) eSl :=
  (threadedListFold eSl (prodBitEncoding ePt boolBitEncoding) (freeWordStepP ePt eSl act) (slSizeMax eSl) 0
      (freeWordStep_bound ePt eSl act)).comp
    ((projectSecond _ _).fanout ((reverseFramedList _).comp ((freeWordLettersP ePt dflt).comp (projectFirst _ _))))

omit [Fintype Pt] [Fintype Sl] in
theorem foldl_freeWordStep (l : List (Pt × Bool)) (x : Sl) :
    l.reverse.foldl (fun s e => freeWordStep act (s, e)) x =
      (l.map fun e => cond e.2 (act e.1) (act e.1)⁻¹).prod x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
      rw [List.reverse_cons, List.foldl_append, ih, List.map_cons, List.prod_cons]
      simp only [List.foldl_cons, List.foldl_nil, freeWordStep, Equiv.Perm.mul_apply]
      cases e.2 <;> rfl

/-- **The program computes the image of the point under the value of the word.** -/
theorem freeWordSlotP_run (leaves : List Pt) (w : List (ℕ × Bool)) (x : Sl) :
    (freeWordSlotP ePt eSl act dflt).run ((leaves, w), x) = freeWordSlot act dflt leaves w x := by
  simp only [freeWordSlotP, Program.comp_run, Program.fanout_run, projectSecond_run, projectFirst_run,
    threadedListFold_run, SymPlGH.Complexity.TM2ThreadedListFold.foldWords, freeWordLettersP_run]
  simp only [reverseFramedList, freeWordStepP, ofFiniteDomain_run]
  rw [foldl_freeWordStep, freeWordSlot, FreeGroup.lift_mk, List.map_map]
  rfl

end SymPlGH.Paper.Section14Record
