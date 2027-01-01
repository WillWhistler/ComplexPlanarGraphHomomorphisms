module

public import SymPlGH.Paper.Section14RecordProgramFormsEmit

/-!
# Contents with their forms read by machines (proof of Lemma 14.21)

A content with its form whose boxes, numbers, words and shape are read from an input by machines (`PFTree`) is
written by one machine (`PFTree.emitP`) from an address: the nodes and the form of the tree at that address, as
`FTree.emit` writes them, when the word given at every rotation is the word of its node (`PFTree.emitP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run)

/-- **A content with its form read by machines** on the input `J`: boxes, cups, rotations (with the word of the
rotated node), juxtapositions, closings and fixed scalars with their numbers computed from the input, and a choice
between two contents by a test of the input. -/
inductive PFTree (J : Type) (eJ : BitEncoding J)
  | box (R L : Program J (Option ℕ) eJ optNB) (tag t : Program J ℕ eJ NB) (g : Program J (List ℕ) eJ LNB)
  | cup (p : Program J ℕ eJ NB)
  | rot (a : PFTree J eJ) (p k : Program J ℕ eJ NB) (Q : Program J Word eJ wordBits)
  | juxt (a b : PFTree J eJ)
  | close (a : PFTree J eJ) (i p : Program J ℕ eJ NB)
  | scalar (c : Program J ℕ eJ NB) (a : PFTree J eJ)
  | ite (c : Program J Bool eJ BB) (a b : PFTree J eJ)

namespace PFTree

variable {J : Type} {eJ : BitEncoding J}

/-- The content at an input. -/
def eval : PFTree J eJ → J → FTree
  | .box R L tag t g, j => .box (R.run j) (L.run j) (tag.run j) (t.run j) (g.run j)
  | .cup p, j => .cup (p.run j)
  | .rot a p k _, j => .rot (a.eval j) (p.run j) (k.run j)
  | .juxt a b, j => .juxt (a.eval j) (b.eval j)
  | .close a i p, j => .close (a.eval j) (i.run j) (p.run j)
  | .scalar c a, j => .scalar (c.run j) (a.eval j)
  | .ite c a b, j => if c.run j then a.eval j else b.eval j

/-- The words given at the rotations of the content at an input are the words `wd` of their nodes. -/
def WordsAt (wd : ℕ → Word) : PFTree J eJ → J → Prop
  | .box .., _ => True
  | .cup _, _ => True
  | .rot a p _ Q, j => a.WordsAt wd j ∧ Q.run j = wd (p.run j)
  | .juxt a b, j => a.WordsAt wd j ∧ b.WordsAt wd j
  | .close a _ _, j => a.WordsAt wd j
  | .scalar _ a, j => a.WordsAt wd j
  | .ite c a b, j => if c.run j then a.WordsAt wd j else b.WordsAt wd j

/-- The output of the writer: the nodes and the form. -/
abbrev outFBits : BitEncoding (List ENode × BVForm) := prodBitEncoding (listBitEncoding enodeBits) bvformBits

/-- The nodes of a written content. -/
def nodesOf (E : Program (J × ℕ) (List ENode × BVForm) (PTree.inBits eJ) outFBits) :
    Program (J × ℕ) (List ENode) (PTree.inBits eJ) (listBitEncoding enodeBits) := (projectFirst _ bvformBits).comp E
/-- The form of a written content. -/
def formOf (E : Program (J × ℕ) (List ENode × BVForm) (PTree.inBits eJ) outFBits) :
    Program (J × ℕ) BVForm (PTree.inBits eJ) bvformBits := (projectSecond (listBitEncoding enodeBits) _).comp E

@[simp] theorem nodesOf_run (E : Program (J × ℕ) (List ENode × BVForm) (PTree.inBits eJ) outFBits) (a : J × ℕ) :
    (nodesOf E).run a = (E.run a).1 := rfl
@[simp] theorem formOf_run (E : Program (J × ℕ) (List ENode × BVForm) (PTree.inBits eJ) outFBits) (a : J × ℕ) :
    (formOf E).run a = (E.run a).2 := rfl

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B) (banks : Program J (List ℕ) eJ LNB) (base₀ : Program J ℕ eJ NB)

/-- **The writer of a content with its form read by machines.** -/
def emitP : PFTree J eJ → Program (J × ℕ) (List ENode × BVForm) (PTree.inBits eJ) outFBits
  | .box R L tag t g =>
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
        (fixedMapP (PTree.onJ tag) (bankNodesP (PTree.onJ banks) (PTree.onJ base₀) (PTree.onJ R) (PTree.onJ L))
          (PTree.onJ g))
        (singleProgram (fixedP (PTree.onJ t) (constant _ _ []) (PTree.onJ g)))).fanout
      (bvformP (addP PTree.BaseP (natProgram 1)) (PTree.onJ R) (PTree.onJ L) PTree.BaseP)
  | .cup p =>
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (cupP (PTree.onJ p)) (singleProgram (cupP (PTree.onJ p)))).fanout
      (bvformP (addP PTree.BaseP (natProgram 1)) (constant _ _ none) (constant _ _ none) PTree.BaseP)
  | .rot a p k Q =>
    let E := emitP a
    let n := addP PTree.BaseP (lengthProgram (nodesOf E))
    (appP (nodesOf E) (rotNodesAtP M (PTree.onJ Q) n (formOf E) (PTree.onJ p) (PTree.onJ k))).fanout
      (rotFormAtP M (PTree.onJ Q) n (formOf E))
  | .juxt a b =>
    let Ea := emitP a
    let la := lengthProgram (nodesOf Ea)
    let Eb := (emitP b).comp ((projectFirst eJ NB).fanout (addP PTree.BaseP la))
    let n := addP (addP PTree.BaseP la) (lengthProgram (nodesOf Eb))
    (appP (appP (nodesOf Ea) (nodesOf Eb))
        (juxtNodesAtP M (PTree.onJ banks) (PTree.onJ base₀) n (formOf Ea) (formOf Eb))).fanout
      (juxtFormAtP M n (formOf Ea) (formOf Eb))
  | .close a i p =>
    let E := emitP a
    let n := addP PTree.BaseP (lengthProgram (nodesOf E))
    (appP (nodesOf E) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP
        (closeP (fMapP (formOf E)) (PTree.onJ i) (PTree.onJ p))
        (singleProgram (closeP (fNodeP (formOf E)) (PTree.onJ i) (PTree.onJ p))))).fanout
      (bvformP (addP n (natProgram 1)) (fRightP (formOf E)) (fLeftP (formOf E)) n)
  | .scalar c a =>
    let E := emitP a
    let n := addP PTree.BaseP (lengthProgram (nodesOf E))
    (appP (nodesOf E) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (scalarP (PTree.onJ c) (fMapP (formOf E)))
        (singleProgram (scalarP (PTree.onJ c) (fNodeP (formOf E)))))).fanout
      (bvformP (addP n (natProgram 1)) (fRightP (formOf E)) (fLeftP (formOf E)) n)
  | .ite c a b => ifProgram (PTree.onJ c) (emitP a) (emitP b)

/-- **The writer writes the content with its form.** -/
theorem emitP_run (wd : ℕ → Word) : ∀ (t : PFTree J eJ) (j : J) (base : ℕ), t.WordsAt wd j →
    (emitP M banks base₀ t).run (j, base) = (t.eval j).emit ops (banks.run j) (base₀.run j) wd base
  | .box R L tag t g, j, base, _ => by
      simp [emitP, eval, FTree.emit, PTree.onJ, PTree.BaseP]
  | .cup p, j, base, _ => by
      simp [emitP, eval, FTree.emit, PTree.onJ, PTree.BaseP]
  | .rot a p k Q, j, base, h => by
      have ha := emitP_run wd a j base h.1
      simp only [emitP, eval, FTree.emit, Program.fanout_run, appP_run, nodesOf_run, formOf_run, ha,
        rotNodesAtP_run, rotFormAtP_run, addP_run, lengthProgram_run, PTree.onJ, PTree.BaseP, Program.comp_run,
        Function.comp_apply, projectFirst_run, projectSecond_run, h.2]
  | .juxt a b, j, base, h => by
      have ha := emitP_run wd a j base h.1
      have hb := emitP_run wd b j (base + ((a.eval j).emit ops (banks.run j) (base₀.run j) wd base).1.length) h.2
      simp only [emitP, eval, FTree.emit, Program.fanout_run, appP_run, nodesOf_run, formOf_run, ha,
        juxtNodesAtP_run, juxtFormAtP_run, addP_run, lengthProgram_run, PTree.onJ, PTree.BaseP, Program.comp_run,
        Function.comp_apply, projectFirst_run, projectSecond_run, hb]
  | .close a i p, j, base, h => by
      have ha := emitP_run wd a j base h
      simp [emitP, eval, FTree.emit, ha, PTree.onJ, PTree.BaseP]
  | .scalar c a, j, base, h => by
      have ha := emitP_run wd a j base h
      simp [emitP, eval, FTree.emit, ha, PTree.onJ, PTree.BaseP]
  | .ite c a b, j, base, h => by
      change (if (PTree.onJ c).run (j, base) = true then (emitP M banks base₀ a).run (j, base)
        else (emitP M banks base₀ b).run (j, base)) = (if c.run j = true then a.eval j else b.eval j).emit ops
          (banks.run j) (base₀.run j) wd base
      change (if c.run j = true then _ else _) = _
      simp only [WordsAt] at h
      split
      · next hc => rw [if_pos hc] at h; exact emitP_run wd a j base h
      · next hc => rw [if_neg hc] at h; exact emitP_run wd b j base h

end PFTree

namespace PFTree

variable {J J' : Type} {eJ : BitEncoding J} {eJ' : BitEncoding J'}

/-- A content read through a machine from another input. -/
def comap (f : Program J' J eJ' eJ) : PFTree J eJ → PFTree J' eJ'
  | .box R L tag t g => .box (R.comp f) (L.comp f) (tag.comp f) (t.comp f) (g.comp f)
  | .cup p => .cup (p.comp f)
  | .rot a p k Q => .rot (a.comap f) (p.comp f) (k.comp f) (Q.comp f)
  | .juxt a b => .juxt (a.comap f) (b.comap f)
  | .close a i p => .close (a.comap f) (i.comp f) (p.comp f)
  | .scalar c a => .scalar (c.comp f) (a.comap f)
  | .ite c a b => .ite (c.comp f) (a.comap f) (b.comap f)

theorem eval_comap (f : Program J' J eJ' eJ) : ∀ (t : PFTree J eJ) (j : J'), (t.comap f).eval j = t.eval (f.run j)
  | .box .., j => rfl
  | .cup _, j => rfl
  | .rot a p k Q, j => by simp [comap, eval, eval_comap f a j]
  | .juxt a b, j => by simp [comap, eval, eval_comap f a j, eval_comap f b j]
  | .close a i p, j => by simp [comap, eval, eval_comap f a j]
  | .scalar c a, j => by simp [comap, eval, eval_comap f a j]
  | .ite c a b, j => by simp [comap, eval, eval_comap f a j, eval_comap f b j]

theorem wordsAt_comap (wd : ℕ → Word) (f : Program J' J eJ' eJ) : ∀ (t : PFTree J eJ) (j : J'),
    (t.comap f).WordsAt wd j ↔ t.WordsAt wd (f.run j)
  | .box .., j => Iff.rfl
  | .cup _, j => Iff.rfl
  | .rot a p k Q, j => by simp [comap, WordsAt, wordsAt_comap wd f a j]
  | .juxt a b, j => by simp [comap, WordsAt, wordsAt_comap wd f a j, wordsAt_comap wd f b j]
  | .close a i p, j => by simp [comap, WordsAt, wordsAt_comap wd f a j]
  | .scalar c a, j => by simp [comap, WordsAt, wordsAt_comap wd f a j]
  | .ite c a b, j => by
      cases hc : c.run (f.run j) <;>
        simp [comap, WordsAt, hc, wordsAt_comap wd f a j, wordsAt_comap wd f b j]

end PFTree

end SymPlGH.Paper.Section14Record
