module

public import SymPlGH.Paper.Section14RecordPlusEvalWords
public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# The evaluation expression of `D⁺` (Section 14.10)

The entry of the table of `D⁺` is evaluated on a second expression of the closed record, with the same word program
followed by the words of the island cores (`Record.evalProgram`). It is the expansion `D⁺` (`Record.plusWith`) but at
two kinds of nodes:

* a detached tree is the island core of its tree of the strand of its side (`islandCore`), at the ports of its words
  written after the words of the earlier island cores, after the legs of the inclusion on the bank wire, beside the
  identity of the empty word (`evalIsland`);
* a fixed tensor is its coupon read at all its outputs by one reader layer, with the legs of its source
  (`evalFixed`): an occurrence read at its output.

The tree of a detached tree (`gt`), the port of a letter (`leafP`), the bank port of a detached tree (`bankP`), the
labels of the island cores of a side (`labs`) and the decoder coupons of the listed readouts (`decs`) are data of the
evaluation (`EvalData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The data of the evaluation of `D⁺`**: the tree of the strand of a detached tree on a side with its strings by
reference, the port of a letter, the port of the bank wire of a detached tree, the labels of the closure (at the bank
wire), the unit, the split, the strips and the leaves of the island cores of a side, the decoder coupons of the
listed readouts of a side, and the label and the string of a listed readout of a side by its number. -/
structure EvalData where
  gt : Bool → RTree → WordProgram → GPTree
  leafP : WordProgram → Letter → ℕ × Bool
  bankP : WordProgram → ℕ → ℕ × Bool
  labCl : Bool → ℕ → ℕ
  labCu : Bool → ℕ
  labDp : Bool → ℕ
  labSl : Bool → ℕ
  labDl : Bool → ℕ
  decs : Bool → ℕ → Option (Fin P.R.signature.coupons)
  decL : Bool → ℕ → ℕ
  decZ : Bool → ℕ → Word

variable (Ev : EvalData (P := P)) (K : RecordKit)

/-- The side and the tree of the strand of a detached node, at its bank wire. -/
def evalDetached (ws : WordProgram) (t : RTree) (w : ℕ) : Option (Bool × ℕ × GPTree) :=
  match (K.detached t ws w).src with
  | [m] => some (Cat.side m, m.1, Ev.gt (Cat.side m) t ws)
  | _ => none

/-- **The words of the island cores of a list of nodes**, written after a program: the port lists of the island core
of every detached node, in order. -/
def evalWords (ws : WordProgram) : WordProgram → List ENode → WordProgram
  | acc, [] => acc
  | acc, e :: rest =>
      match e with
      | .detached t w =>
          match evalDetached Cat Ev K ws t w with
          | some (s, _, g) => evalWords ws (acc ++ crossNodesSeq id acc.length
              (islandPortLists (Ev.leafP ws) (Cat.colourLetter s false) (Ev.decZ s) g)) rest
          | none => evalWords ws acc rest
      | _ => evalWords ws acc rest

/-- **The word program of the evaluation of a record**: the program of `D⁺`, then the words of the island cores. -/
def Record.evalProgram (r : Record) : WordProgram :=
  evalWords Cat Ev K r.program (Cat.plusProgram r.program) r.exprs

/-- The length of the program before the words of the island core of the node `i`. -/
def evalBase (r : Record) (i : ℕ) : ℕ :=
  (evalWords Cat Ev K r.program (Cat.plusProgram r.program) (r.exprs.take i)).length

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The string of the bank wire of a detached node: the string of the letter of its one source. -/
def evalBankWord (ws : WordProgram) (t : RTree) (w : ℕ) : Word :=
  match (K.detached t ws w).src with
  | [m] => Cat.wl m
  | _ => []

/-- **The island core of a detached node** `i` of a record: the island core of its tree at the ports of its words,
after the legs of the inclusion of `D⁺` on the bank wire (the bank-start reader), beside the identity of the empty
word. -/
def evalIsland (r : Record) (i : ℕ) (t : RTree) (w : ℕ) : Option (CExpr P.R.signature) :=
  (evalDetached Cat Ev K r.program t w).bind fun sg =>
    (islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
      (Ev.bankP r.program sg.2.1)
      (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1))).map fun c =>
      .tensor (.identity (Cat.emptyAddr r.program, false))
        (.comp (Cat.readsAt r.program (leg i 0) 0 (evalBankWord Cat K r.program t w)) c)

/-- **A fixed tensor read at its outputs**: the legs of its source, its coupon, and one reader layer on its target. -/
def evalFixed (ws : WordProgram) (i t : ℕ) (s g : List ℕ) : Option (CExpr P.R.signature) :=
  (Cat.fixed t (legWord ws s) (legWord ws g)).map fun k =>
    .comp (Cat.readsAt ws (leg i 0) 0 (Cat.flatW (legWord ws s)))
      (.comp (.occ k) (.select ((Cat.flatW (legWord ws g)).map P.X.letterOf)))

/-- **The evaluation of one node**: the island core of a detached tree, a fixed tensor read at its outputs, and the
expansion `D⁺` of every other node. -/
def evalNode (r : Record) (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (i : ℕ) : ENode → Option (CExpr P.R.signature)
  | .detached t w => evalIsland Cat Ev K leg r i t w
  | .fixed t s g => evalFixed Cat leg r.program i t s g
  | .fixedMap t s g => evalFixed Cat leg r.program i t s g
  | e => Cat.nodePlus r.program leg K legs env i e

/-- The evaluations of all nodes of an expression list, written after those of an earlier prefix. -/
def evalFrom (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ℕ → List (Option (CExpr P.R.signature)) → List ENode → List (Option (CExpr P.R.signature))
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      evalFrom r legs (i + 1) (acc ++ [evalNode Cat Ev K leg r legs (fun j => acc.getD j none) i e]) rest

/-- **The evaluation expression of a record**: the evaluation program and the evaluation of the content of its root;
the identity of the empty string where a node has no evaluation. -/
def Record.evalWithG (r : Record) : WordProgram × CExpr P.R.signature :=
  (Record.evalProgram Cat Ev K r,
    ((evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD
      (.identity (Cat.emptyAddr r.program, false)))

/-- **The evaluation expression of `D⁺`** with readers at the legs that `starts` names, and the selection of the label
at the outputs read forwards of the fixed tensors and the listed readouts, as in `Record.plusWith`. -/
def Record.evalWith (starts : ℕ → ℕ → ℕ → Bool) (r : Record) : WordProgram × CExpr P.R.signature :=
  Record.evalWithG Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r

end SymPlGH.Paper.Section14Record
