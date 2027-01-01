module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.TD.TDOracleMixLeafP

/-!
# The word read at the word table of a word subdivision, as a program

See Lemmas 14.36 and 14.37 (every island strip reads the two runs of one node), Theorem 14.1 and Lemma 14.37.

The word table of a word subdivision is read at the node of the second run of its strip value, in the orientation of
that run: the last reference of the typed value, its address untyped (`stripRefsOfToks`, `stripKeyOfToks`). The typed
strip value of the route, a run of the typed copy of a node and then the reference to the typed copy at its key, each
followed by the empty word, gives the node and the orientation of the second run (`stripKeyOfToks_strip`). On the tokens
of a value the key is read by a program (`stripKeyToksProgram`): a filter of the reference tokens, their last one, and the
division of its address by the number of lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (typedAddr typedAddr_div)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)
open SymPlGH.Record.Direct (natDivProgram natDivProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (H : Type) [Group H] [Fintype H]

/-- The addresses and orientations of the references of a term, read off its tokens. -/
def stripRefsOfToks (ts : List (Tok R)) : List (ℕ × Bool) :=
  (ts.filter fun t => t.1 = 1).map fun t => (t.2.2.1, t.2.2.2.2)

/-- **The key of a strip value read off its tokens**: the address of its last reference, untyped, with the orientation
of that reference. -/
def stripKeyOfToks (ts : List (Tok R)) : ℕ × Bool :=
  ((((stripRefsOfToks ts).getD ((stripRefsOfToks ts).length - 1) (0, false)).1 - 1) / Fintype.card H,
    ((stripRefsOfToks ts).getD ((stripRefsOfToks ts).length - 1) (0, false)).2)

/-- The address and the orientation of a token, as a program. -/
def stripRefTokProgram : Program (Tok R) (ℕ × Bool) (tokBits R) (prodBitEncoding NB BB) :=
  ((projectFirst NB _).comp ((projectSecond selWordBits _).comp (projectSecond NB _))).fanout
    ((projectSecond permsBits BB).comp ((projectSecond NB _).comp ((projectSecond selWordBits _).comp
      (projectSecond NB _))))

/-- Whether a token is a reference, as a program. -/
def stripIsRefProgram : Program (Tok R) Bool (tokBits R) BB := isNatProgram (projectFirst NB _) 1

/-- The addresses and orientations of the references of a term, as a program on its tokens. -/
def stripRefsTP : Program (List (Tok R)) (List (ℕ × Bool)) (termBits R) (listBitEncoding (prodBitEncoding NB BB)) :=
  (mapFramedList (stripRefTokProgram (R := R))).comp (filterFramedList (stripIsRefProgram (R := R)))

/-- Running the program `stripRefsTP (R := R)` on `ts` returns `stripRefsOfToks ts`. -/
@[simp] theorem stripRefsTP_run (ts : List (Tok R)) : (stripRefsTP (R := R)).run ts = stripRefsOfToks ts := by
  unfold stripRefsTP
  erw [SymPlGH.Complexity.Structured.Program.comp_run, mapFramedList_run, filterFramedList_run]
  unfold stripRefsOfToks
  congr 1

variable {I : Type} {eI : BitEncoding I}

/-- The addresses and orientations of the references of a term, as a program. -/
def stripRefsProgram (ts : Program I (List (Tok R)) eI (termBits R)) :
    Program I (List (ℕ × Bool)) eI (listBitEncoding (prodBitEncoding NB BB)) :=
  (stripRefsTP (R := R)).comp ts

/-- Running the program `stripRefsProgram ts` on `x` returns `stripRefsOfToks (ts.run x)`. -/
@[simp] theorem stripRefsProgram_run (ts : Program I (List (Tok R)) eI (termBits R)) (x : I) :
    (stripRefsProgram ts).run x = stripRefsOfToks (ts.run x) := by
  simp [stripRefsProgram, stripRefsTP_run]

/-- The key of a strip value read off its tokens, as a program. -/
def stripKeyToksProgram (ts : Program I (List (Tok R)) eI (termBits R)) : Program I (ℕ × Bool) eI (prodBitEncoding NB BB) :=
  (natDivProgram (subP ((projectFirst _ _).comp (getDP (subP (lengthProgram (stripRefsProgram ts)) (constant _ NB 1)) (stripRefsProgram ts)
    (0, false))) (constant _ NB 1)) (Fintype.card H)).fanout
      ((projectSecond _ _).comp (getDP (subP (lengthProgram (stripRefsProgram ts)) (constant _ NB 1)) (stripRefsProgram ts) (0, false)))

omit [Group H] in
/-- Running the program `stripKeyToksProgram H ts` on `x` returns `stripKeyOfToks H (ts.run x)`. -/
@[simp] theorem stripKeyToksProgram_run (ts : Program I (List (Tok R)) eI (termBits R)) (x : I) :
    (stripKeyToksProgram H ts).run x = stripKeyOfToks H (ts.run x) := by
  simp [stripKeyToksProgram, stripKeyOfToks, natDivProgram_run, subP_run, getDP_run, lengthProgram_run, stripRefsProgram_run]

end SymPlGH.Evaluation.Odd.Record.EvenProg
