module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTr
public import SymPlGH.Even.Direct.Compile.CompileProgramNodeRun
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# The environment of the walk

Lemma 14.37. Besides its
frame, a block of the walk reads: the postfix tokens of the compressed expression and the records of its subterms,
the tuple of variables, the decorated program with its slot data, the tables of the data of its nodes, of its
identities and of its other line keys, the windows of the short port words, and the oracle values at the offsets of
the turn slots and of the inputs of the transports (`WEnv`). The fields are read by projections; the token and the
record at a position, the part of the tuple of variables of a subterm and the oracle values at an offset by the
programs `lTok`, `lRec`, `lYs`, `lYAt`, `lOrT`, `lIrT`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CToken ctokenBits DecoNode decoNodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Env

variable (R) in
/-- The oracle values listed by offset: the offsets and the tokens of the values. -/
abbrev OTab := List ℕ × List (List (Tok R))

variable (R) in
/-- The encoding of the oracle values. -/
abbrev otabBits : BitEncoding (OTab R) := prodBitEncoding (listBitEncoding NB) (listBitEncoding (termBits R))

variable (R) in
/-- The encoding of a record. -/
abbrev arecBits : BitEncoding (ARec R.Perms) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB permsBits))

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

/-- **The environment of the walk**: the tokens, the records and the tuple of variables; the context of the program
with the tables of its other line keys; the windows of its port words; the oracle values of the turn slots and of the
inputs. -/
abbrev WEnv := ((List CToken × List (ARec R.Perms)) × List (Fin d)) ×
  ((RCtx T × List (RestTab T Gl)) × (List WInfo × (OTab R × OTab R)))

/-- The encoding of the environment. -/
abbrev wenvBits : BitEncoding (WEnv T Gl d) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding (arecBits R)))
      (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding (prodBitEncoding (rctxBits T LB) (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
      (prodBitEncoding wIsB (prodBitEncoding (otabBits R) (otabBits R))))

/-- The input of a block: the environment and the frame. -/
abbrev LIn := WEnv T Gl d × WFr R

/-- The encoding of the input of a block. -/
abbrev linBits : BitEncoding (LIn T Gl d) := prodBitEncoding (wenvBits T LB Gl d) (wfrBits R)

end Env

section Fields

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

local notation "X" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The tokens. -/
def lToks : Program I (List CToken) X (listBitEncoding ctokenBits) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))
/-- The records. -/
def lRecs : Program I (List (ARec R.Perms)) X (listBitEncoding (arecBits R)) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))
/-- The tuple of variables. -/
def lY : Program I (List (Fin d)) X (listBitEncoding (finBitEncoding d)) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The context of the program with the tables of its other line keys. -/
def lRC : Program I (RCtx T × List (RestTab T Gl)) X
    (prodBitEncoding (rctxBits T LB) (listBitEncoding (tabBits T LB (restKeyCard R Gl.length)))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
/-- The context as the input of a cell of the pass of the other line keys (at the empty node). -/
def lRI : Program I (RIn T Gl) X (rinBits T LB Gl) :=
  (lRC T LB Gl d).fanout (constant _ decoNodeBits DecoNode.empty)
/-- The decorated program with the lengths and values. -/
def lC : Program I (DCtx R) X (dctxBits R) := (xC T LB Gl).comp (lRI T LB Gl d)
/-- The slot data. -/
def lSl : Program I (List (NodeSlots R)) X (listBitEncoding nodeSlotsBits) := (xSl T LB Gl).comp (lRI T LB Gl d)
/-- The tables of the identities. -/
def lId : Program I (List (IdTab T)) X (listBitEncoding (tabBits T LB (idKeyCard R))) :=
  (xId T LB Gl).comp (lRI T LB Gl d)
/-- The tables of the other line keys. -/
def lRt : Program I (List (RestTab T Gl)) X (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))) :=
  (xRt T LB Gl).comp (lRI T LB Gl d)
/-- The windows of the port words. -/
def lWins : Program I (List WInfo) X wIsB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
/-- The oracle values of the turn slots. -/
def lOr : Program I (OTab R) X (otabBits R) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))
/-- The oracle values of the inputs. -/
def lIr : Program I (OTab R) X (otabBits R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))
/-- The token of the frame. -/
def lProgram : Program I ℕ X NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
/-- The variable offset of the frame. -/
def lYv : Program I ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
/-- The turn offset of the frame. -/
def lOff : Program I ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectSecond _ _))))
/-- The twist of the frame. -/
def lH : Program I R.Perms X permsBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (projectSecond _ _)))))
/-- The term of the frame. -/
def lSig : Program I (List (Tok R)) X (termBits R) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (projectSecond _ _)))))

/-- The program of the tokens of the environment returns them. -/
@[simp] theorem lToks_run (x : I) : (lToks T LB Gl d).run x = x.1.1.1.1 := rfl
/-- The program of the records of the environment returns them. -/
@[simp] theorem lRecs_run (x : I) : (lRecs T LB Gl d).run x = x.1.1.1.2 := rfl
/-- The program of the tuple of the environment returns it. -/
@[simp] theorem lY_run (x : I) : (lY T LB Gl d).run x = x.1.1.2 := rfl
/-- The program of the cell context of the environment returns it. -/
@[simp] theorem lRC_run (x : I) : (lRC T LB Gl d).run x = x.1.2.1 := rfl
/-- The program of the cell input returns the cell context with the empty node. -/
@[simp] theorem lRI_run (x : I) : (lRI T LB Gl d).run x = (x.1.2.1, DecoNode.empty) := rfl
/-- The program of the decorated program context returns it. -/
@[simp] theorem lC_run (x : I) : (lC T LB Gl d).run x = x.1.2.1.1.1 := rfl
/-- The program of the node slots returns them. -/
@[simp] theorem lSl_run (x : I) : (lSl T LB Gl d).run x = x.1.2.1.1.2.1 := rfl
/-- The program of the identity tables returns them. -/
@[simp] theorem lId_run (x : I) : (lId T LB Gl d).run x = x.1.2.1.1.2.2.2 := rfl
/-- The program of the tables of the other line keys returns them. -/
@[simp] theorem lRt_run (x : I) : (lRt T LB Gl d).run x = x.1.2.1.2 := rfl
/-- The program of the windows returns them. -/
@[simp] theorem lWins_run (x : I) : (lWins T LB Gl d).run x = x.1.2.2.1 := rfl
/-- The program of the output terms returns them. -/
@[simp] theorem lOr_run (x : I) : (lOr T LB Gl d).run x = x.1.2.2.2.1 := rfl
/-- The program of the island terms returns them. -/
@[simp] theorem lIr_run (x : I) : (lIr T LB Gl d).run x = x.1.2.2.2.2 := rfl
/-- The program of the token of the frame returns it. -/
@[simp] theorem lProgram_run (x : I) : (lProgram T LB Gl d).run x = x.2.2.1 := rfl
/-- The program of the variable offset of the frame returns it. -/
@[simp] theorem lYv_run (x : I) : (lYv T LB Gl d).run x = x.2.2.2.1 := rfl
/-- The program of the oracle offset of the frame returns it. -/
@[simp] theorem lOff_run (x : I) : (lOff T LB Gl d).run x = x.2.2.2.2.1 := rfl
/-- The program of the twist of the frame returns it. -/
@[simp] theorem lH_run (x : I) : (lH T LB Gl d).run x = x.2.2.2.2.2.1 := rfl
/-- The program of the selected word of the frame returns it. -/
@[simp] theorem lSig_run (x : I) : (lSig T LB Gl d).run x = x.2.2.2.2.2.2 := rfl

/-! ### Reads at positions and offsets -/

/-- The token at a position. -/
def lTok (p : Program I ℕ X NB) : Program I CToken X ctokenBits :=
  getDP p (lToks T LB Gl d) (10, 0, (0, false), (0, false))

/-- The tag of a token. -/
def tTag (t : Program I CToken X ctokenBits) : Program I ℕ X NB := (projectFirst _ _).comp t
/-- The number of a token. -/
def tNum (t : Program I CToken X ctokenBits) : Program I ℕ X NB := (projectFirst _ _).comp ((projectSecond _ _).comp t)
/-- The first port of a token. -/
def tS (t : Program I CToken X ctokenBits) : Program I (ℕ × Bool) X (prodBitEncoding NB BB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
/-- The second port of a token. -/
def tT (t : Program I CToken X ctokenBits) : Program I (ℕ × Bool) X (prodBitEncoding NB BB) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))

/-- The record at a position. -/
def lRec (p : Program I ℕ X NB) : Program I (ARec R.Perms) X (arecBits R) :=
  getDP p (lRecs T LB Gl d) (0, 0, 0, 1)

/-- The first token of a record. -/
def rStart (r : Program I (ARec R.Perms) X (arecBits R)) : Program I ℕ X NB := (projectFirst _ _).comp r
/-- The number of variables of a record. -/
def rNV (r : Program I (ARec R.Perms) X (arecBits R)) : Program I ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp r)
/-- The input length of a record. -/
def rIL (r : Program I (ARec R.Perms) X (arecBits R)) : Program I ℕ X NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r))

/-- The part of the tuple of variables from a variable offset, of a length. -/
def lYs (v n : Program I ℕ X NB) : Program I (List (Fin d)) X (listBitEncoding (finBitEncoding d)) :=
  (takeFramedList _).comp (n.fanout ((dropVariableFramedList _).comp (v.fanout (lY T LB Gl d))))

/-- The variable at an offset. -/
def lYAt (v : Program I ℕ X NB) : Program I (Option (Fin d)) X (optionBitEncoding (finBitEncoding d)) :=
  (selectOptionalFramedList _).comp (v.fanout (lY T LB Gl d))

/-- The tokens of an oracle value at an offset, the empty word off the list. -/
def otLook (o : Program I (OTab R) X (otabBits R)) (off : Program I ℕ X NB) : Program I (List (Tok R)) X (termBits R) :=
  optCaseE ((firstOptionalValueForKey NB (termBits R)).comp (off.fanout o)) (projectFirst _ _)
    (constant _ (termBits R) [litTok []])

/-- The oracle value of the turn slots at an offset. -/
def lOrT (off : Program I ℕ X NB) : Program I (List (Tok R)) X (termBits R) := otLook T LB Gl d (lOr T LB Gl d) off

/-- The oracle value of the inputs at an offset. -/
def lIrT (off : Program I ℕ X NB) : Program I (List (Tok R)) X (termBits R) := otLook T LB Gl d (lIr T LB Gl d) off

/-- The value of an oracle table at an offset. -/
def otAt (o : OTab R) (off : ℕ) : List (Tok R) := (o.2[o.1.idxOf off]?).getD [litTok []]

/-- The token program returns the token at the computed position. -/
@[simp] theorem lTok_run (p : Program I ℕ X NB) (x : I) :
    (lTok T LB Gl d p).run x = tokAt x.1.1.1.1 (p.run x) := by
  simp [lTok, tokAt]

/-- The tag program returns the tag of the token. -/
@[simp] theorem tTag_run (t : Program I CToken X ctokenBits) (x : I) : (tTag T LB Gl d t).run x = (t.run x).1 := rfl
/-- The number program returns the number of the token. -/
@[simp] theorem tNum_run (t : Program I CToken X ctokenBits) (x : I) : (tNum T LB Gl d t).run x = (t.run x).2.1 :=
  rfl
/-- The program of the third field returns the third field of the token. -/
@[simp] theorem tS_run (t : Program I CToken X ctokenBits) (x : I) : (tS T LB Gl d t).run x = (t.run x).2.2.1 := rfl
/-- The program of the last field returns the last field of the token. -/
@[simp] theorem tT_run (t : Program I CToken X ctokenBits) (x : I) : (tT T LB Gl d t).run x = (t.run x).2.2.2 := rfl

/-- The record program returns the record at the computed position. -/
@[simp] theorem lRec_run (p : Program I ℕ X NB) (x : I) :
    (lRec T LB Gl d p).run x = recAt x.1.1.1.2 (p.run x) := by
  simp [lRec, recAt]

/-- The start program returns the start of the record. -/
@[simp] theorem rStart_run (r : Program I (ARec R.Perms) X (arecBits R)) (x : I) :
    (rStart T LB Gl d r).run x = (r.run x).1 := rfl
/-- The program of the number of variables returns it from the record. -/
@[simp] theorem rNV_run (r : Program I (ARec R.Perms) X (arecBits R)) (x : I) :
    (rNV T LB Gl d r).run x = (r.run x).2.1 := rfl
/-- The program of the input length returns it from the record. -/
@[simp] theorem rIL_run (r : Program I (ARec R.Perms) X (arecBits R)) (x : I) :
    (rIL T LB Gl d r).run x = (r.run x).2.2.1 := rfl

/-- The program of a segment of the tuple returns `n` entries from offset `v`. -/
@[simp] theorem lYs_run (v n : Program I ℕ X NB) (x : I) :
    (lYs T LB Gl d v n).run x = (x.1.1.2.drop (v.run x)).take (n.run x) := by
  simp [lYs]

/-- The program of an entry of the tuple returns the entry at the offset, if any. -/
@[simp] theorem lYAt_run (v : Program I ℕ X NB) (x : I) : (lYAt T LB Gl d v).run x = x.1.1.2[v.run x]? := by
  simp [lYAt, selectOptionalFramedList_run]

/-- The lookup program of an output table returns its entry at the offset. -/
theorem otLook_run (o : Program I (OTab R) X (otabBits R)) (off : Program I ℕ X NB) (x : I) :
    (otLook T LB Gl d o off).run x = otAt (o.run x) (off.run x) := by
  unfold otLook otAt
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run]
  rw [show (firstOptionalValueForKey NB (termBits R)).run (off.run x, o.run x) =
    (o.run x).2[(o.run x).1.idxOf (off.run x)]? from rfl]
  cases (o.run x).2[(o.run x).1.idxOf (off.run x)]? <;> rfl

/-- The lookup program of the output terms returns the term at the offset. -/
@[simp] theorem lOrT_run (off : Program I ℕ X NB) (x : I) :
    (lOrT T LB Gl d off).run x = otAt x.1.2.2.2.1 (off.run x) := by
  rw [lOrT, otLook_run]
  rfl

/-- The lookup program of the island terms returns the term at the offset. -/
@[simp] theorem lIrT_run (off : Program I ℕ X NB) (x : I) :
    (lIrT T LB Gl d off).run x = otAt x.1.2.2.2.2 (off.run x) := by
  rw [lIrT, otLook_run]
  rfl

end Fields

end SymPlGH.Evaluation.Odd.Record.EvenProg
