module

public import SymPlGH.Even.Direct.Cut.CutBuildBits
public import SymPlGH.Even.Direct.Cut.CutShared
public import SymPlGH.Even.Direct.FnProgramBits
public import SymPlGH.Even.Direct.RReduceProgram

/-!
# The normal forms of the functions and the terms of the reads as programs

See Lemma 14.34. A composite of the functions of operation 2 toggles the letter when flagged and
multiplies the member on the
left by one group word, or is a constant decorated letter; every group instruction is written once, a product pointing
to the two earlier instructions.

* The encodings of the data read off the cut graph: the codes of its transitions (`cutCodeBits`), the normal forms
  (`cutNFBits`), the segments read at a key (`readSegBits`), the members read at coordinates by their postfix tokens
  (`MemberAt.tokens`, `MemberAt.parse`, `memberAtBits`) and the whole data (`cutReadsBits`).
* `nfStepProgram`, `compileFnsProgram`: the normal forms of the function program (`compileFns`) by one threaded fold
  over its nodes; a node adds one normal form and at most one node per token of its term, so every prefix state is
  quadratic in the input (`nfStep_prefixBound`).
* `compileTermsProgram`: the group words of the terms of the runs (`compileTerms`) by one threaded fold.
* `dedupLastProgram`: the distinct entries of a list, the last occurrences kept (`List.dedup`), by a fold over the
  reversed list; `runKeysProgram`, `runTermsProgram`: the distinct slices and terms of the runs read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run LNB fnNodeBits fnNodeCode fNCB fnNodeBits_size
  lt_two_pow_of_size size_le_of_lt_two_pow listBitEncoding_size_eq_sum xorP xorProgram_run)
open SymPlGH.Record.Direct.AccProg (fstP sndP fstP_run sndP_run gWB gWCB gwNodeProgram
  gwNodeProgram_run GwLT gwBits_size_le gwLT_of_size getD_lt_of_forall compileAccProgram compileAccProgram_run
  compileAcc_lt two_mul_le_two_pow)
open SymPlGH.Evaluation.Odd.Record.EvenProg (gwBits gwCode getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram
  singleProgram_run consP consP_run slotBits)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Encodings -/

/-- The code of a transition of the cut graph: a tag, the toggle, the group term, the letter and the start. -/
def cutCodeCode : CutCode → ℕ × Bool × AccTerm × Letter × (ℕ × ℕ)
  | .act t w => (0, t, w, (0, false), (0, 0))
  | .const a st => (1, false, .one, a, st)

/-- The transition of a code. -/
def cutCodeOfCode : ℕ × Bool × AccTerm × Letter × (ℕ × ℕ) → Option CutCode
  | (0, t, w, _, _) => some (.act t w)
  | (1, _, _, a, st) => some (.const a st)
  | _ => none

/-- The encoding of the code of a transition. -/
abbrev CCB : BitEncoding (ℕ × Bool × AccTerm × Letter × (ℕ × ℕ)) :=
  prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding accTermBits (prodBitEncoding (prodBitEncoding NB BB)
    (prodBitEncoding NB NB))))

/-- **The encoding of the transitions of the cut graph.** -/
def cutCodeBits : BitEncoding CutCode :=
  EvenProg.BitEncoding.ofPartialInverse CCB cutCodeCode cutCodeOfCode (by intro c; cases c <;> rfl)

/-- The code of a normal form: a tag, the toggle, the address of the group word, the letter and the start. -/
def cutNFCode : CutNF → ℕ × Bool × ℕ × Letter × (ℕ × ℕ)
  | .act t g => (0, t, g, (0, false), (0, 0))
  | .cst a st g => (1, false, g, a, st)

/-- The normal form of a code. -/
def cutNFOfCode : ℕ × Bool × ℕ × Letter × (ℕ × ℕ) → Option CutNF
  | (0, t, g, _, _) => some (.act t g)
  | (1, _, g, a, st) => some (.cst a st g)
  | _ => none

/-- The encoding of the code of a normal form. -/
abbrev nFCB : BitEncoding (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) :=
  prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB BB)
    (prodBitEncoding NB NB))))

/-- **The encoding of the normal forms.** -/
def cutNFBits : BitEncoding CutNF :=
  EvenProg.BitEncoding.ofPartialInverse nFCB cutNFCode cutNFOfCode (by intro c; cases c <;> rfl)

/-- The code of a segment: the selected letter of a literal, and the first coordinate, the length, the two flags and
the term of a run. -/
def readSegCode : ReadSeg R → Option (Σ a : Fin R.letters, Fin (R.readerCount a)) × ℕ × ℕ × Bool × Bool × AccTerm
  | .lit s => (some s, 0, 0, false, false, .one)
  | .run st len rev dual g => (none, st, len, rev, dual, g)

/-- The segment of a code. -/
def readSegOfCode : Option (Σ a : Fin R.letters, Fin (R.readerCount a)) × ℕ × ℕ × Bool × Bool × AccTerm →
    Option (ReadSeg R)
  | (some s, _, _, _, _, _) => some (.lit s)
  | (none, st, len, rev, dual, g) => some (.run st len rev dual g)

/-- The encoding of the code of a segment. -/
abbrev rSCB (R : RecordDatum L) :
    BitEncoding (Option (Σ a : Fin R.letters, Fin (R.readerCount a)) × ℕ × ℕ × Bool × Bool × AccTerm) :=
  prodBitEncoding (optionBitEncoding (slotBits (R := R))) (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding BB (prodBitEncoding BB accTermBits))))

/-- **The encoding of the segments read at a key.** -/
def readSegBits (R : RecordDatum L) : BitEncoding (ReadSeg R) :=
  EvenProg.BitEncoding.ofPartialInverse (rSCB R) readSegCode readSegOfCode (by intro c; cases c <;> rfl)

namespace MemberAt

/-- **The postfix tokens of a member read at coordinates**: a coordinate with its term (tag `0`), or the ratio of the
three members before it (tag `1`). -/
def tokens : MemberAt → List (ℕ × ℕ × AccTerm)
  | coord x g => [(0, x, g)]
  | ratio t a b => tokens t ++ tokens a ++ tokens b ++ [(1, 0, .one)]

/-- One step of the stack parser of tokens. -/
def parseStep (stack : List MemberAt) : ℕ × ℕ × AccTerm → Option (List MemberAt)
  | (0, x, g) => some (coord x g :: stack)
  | (1, _, _) =>
      match stack with
      | b :: a :: t :: st => some (ratio t a b :: st)
      | _ => none
  | _ => none

/-- Parsing the tokens of a member pushes it on the stack. -/
theorem parse_tokens_append (m : MemberAt) (rest : List (ℕ × ℕ × AccTerm)) (stack : List MemberAt) :
    (m.tokens ++ rest).foldlM parseStep stack = rest.foldlM parseStep (m :: stack) := by
  induction m generalizing rest stack with
  | coord x g => simp [tokens, parseStep]
  | ratio t a b iht iha ihb =>
      rw [tokens, List.append_assoc, List.append_assoc, List.append_assoc, iht, iha, ihb]
      simp [parseStep]

/-- **Parse a token list**: exactly one member must remain. -/
def parse (ts : List (ℕ × ℕ × AccTerm)) : Option MemberAt :=
  (ts.foldlM parseStep []).bind fun
    | [m] => some m
    | _ => none

/-- Parsing the tokens of a member gives it back. -/
theorem parse_tokens (m : MemberAt) : parse m.tokens = some m := by
  have run := parse_tokens_append m [] []
  rw [List.append_nil] at run
  rw [parse, run]
  rfl

end MemberAt

/-- The encoding of a token of a member. -/
abbrev memTokBits : BitEncoding (ℕ × ℕ × AccTerm) := prodBitEncoding NB (prodBitEncoding NB accTermBits)

/-- **The encoding of the members read at coordinates**: the framed list of their postfix tokens. -/
def memberAtBits : BitEncoding MemberAt where
  encode m := (listBitEncoding memTokBits).encode m.tokens
  decode bits := ((listBitEncoding memTokBits).decode bits).bind MemberAt.parse
  decode_encode m := by
    rw [(listBitEncoding memTokBits).decode_encode]
    exact MemberAt.parse_tokens m

/-- The fields of the data of the positions with sharing, as a tuple. -/
abbrev CutReadsTuple (R : RecordDatum L) :=
  List (FnNode CutCode) × WProg × ℕ × List (ℕ × List (ReadSeg R)) × List (ℕ × ReadSeg R) ×
    List (MemberAt × (ℕ × ℕ × Bool) × ℕ)

namespace CutReads

/-- The fields as a tuple. -/
def toTuple (c : CutReads R) : CutReadsTuple R := (c.fp, c.wp, c.root, c.keys, c.inputs, c.carried)

/-- The data of a tuple. -/
def ofTuple (t : CutReadsTuple R) : CutReads R := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

end CutReads

/-- The encoding of a carried position read at coordinates. -/
abbrev carriedReadBits : BitEncoding (MemberAt × (ℕ × ℕ × Bool) × ℕ) :=
  prodBitEncoding memberAtBits (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) NB)

/-- The encoding of the tuple of the fields. -/
abbrev cutReadsTupleBits (R : RecordDatum L) : BitEncoding (CutReadsTuple R) :=
  prodBitEncoding (listBitEncoding (fnNodeBits cutCodeBits)) (prodBitEncoding wProgBits (prodBitEncoding NB
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (listBitEncoding (readSegBits R))))
      (prodBitEncoding (listBitEncoding (prodBitEncoding NB (readSegBits R))) (listBitEncoding carriedReadBits)))))

/-- **The encoding of the data of the positions with sharing**: the function program, the value word, its root, the
segments at the keys and at the inputs, and the carried positions read at coordinates. -/
def cutReadsBits (R : RecordDatum L) : BitEncoding (CutReads R) :=
  EvenProg.BitEncoding.ofPartialInverse (cutReadsTupleBits R) CutReads.toTuple (fun t => some (CutReads.ofTuple t))
    (fun _ => rfl)

/-- **The fields of the data** (the same bits). -/
def cutReadsTupleProgram : Program (CutReads R) (CutReadsTuple R) (cutReadsBits R) (cutReadsTupleBits R) :=
  Structured.Program.ofEncodedWord (cutReadsTupleBits R) (encodeAsBits (cutReadsBits R)) CutReads.toTuple
    fun _ => rfl

/-- Running the program `cutReadsTupleProgram` on `c` returns `c.toTuple`. -/
@[simp] theorem cutReadsTupleProgram_run (c : CutReads R) : cutReadsTupleProgram.run c = c.toTuple := rfl

/-! ## Reading codes and writing normal forms -/

/-- The encoding of the nodes of the function program. -/
abbrev fNB : BitEncoding (FnNode CutCode) := fnNodeBits cutCodeBits
/-- The encoding of the normal forms with their group words. -/
abbrev nFSB : BitEncoding (List GroupWordNode × List CutNF) := prodBitEncoding gWB (listBitEncoding cutNFBits)
/-- The encoding of the input of one node of the normal forms. -/
abbrev nFIB : BitEncoding ((List GroupWordNode × List CutNF) × FnNode CutCode) := prodBitEncoding nFSB fNB

/-- The code of a node of the function program (the same bits). -/
def fnCodeProgram : Program (FnNode CutCode) (Option CutCode × ℕ × ℕ) fNB (fNCB cutCodeBits) :=
  Structured.Program.ofEncodedWord (fNCB cutCodeBits) (encodeAsBits fNB) fnNodeCode fun _ => rfl

/-- Running the program `fnCodeProgram` on `n` returns `fnNodeCode n`. -/
@[simp] theorem fnCodeProgram_run (n : FnNode CutCode) : fnCodeProgram.run n = fnNodeCode n := rfl

/-- The code of a transition (the same bits). -/
def cutCodeCodeProgram : Program CutCode (ℕ × Bool × AccTerm × Letter × (ℕ × ℕ)) cutCodeBits CCB :=
  Structured.Program.ofEncodedWord CCB (encodeAsBits cutCodeBits) cutCodeCode fun _ => rfl

/-- Running the program `cutCodeCodeProgram` on `c` returns `cutCodeCode c`. -/
@[simp] theorem cutCodeCodeProgram_run (c : CutCode) : cutCodeCodeProgram.run c = cutCodeCode c := rfl

/-- The code of a normal form (the same bits). -/
def cutNFCodeProgram : Program CutNF (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) cutNFBits nFCB :=
  Structured.Program.ofEncodedWord nFCB (encodeAsBits cutNFBits) cutNFCode fun _ => rfl

/-- Running the program `cutNFCodeProgram` on `f` returns `cutNFCode f`. -/
@[simp] theorem cutNFCodeProgram_run (f : CutNF) : cutNFCodeProgram.run f = cutNFCode f := rfl

/-- **A normal form from its code**, the code computed by a program. -/
def cutNFProgram {I : Type} {eI : BitEncoding I} (code : Program I (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) eI nFCB)
    (f : I → CutNF) (h : ∀ i, code.run i = cutNFCode (f i)) : Program I CutNF eI cutNFBits :=
  Structured.Program.ofEncodedWord cutNFBits ((encodeAsBits nFCB).comp code) f fun i => by
    simp only [Program.comp_run, encodeAsBits_run, h]
    rfl

/-- Under `h`, running the program `cutNFProgram code f h` on `i` returns `f i`. -/
@[simp] theorem cutNFProgram_run {I : Type} {eI : BitEncoding I}
    (code : Program I (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) eI nFCB) (f : I → CutNF)
    (h : ∀ i, code.run i = cutNFCode (f i)) (i : I) : (cutNFProgram code f h).run i = f i := rfl

/-- The word field of the normal form code is the word of the normal form. -/
theorem cutNFCode_word (f : CutNF) : (cutNFCode f).2.2.1 = f.word := by
  cases f <;> rfl

/-! ## One node of the normal forms -/

/-- The normal form read off the list at an absent address: the identity. -/
abbrev nfDefault : CutNF := .act false 0

/-- The group words after a composite of two normal forms (the second applied first). -/
def compWords (P : List GroupWordNode) (X Y : CutNF) : List GroupWordNode :=
  match X with
  | .act _ g₁ => P ++ [.mul g₁ Y.word]
  | .cst _ _ _ => P

/-- The normal form of a composite of two normal forms (the second applied first), its group word at `n`. -/
def compNew (n : ℕ) (X Y : CutNF) : CutNF :=
  match X, Y with
  | .act t₁ _, .act t₂ _ => .act (t₁ ^^ t₂) n
  | .act t₁ _, .cst a' s' _ => .cst (if t₁ then dualLetter a' else a') s' n
  | .cst a' s' g, _ => .cst a' s' g

/-- **The group words after one node of the function program.** -/
def nfWords (st : List GroupWordNode × List CutNF) : FnNode CutCode → List GroupWordNode
  | .base (.act _ w) => (compileAcc w st.1).1
  | .base (.const _ _) => st.1
  | .comp a c => compWords st.1 (st.2.getD a nfDefault) (st.2.getD c nfDefault)

/-- **The normal form of one node of the function program.** -/
def nfNew (st : List GroupWordNode × List CutNF) : FnNode CutCode → CutNF
  | .base (.act t w) => .act t (compileAcc w st.1).2
  | .base (.const a s) => .cst a s 0
  | .comp a c => compNew st.1.length (st.2.getD a nfDefault) (st.2.getD c nfDefault)

/-- One node of the normal forms writes its group words and one normal form. -/
theorem nfStep_eq (st : List GroupWordNode × List CutNF) (n : FnNode CutCode) :
    nfStep st n = (nfWords st n, st.2 ++ [nfNew st n]) := by
  rcases n with (⟨t, w⟩ | ⟨a, s⟩) | ⟨a, c⟩
  · rfl
  · rfl
  · simp only [nfStep, nfWords, nfNew]
    generalize st.2.getD a nfDefault = X
    generalize st.2.getD c nfDefault = Y
    cases X <;> cases Y <;> rfl

/-- The composite words are appended only when the first normal form is a word. -/
theorem compWords_eq (P : List GroupWordNode) (X Y : CutNF) :
    (if decide ((cutNFCode X).1 = 0) = true then P ++ [GroupWordNode.mul X.word Y.word] else P) =
      compWords P X Y := by
  cases X <;> simp [cutNFCode, compWords, CutNF.word]

/-- The code of a composite normal form, in closed form. -/
theorem compNew_code (n : ℕ) (X Y : CutNF) :
    (if decide ((cutNFCode X).1 = 0) = true then
      (if decide ((cutNFCode Y).1 = 0) = true then (0, (cutNFCode X).2.1 ^^ (cutNFCode Y).2.1, n, ((0, false), (0, 0)))
        else (1, false, n, ((cutNFCode Y).2.2.2.1.1, (cutNFCode X).2.1 ^^ (cutNFCode Y).2.2.2.1.2),
          (cutNFCode Y).2.2.2.2))
      else cutNFCode X) = cutNFCode (compNew n X Y) := by
  rcases X with ⟨t₁, g₁⟩ | ⟨a₁, s₁, g₁⟩ <;> rcases Y with ⟨t₂, g₂⟩ | ⟨a₂, s₂, g₂⟩
  · simp [cutNFCode, compNew]
  · cases t₁ <;> simp [cutNFCode, compNew, dualLetter]
  · simp [cutNFCode, compNew]
  · simp [cutNFCode, compNew]

section NFPrograms

/-- The group words of the state. -/
def nfProgram : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (List GroupWordNode) nFIB gWB :=
  fstP (projectFirst nFSB fNB)
/-- The normal forms of the state. -/
def nfL : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (List CutNF) nFIB
    (listBitEncoding cutNFBits) :=
  sndP (projectFirst nFSB fNB)
/-- The code of the node. -/
def nfE : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (Option CutCode × ℕ × ℕ) nFIB
    (fNCB cutCodeBits) :=
  fnCodeProgram.comp (projectSecond nFSB fNB)
/-- The node is a base code. -/
def nfIsBase : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) Bool nFIB BB :=
  (optionIsSome cutCodeBits).comp (fstP nfE)
/-- The code of the base code of the node. -/
def nfCC : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (ℕ × Bool × AccTerm × Letter × (ℕ × ℕ))
    nFIB CCB :=
  cutCodeCodeProgram.comp ((optionGetD cutCodeBits (.const (0, false) (0, 0))).comp (fstP nfE))
/-- The normal form at the first address of a composite. -/
def nfX : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) CutNF nFIB cutNFBits :=
  getDP (fstP (sndP nfE)) nfL nfDefault
/-- The normal form at the second address of a composite. -/
def nfY : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) CutNF nFIB cutNFBits :=
  getDP (sndP (sndP nfE)) nfL nfDefault
/-- The code of the normal form at the first address. -/
def nfXC : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) nFIB
    nFCB :=
  cutNFCodeProgram.comp nfX
/-- The code of the normal form at the second address. -/
def nfYC : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) nFIB
    nFCB :=
  cutNFCodeProgram.comp nfY
/-- The term of a base code compiled after the group words. -/
def nfAcc : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (List GroupWordNode × ℕ) nFIB
    (prodBitEncoding gWB NB) :=
  compileAccProgram.comp (nfProgram.fanout (fstP (sndP (sndP nfCC))))

/-- Running the program `nfProgram` on `x` returns `x.1.1`. -/
@[simp] theorem nfProgram_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) : nfProgram.run x = x.1.1 := rfl
/-- Running the program `nfL` on `x` returns `x.1.2`. -/
@[simp] theorem nfL_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) : nfL.run x = x.1.2 := rfl
/-- Running the program `nfE` on `x` returns `fnNodeCode x.2`. -/
@[simp] theorem nfE_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) : nfE.run x = fnNodeCode x.2 := rfl
/-- Running the program `nfIsBase` on `x` returns `(fnNodeCode x.2).1.isSome`. -/
@[simp] theorem nfIsBase_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfIsBase.run x = (fnNodeCode x.2).1.isSome := rfl
/-- Running the program `nfCC` on `x` returns `cutCodeCode ((fnNodeCode x.2).1.getD (.const (0,
false) (0, 0)))`. -/
@[simp] theorem nfCC_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfCC.run x = cutCodeCode ((fnNodeCode x.2).1.getD (.const (0, false) (0, 0))) := by
  simp [nfCC, optionGetD_run]
/-- Running the program `nfX` on `x` returns `x.1.2.getD (fnNodeCode x.2).2.1 nfDefault`. -/
@[simp] theorem nfX_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfX.run x = x.1.2.getD (fnNodeCode x.2).2.1 nfDefault := by
  simp [nfX]
/-- Running the program `nfY` on `x` returns `x.1.2.getD (fnNodeCode x.2).2.2 nfDefault`. -/
@[simp] theorem nfY_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfY.run x = x.1.2.getD (fnNodeCode x.2).2.2 nfDefault := by
  simp [nfY]
/-- Running the program `nfXC` on `x` returns `cutNFCode (x.1.2.getD (fnNodeCode x.2).2.1
nfDefault)`. -/
@[simp] theorem nfXC_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfXC.run x = cutNFCode (x.1.2.getD (fnNodeCode x.2).2.1 nfDefault) := by
  simp [nfXC]
/-- Running the program `nfYC` on `x` returns `cutNFCode (x.1.2.getD (fnNodeCode x.2).2.2
nfDefault)`. -/
@[simp] theorem nfYC_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfYC.run x = cutNFCode (x.1.2.getD (fnNodeCode x.2).2.2 nfDefault) := by
  simp [nfYC]
/-- Running the program `nfAcc` on `x` returns the value of `compileAcc` given in the statement. -/
@[simp] theorem nfAcc_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfAcc.run x = compileAcc (cutCodeCode ((fnNodeCode x.2).1.getD (.const (0, false) (0, 0)))).2.2.1 x.1.1 := by
  simp [nfAcc, compileAccProgram_run]

/-- The product node of a composite whose first normal form acts. -/
def nfMulNode : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) GroupWordNode nFIB gwBits :=
  gwNodeProgram ((constant nFIB NB 2).fanout ((fstP (sndP (sndP nfXC))).fanout (fstP (sndP (sndP nfYC)))))
    (fun x => .mul (x.1.2.getD (fnNodeCode x.2).2.1 nfDefault).word (x.1.2.getD (fnNodeCode x.2).2.2 nfDefault).word)
    (fun x => by simp [cutNFCode_word, gwCode])

/-- The group words after one node, as a program. -/
def nfWordsProgram : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (List GroupWordNode) nFIB gWB :=
  ifProgram nfIsBase (ifProgram (isNatProgram (fstP nfCC) 0) (fstP nfAcc) nfProgram)
    (ifProgram (isNatProgram (fstP nfXC) 0) (appP nfProgram (singleProgram nfMulNode)) nfProgram)

/-- Running the program `nfWordsProgram` on `x` returns `nfWords x.1 x.2`. -/
theorem nfWordsProgram_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfWordsProgram.run x = nfWords x.1 x.2 := by
  obtain ⟨⟨P, l⟩, n⟩ := x
  simp only [nfWordsProgram, ifProgram_run, isNatProgram_run, fstP_run, nfIsBase_run, nfCC_run, nfAcc_run, nfProgram_run, nfXC_run,
    appP_run, singleProgram_run, nfMulNode, gwNodeProgram_run]
  rcases n with (⟨t, w⟩ | ⟨a, s⟩) | ⟨a, c⟩
  · simp [fnNodeCode, cutCodeCode, nfWords]
  · simp [fnNodeCode, cutCodeCode, nfWords]
  · simp only [fnNodeCode, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, nfWords]
    exact compWords_eq P _ _

/-- The code of the normal form of one node, as a program. -/
def nfNewCode : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (ℕ × Bool × ℕ × Letter × (ℕ × ℕ)) nFIB
    nFCB :=
  let I := nFIB
  let zero : Program _ ℕ I NB := constant I NB 0
  let one : Program _ ℕ I NB := constant I NB 1
  let noL : Program _ (Letter × (ℕ × ℕ)) I (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB)) :=
    constant I _ ((0, false), (0, 0))
  let len : Program _ ℕ I NB := (lengthFramedList gwBits).comp nfProgram
  let ct : Program _ Bool I BB := fstP (sndP nfCC)
  let cas : Program _ (Letter × (ℕ × ℕ)) I (prodBitEncoding (prodBitEncoding NB BB) (prodBitEncoding NB NB)) :=
    sndP (sndP (sndP nfCC))
  let xt : Program _ Bool I BB := fstP (sndP nfXC)
  let yt : Program _ Bool I BB := fstP (sndP nfYC)
  let ya : Program _ Letter I (prodBitEncoding NB BB) := fstP (sndP (sndP (sndP nfYC)))
  let ys : Program _ (ℕ × ℕ) I (prodBitEncoding NB NB) := sndP (sndP (sndP (sndP nfYC)))
  ifProgram nfIsBase
    (ifProgram (isNatProgram (fstP nfCC) 0) (zero.fanout (ct.fanout ((sndP nfAcc).fanout noL)))
      (one.fanout ((constant I BB false).fanout (zero.fanout cas))))
    (ifProgram (isNatProgram (fstP nfXC) 0)
      (ifProgram (isNatProgram (fstP nfYC) 0) (zero.fanout ((xorP xt yt).fanout (len.fanout noL)))
        (one.fanout ((constant I BB false).fanout (len.fanout (((fstP ya).fanout (xorP xt (sndP ya))).fanout ys)))))
      nfXC)

/-- Running the program `nfNewCode` on `x` returns `cutNFCode (nfNew x.1 x.2)`. -/
theorem nfNewCode_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfNewCode.run x = cutNFCode (nfNew x.1 x.2) := by
  obtain ⟨⟨P, l⟩, n⟩ := x
  simp only [nfNewCode, ifProgram_run, isNatProgram_run, fstP_run, sndP_run, nfIsBase_run, nfCC_run, nfAcc_run, nfProgram_run,
    nfXC_run, nfYC_run, Program.fanout_run, constant_run, xorProgram_run, Program.comp_run, lengthFramedList_run]
  rcases n with (⟨t, w⟩ | ⟨a, s⟩) | ⟨a, c⟩
  · simp [fnNodeCode, cutCodeCode, nfNew, cutNFCode]
  · simp [fnNodeCode, cutCodeCode, nfNew, cutNFCode]
  · simp only [fnNodeCode, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, nfNew]
    exact compNew_code P.length _ _

/-- **One node of the normal forms**, as a program. -/
def nfStepProgram0 : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (List GroupWordNode × List CutNF)
    nFIB nFSB :=
  nfWordsProgram.fanout (appP nfL (singleProgram (cutNFProgram nfNewCode (fun x => nfNew x.1 x.2) nfNewCode_run)))

/-- Running the program `nfStepProgram0` on `x` returns `nfStep x.1 x.2`. -/
theorem nfStepProgram0_run (x : (List GroupWordNode × List CutNF) × FnNode CutCode) :
    nfStepProgram0.run x = nfStep x.1 x.2 := by
  rw [nfStep_eq]
  simp only [nfStepProgram0, Program.fanout_run, nfWordsProgram_run, appP_run, nfL_run, singleProgram_run,
    cutNFProgram_run]

/-- **One node of the normal forms**, its run the step. -/
def nfStepProgram : Program ((List GroupWordNode × List CutNF) × FnNode CutCode) (List GroupWordNode × List CutNF)
    nFIB nFSB :=
  nfStepProgram0.transport (fun x => nfStep x.1 x.2) nfStepProgram0_run

end NFPrograms

/-! ## The states of the normal forms -/

/-- The numbers of a normal form lie below a bound. -/
def NFLT (B : ℕ) (f : CutNF) : Prop :=
  (cutNFCode f).2.2.1 < B ∧ (cutNFCode f).2.2.2.1.1 < B ∧ (cutNFCode f).2.2.2.2.1 < B ∧ (cutNFCode f).2.2.2.2.2 < B

/-- The tag of a normal form code is at most one. -/
theorem cutNFCode_fst_le (f : CutNF) : (cutNFCode f).1 ≤ 1 := by
  cases f <;> simp [cutNFCode]

/-- The bit size of a normal form is the sum of the sizes of its code fields with framing bits. -/
theorem cutNFBits_size_eq (f : CutNF) : cutNFBits.size f = 2 * natBitEncoding.size (cutNFCode f).1 + 1 +
    (2 * boolBitEncoding.size (cutNFCode f).2.1 + 1 + (2 * natBitEncoding.size (cutNFCode f).2.2.1 + 1 +
      (2 * (2 * natBitEncoding.size (cutNFCode f).2.2.2.1.1 + 1 + boolBitEncoding.size (cutNFCode f).2.2.2.1.2) + 1 +
        (2 * natBitEncoding.size (cutNFCode f).2.2.2.2.1 + 1 + natBitEncoding.size (cutNFCode f).2.2.2.2.2)))) := by
  show nFCB.size (cutNFCode f) = _
  simp only [prodBitEncoding_size]

/-- **A normal form with numbers of at most `m` bits has at most `9 m + 13` bits.** -/
theorem cutNFBits_size_le {m : ℕ} {f : CutNF} (h : NFLT (2 ^ m) f) : cutNFBits.size f ≤ 9 * m + 13 := by
  have e := cutNFBits_size_eq f
  have h0 : natBitEncoding.size (cutNFCode f).1 ≤ 1 :=
    size_le_of_lt_two_pow (show (cutNFCode f).1 < 2 ^ 1 by have := cutNFCode_fst_le f; omega)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 := size_le_of_lt_two_pow h1
  have k2 := size_le_of_lt_two_pow h2
  have k3 := size_le_of_lt_two_pow h3
  have k4 := size_le_of_lt_two_pow h4
  simp only [boolBitEncoding_size] at e
  omega

/-- A normal form of bit size at most `n` has numbers below `2 ^ n`. -/
theorem nfLT_of_size {f : CutNF} {n : ℕ} (h : cutNFBits.size f ≤ n) : NFLT (2 ^ n) f := by
  have e := cutNFBits_size_eq f
  exact ⟨lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega),
    lt_two_pow_of_size (by omega)⟩

/-- The numbers of a node of the function program lie below a bound. -/
def EntryLT (B : ℕ) (e : FnNode CutCode) : Prop :=
  (∀ t w, e = .base (.act t w) → ∀ tok ∈ w.tokens, tok.2 < B) ∧
    (∀ a s, e = .base (.const a s) → a.1 < B ∧ s.1 < B ∧ s.2 < B)

/-- The bit size of a base code is less than that of the base node. -/
theorem fnb_size_base (b : CutCode) : cutCodeBits.size b < fNB.size (.base b) := by
  rw [fnNodeBits_size]
  simp only [fnNodeCode, prodBitEncoding_size, optionBitEncoding_size_some]
  omega

/-- The bit size of the term of an action code is less than that of the code. -/
theorem cutCodeBits_size_act (t : Bool) (w : AccTerm) : accTermBits.size w < cutCodeBits.size (.act t w) := by
  show accTermBits.size w < CCB.size (cutCodeCode (.act t w))
  simp only [cutCodeCode, prodBitEncoding_size]
  omega

/-- The bit sizes of the fields of a constant code are less than that of the code. -/
theorem cutCodeBits_size_const (a : Letter) (s : ℕ × ℕ) : natBitEncoding.size a.1 < cutCodeBits.size (.const a s) ∧
    natBitEncoding.size s.1 < cutCodeBits.size (.const a s) ∧
      natBitEncoding.size s.2 < cutCodeBits.size (.const a s) := by
  show _ < CCB.size (cutCodeCode (.const a s)) ∧ _ < CCB.size (cutCodeCode (.const a s)) ∧
    _ < CCB.size (cutCodeCode (.const a s))
  simp only [cutCodeCode, prodBitEncoding_size, NB, BB]
  omega

/-- The tokens of a term are at most as many as its bits, each index at most as long. -/
theorem accTerm_tokens_le (w : AccTerm) : w.tokens.length ≤ accTermBits.size w ∧
    ∀ tok ∈ w.tokens, natBitEncoding.size tok.2 ≤ accTermBits.size w := by
  refine ⟨length_le_listBitEncodingSize accTokBits w.tokens, fun tok htok => ?_⟩
  have h1 : accTokBits.size tok ≤ accTermBits.size w := elementSize_le_listBitEncodingSize accTokBits htok
  have h2 : accTokBits.size tok = 2 * natBitEncoding.size tok.1 + 1 + natBitEncoding.size tok.2 :=
    prodBitEncoding_size _ _ _
  omega

/-- **The numbers of a node of the function program lie below two to its size.** -/
theorem entryLT_of_size {e : FnNode CutCode} {n : ℕ} (h : fNB.size e ≤ n) : EntryLT (2 ^ n) e := by
  refine ⟨fun t w he tok htok => ?_, fun a s he => ?_⟩
  · subst he
    have h1 := fnb_size_base (.act t w)
    have h2 := cutCodeBits_size_act t w
    have h3 := (accTerm_tokens_le w).2 tok htok
    exact lt_two_pow_of_size (by omega)
  · subst he
    have h1 := fnb_size_base (.const a s)
    obtain ⟨h2, h3, h4⟩ := cutCodeBits_size_const a s
    exact ⟨lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega)⟩

/-- An entry with default of normal forms below `B` is below `B`. -/
theorem getD_nfLT {B : ℕ} {l : List CutNF} (hL : ∀ f ∈ l, NFLT B f) (hB : 0 < B) (i : ℕ) :
    NFLT B (l.getD i nfDefault) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp [NFLT, cutNFCode, hB]
  | some f => exact hL f (List.mem_of_getElem? hi)

/-- **One node of the normal forms keeps the bounds**: its group words and its normal form have numbers below the
bound, at most one node per token of its term and one product are written. -/
theorem nfStep_inv {B : ℕ} {st : List GroupWordNode × List CutNF} {e : FnNode CutCode} (hP : ∀ g ∈ st.1, GwLT B g)
    (hL : ∀ f ∈ st.2, NFLT B f) (he : EntryLT B e) (hl : st.1.length + fNB.size e + 1 ≤ B) :
    (∀ g ∈ (nfStep st e).1, GwLT B g) ∧ (∀ f ∈ (nfStep st e).2, NFLT B f) ∧
      (nfStep st e).1.length ≤ st.1.length + fNB.size e + 1 ∧ (nfStep st e).2.length = st.2.length + 1 := by
  have hB : 0 < B := by omega
  rw [nfStep_eq]
  have app : ∀ f : CutNF, NFLT B f → ∀ f' ∈ st.2 ++ [f], NFLT B f' := by
    intro f hf f' hf'
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact hL f' hf'
    · rw [List.mem_singleton.mp hf']; exact hf
  rcases e with (⟨t, w⟩ | ⟨a, s⟩) | ⟨a, c⟩
  · have h1 := fnb_size_base (.act t w)
    have h2 := cutCodeBits_size_act t w
    have h3 := (accTerm_tokens_le w).1
    obtain ⟨c1, c2, c3⟩ := compileAcc_lt (B := B) (P := st.1) (w := w) hP (he.1 t w rfl) (by omega)
    refine ⟨c1, app _ ⟨c2, ?_, ?_, ?_⟩, ?_, by simp⟩
    · simp only [nfNew, cutNFCode]; omega
    · simp only [nfNew, cutNFCode]; omega
    · simp only [nfNew, cutNFCode]; omega
    · simp only [nfWords]; omega
  · obtain ⟨h1, h2, h3⟩ := he.2 a s rfl
    refine ⟨hP, app _ ⟨by simp only [nfNew, cutNFCode]; omega, h1, h2, h3⟩, by simp only [nfWords]; omega, by simp⟩
  · simp only [nfWords, nfNew]
    have hX := getD_nfLT hL hB a
    have hY := getD_nfLT hL hB c
    generalize st.2.getD a nfDefault = X at hX ⊢
    generalize st.2.getD c nfDefault = Y at hY ⊢
    have hlen : st.1.length < B := by omega
    refine ⟨?_, app _ ?_, ?_, by simp⟩
    · intro g hg
      rcases X with ⟨t₁, g₁⟩ | ⟨a₁, s₁, g₁⟩
      · rcases List.mem_append.mp hg with hg | hg
        · exact hP g hg
        · rw [List.mem_singleton.mp hg]
          have hYw : Y.word < B := by have := hY.1; rwa [cutNFCode_word] at this
          exact ⟨by simpa [gwCode, cutNFCode] using hX.1, by simpa [gwCode] using hYw⟩
      · exact hP g hg
    · rcases X with ⟨t₁, g₁⟩ | ⟨a₁, s₁, g₁⟩ <;> rcases Y with ⟨t₂, g₂⟩ | ⟨a₂, s₂, g₂⟩
      · simp only [compNew, NFLT, cutNFCode]; omega
      · obtain ⟨-, k2, k3, k4⟩ := hY
        simp only [cutNFCode] at k2 k3 k4
        cases t₁ <;> simp only [compNew, NFLT, cutNFCode, dualLetter, Bool.false_eq_true, ↓reduceIte] <;> omega
      · exact hX
      · exact hX
    · rcases X with ⟨t₁, g₁⟩ | ⟨a₁, s₁, g₁⟩
      · simp [compWords]
      · simp only [compWords]; omega

/-- Folding the normal form step keeps the nodes and normal forms below `B`. -/
theorem foldl_nfStep_inv {B : ℕ} : ∀ (cs : List (FnNode CutCode)) (st : List GroupWordNode × List CutNF),
    (∀ g ∈ st.1, GwLT B g) → (∀ f ∈ st.2, NFLT B f) → (∀ e ∈ cs, EntryLT B e) →
      st.1.length + (cs.map fun e => fNB.size e + 1).sum ≤ B →
      (∀ g ∈ (cs.foldl nfStep st).1, GwLT B g) ∧ (∀ f ∈ (cs.foldl nfStep st).2, NFLT B f) ∧
        (cs.foldl nfStep st).1.length ≤ st.1.length + (cs.map fun e => fNB.size e + 1).sum ∧
        (cs.foldl nfStep st).2.length = st.2.length + cs.length
  | [], st, hP, hL, _, _ => ⟨hP, hL, by simp, by simp⟩
  | e :: cs, st, hP, hL, he, hl => by
      simp only [List.map_cons, List.sum_cons] at hl
      obtain ⟨a1, a2, a3, a4⟩ := nfStep_inv hP hL (he e List.mem_cons_self) (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := foldl_nfStep_inv cs (nfStep st e) a1 a2
        (fun e' h => he e' (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨b1, b2, ?_, ?_⟩ <;> simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons] <;>
        omega

/-- The sum over a prefix is at most the sum over the list. -/
theorem sum_map_le_of_append {α : Type} (f : α → ℕ) {l cs rest : List α} (h : l = cs ++ rest) :
    (cs.map f).sum ≤ (l.map f).sum := by
  rw [h, List.map_append, List.sum_append]
  omega

/-- The constant of the prefix bound of the normal forms. -/
def nfConstant : ℕ := 300

/-- **Every prefix state of the normal forms is quadratic in the input.** -/
theorem nfStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound nFSB fNB (fun x => nfStep x.1 x.2)
      (monomialMajorant nfConstant 2) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding nFSB fNB).size (s, entries) =
      2 * nFSB.size s + 1 + (listBitEncoding fNB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding nFSB fNB).size (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => nfStep x.1 x.2) s consumed = consumed.foldl nfStep s := rfl
  rw [run]
  obtain ⟨P, l⟩ := s
  have hs : nFSB.size (P, l) = 2 * gWB.size P + 1 + (listBitEncoding cutNFBits).size l := prodBitEncoding_size _ _ _
  have hP : ∀ g ∈ P, GwLT (2 ^ (n + 1)) g := fun g hg => gwLT_of_size (by
    have : gwBits.size g ≤ gWB.size P := elementSize_le_listBitEncodingSize gwBits hg
    omega)
  have hL : ∀ f ∈ l, NFLT (2 ^ (n + 1)) f := fun f hf => nfLT_of_size (by
    have := elementSize_le_listBitEncodingSize cutNFBits hf
    omega)
  have hE : ∀ e ∈ consumed, EntryLT (2 ^ (n + 1)) e := fun e he => entryLT_of_size (by
    have hmem : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
    have := elementSize_le_listBitEncodingSize fNB hmem
    omega)
  have hlP : P.length ≤ gWB.size P := length_le_listBitEncodingSize gwBits P
  have hlL := length_le_listBitEncodingSize cutNFBits l
  have hsum : (consumed.map fun e => fNB.size e + 1).sum ≤ (entries.map fun e => fNB.size e + 1).sum :=
    sum_map_le_of_append _ hsplit
  have hsumE := listBitEncoding_size_eq_sum fNB entries
  have hlE := length_le_listBitEncodingSize fNB entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hpow := two_mul_le_two_pow n
  obtain ⟨b1, b2, b3, b4⟩ := foldl_nfStep_inv consumed (P, l) hP hL hE (by simp only; omega)
  generalize consumed.foldl nfStep (P, l) = fin at b1 b2 b3 b4 ⊢
  obtain ⟨P', l'⟩ := fin
  simp only at b1 b2 b3 b4
  have e1 : gWB.size P' ≤ 2 * (P'.length * (3 * (n + 1) + 6 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun g hg => gwBits_size_le (b1 g hg)
  have e2 : (listBitEncoding cutNFBits).size l' ≤ 2 * (l'.length * (9 * (n + 1) + 13 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun f hf => cutNFBits_size_le (b2 f hf)
  have e3 : nFSB.size (P', l') = 2 * gWB.size P' + 1 + (listBitEncoding cutNFBits).size l' :=
    prodBitEncoding_size _ _ _
  have k1 : P'.length * (3 * (n + 1) + 6 + 1) ≤ (2 * n) * (3 * n + 10) := Nat.mul_le_mul (by omega) (by omega)
  have k2 : l'.length * (9 * (n + 1) + 13 + 1) ≤ (2 * n) * (9 * n + 23) := Nat.mul_le_mul (by omega) (by omega)
  have k3 : 2 * (2 * (2 * n * (3 * n + 10) + 1)) + 1 + 2 * (2 * n * (9 * n + 23) + 1) ≤ nfConstant * (n + 1) ^ 2 := by
    rw [nfConstant]
    nlinarith
  rw [monomialMajorant_eval]
  omega

/-- **The normal forms of a list of nodes after a state**, by one threaded fold. -/
def nfFoldProgram : Program ((List GroupWordNode × List CutNF) × List (FnNode CutCode))
    (List GroupWordNode × List CutNF) (prodBitEncoding nFSB (listBitEncoding fNB)) nFSB :=
  threadedListFold nFSB fNB nfStepProgram nfConstant 2 nfStep_prefixBound

/-- **The normal forms of the function program, with their group words** (`compileFns`). -/
def compileFnsProgram : Program (List (FnNode CutCode)) (List GroupWordNode × List CutNF) (listBitEncoding fNB) nFSB :=
  nfFoldProgram.comp ((constant _ nFSB ([.one], [])).fanout (Structured.Program.identity _))

/-- Running the program `compileFnsProgram` on `fp` returns `compileFns fp`. -/
theorem compileFnsProgram_run (fp : List (FnNode CutCode)) : compileFnsProgram.run fp = compileFns fp := rfl

/-! ## The group words of the terms of the runs -/

/-- Compiling a term compiles it unless it is the unit. -/
theorem compileTerm_eq (P : List GroupWordNode) (g : AccTerm) :
    compileTerm P g = if g = .one then (P, 0) else compileAcc g P := by
  cases g <;> simp [compileTerm]

/-- **A term compiled after a program** (`compileTerm`), input `(P, g)`: the unit at address `0`, any other term
compiled. -/
def compileTermProgram : Program (List GroupWordNode × AccTerm) (List GroupWordNode × ℕ)
    (prodBitEncoding gWB accTermBits) (prodBitEncoding gWB NB) :=
  let I := prodBitEncoding gWB accTermBits
  let isOne : Program _ Bool I BB := (equalFramedLists accTokBits).comp
    ((AccProg.tokensProgram.comp (projectSecond _ _)).fanout (constant I (listBitEncoding accTokBits) [(2, 0)]))
  ifProgram isOne ((projectFirst gWB accTermBits).fanout (constant I NB 0)) compileAccProgram

/-- Running the program `compileTermProgram` on `(P, g)` returns `compileTerm P g`. -/
theorem compileTermProgram_run (P : List GroupWordNode) (g : AccTerm) :
    compileTermProgram.run (P, g) = compileTerm P g := by
  rw [compileTerm_eq]
  simp only [compileTermProgram, ifProgram_run, Program.comp_run, Program.fanout_run, equalFramedLists_run,
    AccProg.tokensProgram_run, projectSecond_run, projectFirst_run, constant_run, compileAccProgram_run]
  by_cases h : g = .one
  · subst h
    simp [AccTerm.tokens]
  · have hne : (g.tokens == [(2, 0)]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h'
      exact h (AccTerm.tokens_injective (by rw [h']; rfl))
    simp [hne, h]

/-- **One term of the group words of the terms**: compiled after the program, its address appended. -/
def termStep (s : List GroupWordNode × List ℕ) (g : AccTerm) : List GroupWordNode × List ℕ :=
  ((compileTerm s.1 g).1, s.2 ++ [(compileTerm s.1 g).2])

/-- Folding the term step compiles the terms and appends their addresses. -/
theorem foldl_termStep : ∀ (gs : List AccTerm) (P : List GroupWordNode) (acc : List ℕ),
    gs.foldl termStep (P, acc) = ((compileTerms P gs).1, acc ++ (compileTerms P gs).2)
  | [], P, acc => by simp [compileTerms]
  | g :: gs, P, acc => by
      rw [List.foldl_cons, termStep, foldl_termStep gs]
      simp [compileTerms]

/-- One term of the group words of the terms, as a program. -/
def termStepProgram0 : Program ((List GroupWordNode × List ℕ) × AccTerm) (List GroupWordNode × List ℕ)
    (prodBitEncoding AccProg.gSB accTermBits) AccProg.gSB :=
  let r : Program _ (List GroupWordNode × ℕ) _ (prodBitEncoding gWB NB) :=
    compileTermProgram.comp ((fstP (projectFirst AccProg.gSB accTermBits)).fanout (projectSecond _ _))
  (fstP r).fanout (appP (sndP (projectFirst AccProg.gSB accTermBits)) (singleProgram (sndP r)))

/-- Running the program `termStepProgram0` on `x` returns `termStep x.1 x.2`. -/
theorem termStepProgram0_run (x : (List GroupWordNode × List ℕ) × AccTerm) :
    termStepProgram0.run x = termStep x.1 x.2 := by
  obtain ⟨⟨P, acc⟩, g⟩ := x
  simp only [termStepProgram0, Program.fanout_run, Program.comp_run, fstP_run, sndP_run, projectFirst_run,
    projectSecond_run, compileTermProgram_run, appP_run, singleProgram_run, termStep]

/-- **One term of the group words of the terms**, its run the step. -/
def termStepProgram : Program ((List GroupWordNode × List ℕ) × AccTerm) (List GroupWordNode × List ℕ)
    (prodBitEncoding AccProg.gSB accTermBits) AccProg.gSB :=
  termStepProgram0.transport (fun x => termStep x.1 x.2) termStepProgram0_run

/-- One term step keeps the nodes and addresses below `B`. -/
theorem termStep_inv {B : ℕ} {s : List GroupWordNode × List ℕ} {g : AccTerm} (hP : ∀ x ∈ s.1, GwLT B x)
    (hS : ∀ v ∈ s.2, v < B) (hg : ∀ tok ∈ g.tokens, tok.2 < B) (hl : s.1.length + g.tokens.length + 1 ≤ B) :
    (∀ x ∈ (termStep s g).1, GwLT B x) ∧ (∀ v ∈ (termStep s g).2, v < B) ∧
      (termStep s g).1.length ≤ s.1.length + g.tokens.length ∧ (termStep s g).2.length = s.2.length + 1 := by
  have hB : 0 < B := by omega
  obtain ⟨c1, c2, c3⟩ := compileAcc_lt (B := B) (P := s.1) (w := g) hP hg (by omega)
  have app : ∀ v, v < B → ∀ v' ∈ s.2 ++ [v], v' < B := by
    intro v hv v' hv'
    rcases List.mem_append.mp hv' with hv' | hv'
    · exact hS v' hv'
    · rw [List.mem_singleton.mp hv']; exact hv
  simp only [termStep, compileTerm_eq]
  by_cases h : g = .one
  · simp only [h, ↓reduceIte]
    exact ⟨hP, app 0 hB, by omega, by simp⟩
  · simp only [h, ↓reduceIte]
    exact ⟨c1, app _ c2, by omega, by simp⟩

/-- Folding the term step keeps the nodes and addresses below `B`. -/
theorem foldl_termStep_inv {B : ℕ} : ∀ (gs : List AccTerm) (s : List GroupWordNode × List ℕ),
    (∀ x ∈ s.1, GwLT B x) → (∀ v ∈ s.2, v < B) → (∀ g ∈ gs, ∀ tok ∈ g.tokens, tok.2 < B) →
      s.1.length + (gs.map fun g => accTermBits.size g + 1).sum ≤ B →
      (∀ x ∈ (gs.foldl termStep s).1, GwLT B x) ∧ (∀ v ∈ (gs.foldl termStep s).2, v < B) ∧
        (gs.foldl termStep s).1.length ≤ s.1.length + (gs.map fun g => accTermBits.size g + 1).sum ∧
        (gs.foldl termStep s).2.length = s.2.length + gs.length
  | [], s, hP, hS, _, _ => ⟨hP, hS, by simp, by simp⟩
  | g :: gs, s, hP, hS, hg, hl => by
      simp only [List.map_cons, List.sum_cons] at hl
      have ht := (accTerm_tokens_le g).1
      obtain ⟨a1, a2, a3, a4⟩ := termStep_inv hP hS (hg g List.mem_cons_self) (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := foldl_termStep_inv gs (termStep s g) a1 a2
        (fun g' h => hg g' (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨b1, b2, ?_, ?_⟩ <;> simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons] <;>
        omega

/-- The constant of the prefix bound of the group words of the terms. -/
def termsConstant : ℕ := 100

/-- **Every prefix state of the group words of the terms is quadratic in the input.** -/
theorem termStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound AccProg.gSB accTermBits (fun x => termStep x.1 x.2)
      (monomialMajorant termsConstant 2) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding AccProg.gSB accTermBits).size (s, entries) =
      2 * AccProg.gSB.size s + 1 + (listBitEncoding accTermBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding AccProg.gSB accTermBits).size (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => termStep x.1 x.2) s consumed = consumed.foldl termStep s := rfl
  rw [run]
  obtain ⟨P, st⟩ := s
  have hs : AccProg.gSB.size (P, st) = 2 * gWB.size P + 1 + LNB.size st := prodBitEncoding_size _ _ _
  have hP : ∀ g ∈ P, GwLT (2 ^ (n + 1)) g := fun g hg => gwLT_of_size (by
    have : gwBits.size g ≤ gWB.size P := elementSize_le_listBitEncodingSize gwBits hg
    omega)
  have hS : ∀ v ∈ st, v < 2 ^ (n + 1) := fun v hv => lt_two_pow_of_size (by
    have : natBitEncoding.size v ≤ LNB.size st := elementSize_le_listBitEncodingSize NB hv
    omega)
  have hT : ∀ g ∈ consumed, ∀ tok ∈ g.tokens, tok.2 < 2 ^ (n + 1) := fun g hg tok htok => by
    have hmem : g ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hg
    have h1 := elementSize_le_listBitEncodingSize accTermBits hmem
    have h2 := (accTerm_tokens_le g).2 tok htok
    exact lt_two_pow_of_size (by omega)
  have hlP : P.length ≤ gWB.size P := length_le_listBitEncodingSize gwBits P
  have hlS : st.length ≤ LNB.size st := length_le_listBitEncodingSize NB st
  have hsum : (consumed.map fun g => accTermBits.size g + 1).sum ≤
      (entries.map fun g => accTermBits.size g + 1).sum := sum_map_le_of_append _ hsplit
  have hsumE := listBitEncoding_size_eq_sum accTermBits entries
  have hlE := length_le_listBitEncodingSize accTermBits entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hpow := two_mul_le_two_pow n
  obtain ⟨b1, b2, b3, b4⟩ := foldl_termStep_inv consumed (P, st) hP hS hT (by simp only; omega)
  generalize consumed.foldl termStep (P, st) = fin at b1 b2 b3 b4 ⊢
  obtain ⟨P', st'⟩ := fin
  simp only at b1 b2 b3 b4
  have e1 : gWB.size P' ≤ 2 * (P'.length * (3 * (n + 1) + 6 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun g hg => gwBits_size_le (b1 g hg)
  have e2 : LNB.size st' ≤ 2 * (st'.length * ((n + 1) + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => size_le_of_lt_two_pow (b2 v hv)
  have e3 : AccProg.gSB.size (P', st') = 2 * gWB.size P' + 1 + LNB.size st' := prodBitEncoding_size _ _ _
  have k1 : P'.length * (3 * (n + 1) + 6 + 1) ≤ (2 * n) * (3 * n + 10) := Nat.mul_le_mul (by omega) (by omega)
  have k2 : st'.length * ((n + 1) + 1) ≤ (2 * n) * (n + 2) := Nat.mul_le_mul (by omega) le_rfl
  have k3 : 2 * (2 * (2 * n * (3 * n + 10) + 1)) + 1 + 2 * (2 * n * (n + 2) + 1) ≤ termsConstant * (n + 1) ^ 2 := by
    rw [termsConstant]
    nlinarith
  rw [monomialMajorant_eval]
  omega

/-- **The group words of a list of terms after a program, with their addresses** (`compileTerms`), input
`(P, gs)`. -/
def compileTermsProgram : Program (List GroupWordNode × List AccTerm) (List GroupWordNode × List ℕ)
    (prodBitEncoding gWB (listBitEncoding accTermBits)) AccProg.gSB :=
  (threadedListFold AccProg.gSB accTermBits termStepProgram termsConstant 2 termStep_prefixBound).comp
    (((projectFirst _ _).fanout (constant _ LNB [])).fanout (projectSecond _ _))

/-- Running the program `compileTermsProgram` on `(P, gs)` returns `compileTerms P gs`. -/
theorem compileTermsProgram_run (P : List GroupWordNode) (gs : List AccTerm) :
    compileTermsProgram.run (P, gs) = compileTerms P gs := by
  have h := foldl_termStep gs P []
  simp only [List.nil_append] at h
  exact h

/-! ## Distinct entries -/

section Dedup

variable {α : Type} [DecidableEq α]

/-- One entry of the distinct entries, read from the end of the list: kept unless already present. -/
def dedupLastStep (acc : List α) (x : α) : List α := if x ∈ acc then acc else x :: acc

/-- **The fold over the reversed list gives the distinct entries**, the last occurrences kept. -/
theorem foldl_dedupLastStep_reverse (l : List α) : l.reverse.foldl dedupLastStep [] = l.dedup := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.foldr_cons, ih]
      unfold dedupLastStep
      by_cases h : x ∈ l
      · have h' : x ∈ l.dedup := List.mem_dedup.mpr h
        simp only [h', ↓reduceIte, List.dedup_cons_of_mem h]
      · have h' : x ∉ l.dedup := fun h' => h (List.mem_dedup.mp h')
        simp only [h', ↓reduceIte, List.dedup_cons_of_notMem h]

/-- One entry of the distinct entries, as a program. -/
def dedupLastStepProgram0 (e : BitEncoding α) :
    Program (List α × α) (List α) (prodBitEncoding (listBitEncoding e) e) (listBitEncoding e) :=
  let I := prodBitEncoding (listBitEncoding e) e
  let acc : Program _ (List α) I (listBitEncoding e) := projectFirst _ _
  let x : Program _ α I e := projectSecond _ _
  let mem : Program _ Bool I BB :=
    lessThan.comp (((firstIndexFramedList e).comp (x.fanout acc)).fanout ((lengthFramedList e).comp acc))
  ifProgram mem acc (consP x acc)

/-- Running the program `dedupLastStepProgram0 e` on `x` returns `dedupLastStep x.1 x.2`. -/
theorem dedupLastStepProgram0_run (e : BitEncoding α) (x : List α × α) :
    (dedupLastStepProgram0 e).run x = dedupLastStep x.1 x.2 := by
  obtain ⟨acc, x⟩ := x
  have key : decide (acc.idxOf x < acc.length) = decide (x ∈ acc) := decide_eq_decide.mpr List.idxOf_lt_length_iff
  simp only [dedupLastStepProgram0, ifProgram_run, Program.comp_run, Program.fanout_run, firstIndexFramedList_run,
    lengthFramedList_run, projectFirst_run, projectSecond_run, lessThan_run, consP_run, dedupLastStep, key,
    decide_eq_true_eq]

/-- **One entry of the distinct entries**, its run the step. -/
def dedupLastStepProgram (e : BitEncoding α) :
    Program (List α × α) (List α) (prodBitEncoding (listBitEncoding e) e) (listBitEncoding e) :=
  (dedupLastStepProgram0 e).transport (fun x => dedupLastStep x.1 x.2) (dedupLastStepProgram0_run e)

omit [DecidableEq α] in
/-- The bit size of a list headed by `x` adds twice the size of `x` plus two. -/
theorem listBitEncoding_size_cons (e : BitEncoding α) (x : α) (l : List α) :
    (listBitEncoding e).size (x :: l) = (listBitEncoding e).size l + 2 * (e.size x + 1) := by
  rw [listBitEncoding_size_eq_sum, listBitEncoding_size_eq_sum]
  simp only [List.map_cons, List.sum_cons]
  ring

/-- Folding the deduplication step bounds the size by that of the accumulator plus the entries. -/
theorem foldl_dedupLastStep_size (e : BitEncoding α) : ∀ (cs acc : List α),
    (listBitEncoding e).size (cs.foldl dedupLastStep acc) ≤
      (listBitEncoding e).size acc + 2 * (cs.map fun x => e.size x + 1).sum
  | [], acc => by simp
  | x :: cs, acc => by
      have h := foldl_dedupLastStep_size e cs (dedupLastStep acc x)
      have h1 : (listBitEncoding e).size (dedupLastStep acc x) ≤ (listBitEncoding e).size acc + 2 * (e.size x + 1) := by
        unfold dedupLastStep
        split_ifs
        · omega
        · rw [listBitEncoding_size_cons]
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      omega

/-- **Every prefix state of the distinct entries is linear in the input.** -/
theorem dedupLastStep_prefixBound (e : BitEncoding α) :
    TM2ThreadedListFold.IntermediateStateSizeBound (listBitEncoding e) e (fun x => dedupLastStep x.1 x.2)
      (monomialMajorant 1 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding e) e).size (acc, entries) =
      2 * (listBitEncoding e).size acc + 1 + (listBitEncoding e).size entries := prodBitEncoding_size _ _ _
  have run : TM2ThreadedListFold.stateAfter (fun x => dedupLastStep x.1 x.2) acc consumed =
      consumed.foldl dedupLastStep acc := rfl
  rw [run, monomialMajorant_eval, hin]
  have h1 := foldl_dedupLastStep_size e consumed acc
  have h2 : (consumed.map fun x => e.size x + 1).sum ≤ (entries.map fun x => e.size x + 1).sum :=
    sum_map_le_of_append _ hsplit
  have h3 := listBitEncoding_size_eq_sum e entries
  simp only [pow_one, one_mul]
  omega

/-- **The distinct entries of a list** (`List.dedup`, the last occurrences kept), by a fold over the reversed list. -/
def dedupLastProgram (e : BitEncoding α) : Program (List α) (List α) (listBitEncoding e) (listBitEncoding e) :=
  (threadedListFold (listBitEncoding e) e (dedupLastStepProgram e) 1 1 (dedupLastStep_prefixBound e)).comp
    ((constant _ (listBitEncoding e) []).fanout (reverseFramedList e))

/-- Running the program `dedupLastProgram e` on `l` returns `l.dedup`. -/
theorem dedupLastProgram_run (e : BitEncoding α) (l : List α) : (dedupLastProgram e).run l = l.dedup := by
  simp only [dedupLastProgram, Program.comp_run, Program.fanout_run, constant_run, reverseFramedList_run]
  exact foldl_dedupLastStep_reverse l

end Dedup

/-! ## The slices and the terms of the runs read -/

/-- The code of a segment (the same bits). -/
def readSegCodeProgram : Program (ReadSeg R)
    (Option (Σ a : Fin R.letters, Fin (R.readerCount a)) × ℕ × ℕ × Bool × Bool × AccTerm) (readSegBits R) (rSCB R) :=
  Structured.Program.ofEncodedWord (rSCB R) (encodeAsBits (readSegBits R)) readSegCode fun _ => rfl

/-- Running the program `readSegCodeProgram` on `sg` returns `readSegCode sg`. -/
@[simp] theorem readSegCodeProgram_run (sg : ReadSeg R) : readSegCodeProgram.run sg = readSegCode sg := rfl

/-- **The slice of a run**, none for a literal. -/
def segKeyProgram : Program (ReadSeg R) (Option (ℕ × ℕ)) (readSegBits R) (optionBitEncoding (prodBitEncoding NB NB)) :=
  let code := readSegCodeProgram (R := R)
  ifProgram ((optionIsSome (slotBits (R := R))).comp (fstP code)) (constant _ _ none)
    ((optionSome _).comp ((fstP (sndP code)).fanout (fstP (sndP (sndP code)))))

/-- Running the program `segKeyProgram` on `sg` returns `sg.key`. -/
theorem segKeyProgram_run (sg : ReadSeg R) : segKeyProgram.run sg = sg.key := by
  cases sg <;> simp [segKeyProgram, readSegCode, ReadSeg.key, optionSome_run]

/-- **The term of a run**, none for a literal. -/
def segTermProgram : Program (ReadSeg R) (Option AccTerm) (readSegBits R) (optionBitEncoding accTermBits) :=
  let code := readSegCodeProgram (R := R)
  ifProgram ((optionIsSome (slotBits (R := R))).comp (fstP code)) (constant _ _ none)
    ((optionSome _).comp (sndP (sndP (sndP (sndP (sndP code))))))

/-- Running the program `segTermProgram` on `sg` returns `sg.term`. -/
theorem segTermProgram_run (sg : ReadSeg R) : segTermProgram.run sg = sg.term := by
  cases sg <;> simp [segTermProgram, readSegCode, ReadSeg.term, optionSome_run]

/-- The segments at the keys of the fields. -/
def keySegsProgram : Program (CutReads R) (List (ReadSeg R)) (cutReadsBits R) (listBitEncoding (readSegBits R)) :=
  (flattenFramedList (readSegBits R)).comp ((mapFramedList (projectSecond NB (listBitEncoding (readSegBits R)))).comp
    (fstP (sndP (sndP (sndP (cutReadsTupleProgram (R := R)))))))

/-- **All segments read** (`CutReads.segs`): those at the keys, then those at the inputs. -/
def segsProgram : Program (CutReads R) (List (ReadSeg R)) (cutReadsBits R) (listBitEncoding (readSegBits R)) :=
  appP keySegsProgram ((mapFramedList (projectSecond NB (readSegBits R))).comp
    (fstP (sndP (sndP (sndP (sndP (cutReadsTupleProgram (R := R))))))))

/-- Running the program `segsProgram` on `c` returns `c.segs`. -/
theorem segsProgram_run (c : CutReads R) : segsProgram.run c = c.segs := by
  simp only [segsProgram, keySegsProgram, appP_run, Program.comp_run, flattenFramedList_run, mapFramedList_run,
    fstP_run, sndP_run, cutReadsTupleProgram_run, CutReads.segs, CutReads.toTuple]
  simp [List.flatMap_def]

/-- **The distinct slices of the runs read** (`CutReads.runKeys`). -/
def runKeysProgram : Program (CutReads R) (List (ℕ × ℕ)) (cutReadsBits R) (listBitEncoding (prodBitEncoding NB NB)) :=
  (dedupLastProgram (prodBitEncoding NB NB)).comp ((compactOptionFramedList (prodBitEncoding NB NB) (0, 0)).comp
    ((mapFramedList segKeyProgram).comp segsProgram))

/-- Running the program `runKeysProgram` on `c` returns `c.runKeys`. -/
theorem runKeysProgram_run (c : CutReads R) : runKeysProgram.run c = c.runKeys := by
  simp only [runKeysProgram, Program.comp_run, dedupLastProgram_run, compactOptionFramedList_run, mapFramedList_run,
    segsProgram_run, CutReads.runKeys]
  congr 1
  rw [List.filterMap_map]
  congr 1
  funext sg
  simp [segKeyProgram_run]

/-- **The distinct terms of the runs read** (`CutReads.runTerms`). -/
def runTermsProgram : Program (CutReads R) (List AccTerm) (cutReadsBits R) (listBitEncoding accTermBits) :=
  (dedupLastProgram accTermBits).comp ((compactOptionFramedList accTermBits .one).comp
    ((mapFramedList segTermProgram).comp segsProgram))

/-- Running the program `runTermsProgram` on `c` returns `c.runTerms`. -/
theorem runTermsProgram_run (c : CutReads R) : runTermsProgram.run c = c.runTerms := by
  simp only [runTermsProgram, Program.comp_run, dedupLastProgram_run, compactOptionFramedList_run, mapFramedList_run,
    segsProgram_run, CutReads.runTerms]
  congr 1
  rw [List.filterMap_map]
  congr 1
  funext sg
  simp [segTermProgram_run]

end SymPlGH.Record.Direct.CutGraph
