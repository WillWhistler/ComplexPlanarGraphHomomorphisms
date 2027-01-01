module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram

/-!
# The instances of the even entry and their readings

Sections 12 and 14: an entry of
the even record is computed from an instance: the compressed term, its decorated word program, the oracle values of
the turn slots and of the inputs with members as addresses of group words, the straight-line program of the group
words with the address of the root word and the carried positions, and the variables of the starts of the entrance
labels (`EvenEntryInstance`). At a tuple of variables the instance is read: the leaf lists at the occurrence
variables, the values of the group words (`EvenEntryInstance.vals`), the reading of the decorated letters
(`EvenEntryInstance.reading`) and the oracle values (`EvenEntryInstance.oracle`, `EvenEntryInstance.inputOracle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoProgram GroupWordNode groupWordValuesFrom groupWordValue Letter
  compressBits decoProgramBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Group words as data -/

/-- The code of a node of the straight-line program of group words. -/
def gwCode : GroupWordNode → ℕ × ℕ × ℕ
  | .leaf f => (0, f, 0)
  | .one => (1, 0, 0)
  | .mul a b => (2, a, b)
  | .inv a => (3, a, 0)

/-- The node of a code. -/
def gwOfCode : ℕ × ℕ × ℕ → Option GroupWordNode
  | (0, f, _) => some (.leaf f)
  | (1, _, _) => some .one
  | (2, a, b) => some (.mul a b)
  | (3, a, _) => some (.inv a)
  | _ => none

/-- **The encoding of the nodes of the straight-line program of group words.** -/
def gwBits : BitEncoding GroupWordNode :=
  BitEncoding.ofPartialInverse (prodBitEncoding NB (prodBitEncoding NB NB)) gwCode gwOfCode
    (by intro n; cases n <;> rfl)

/-! ## The instances -/

variable (R) in
/-- **An instance of the even entry**: the compressed term, its decorated word program, the oracle values of the
turn slots and of the inputs (members as addresses of group words), the group words, the address of the root word,
the carried positions (address of the accumulated word, variable of the start, variable of the piece) and the
variables of the starts of the entrance labels. -/
structure EvenEntryInstance where
  expr : CExpr R.signature
  prog : DecoProgram
  turns : List (ℕ × DecoSel R ℕ)
  inputs : List (ℕ × DecoSel R ℕ)
  words : List GroupWordNode
  root : ℕ
  carried : List (ℕ × ℕ × ℕ)
  starts : List ((ℕ × ℕ) × ℕ)

variable (R) in
/-- The fields of an instance as a tuple. -/
abbrev EvenEntryTuple :=
  CExpr R.signature × DecoProgram × List (ℕ × DecoSel R ℕ) × List (ℕ × DecoSel R ℕ) × List GroupWordNode × ℕ ×
    List (ℕ × ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)

namespace EvenEntryInstance

/-- The tuple of the fields. -/
def toTuple (I : EvenEntryInstance R) : EvenEntryTuple R :=
  (I.expr, I.prog, I.turns, I.inputs, I.words, I.root, I.carried, I.starts)

/-- The instance of a tuple. -/
def ofTuple (t : EvenEntryTuple R) : EvenEntryInstance R :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩

end EvenEntryInstance

variable (R) in
/-- The encoding of the tuple of the fields of an instance. -/
abbrev evenEntryTupleBits : BitEncoding (EvenEntryTuple R) :=
  prodBitEncoding compressBits (prodBitEncoding decoProgramBits
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB)))
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB)))
    (prodBitEncoding (listBitEncoding gwBits) (prodBitEncoding NB
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB))))))))

variable (R) in
/-- **The encoding of the instances**: the encoding of the tuple of their fields. -/
def evenEntryInstanceBits : BitEncoding (EvenEntryInstance R) :=
  BitEncoding.ofPartialInverse (evenEntryTupleBits R) EvenEntryInstance.toTuple
    (fun t => some (EvenEntryInstance.ofTuple t)) fun _ => rfl

/-! ## The reading at a tuple of variables -/

namespace EvenEntryInstance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (I : EvenEntryInstance R) (y : List (Fin d))

/-- **The leaf list at a variable**: the member decoded from the variable at an occurrence variable, `1` at the
other variables and off the variables. -/
def leafAt (j : ℕ) : R.Perms :=
  if (CExpr.varKinds I.expr)[j]? = some none then ((y[j]?).bind (Expr.decodePerm code)).getD 1 else 1

/-- **The values of the group words** at the leaf lists of the tuple. -/
def vals : List R.Perms := groupWordValuesFrom (I.leafAt code y) [] I.words

/-- The value of the group word at an address (`1` off the program). -/
def value (k : ℕ) : R.Perms := (I.vals code y).getD k 1

/-- The value of an instance at `k` is the group word value of its words at its leaves. -/
theorem value_eq (k : ℕ) : I.value code y k = groupWordValue I.words (I.leafAt code y) k := rfl

/-- The slot of a start read from the tuple at the variable of its label, a fixed slot of the letter where the
variable does not decode to a slot of the letter. -/
def startAt (slot0 : (a : Fin R.letters) → Fin (R.readerCount a)) (lab : ℕ × ℕ) (a : Fin R.letters) :
    Fin (R.readerCount a) :=
  match (I.starts.lookup lab).bind (fun v => y[v]?) with
  | some t => if h : t.val < R.readerCount a then ⟨t.val, h⟩ else slot0 a
  | none => slot0 a

/-- **The reading of the decorated letters** at the tuple: the letters of the expansion, the slots of the starts read
from the tuple and the values of the decorations. -/
def reading (lo : Letter → Fin R.letters) (slot0 : (a : Fin R.letters) → Fin (R.readerCount a)) : DecoReading R :=
  ⟨lo, I.startAt y slot0, I.value code y⟩

/-- **The oracle value of the turn slots** at an offset: the listed term with its members read as values of group
words, the empty word off the list. -/
def oracle (off : ℕ) : DecoSel R R.Perms := ((I.turns.lookup off).getD (.lit [])).map (I.value code y)

/-- **The oracle value of the inputs** at an offset. -/
def inputOracle (off : ℕ) : DecoSel R R.Perms := ((I.inputs.lookup off).getD (.lit [])).map (I.value code y)

/-- **The tuple decodes at the term**: one label per variable, each decoding at the kind of its variable (a member at
an occurrence variable, a slot of the letter at a reader variable). -/
def Decodes : Prop :=
  y.length = (CExpr.varKinds I.expr).length ∧
    ∀ (j : ℕ) (k : Option (Fin R.letters)) (t : Fin d), (CExpr.varKinds I.expr)[j]? = some k → y[j]? = some t →
      SymPlGH.Record.Direct.LabelDecodes R code k t

/-- **The carried positions hold at the tuple**: for every carried triple whose start and piece variables read
letters, the reader of the piece is the image of the reader of the start under the accumulated member. -/
def PositionsCarried : Prop :=
  ∀ m ∈ I.carried, ∀ (a b : Fin R.letters) (s t : Fin d), (CExpr.varKinds I.expr)[m.2.1]? = some (some a) →
    (CExpr.varKinds I.expr)[m.2.2]? = some (some b) → y[m.2.1]? = some s → y[m.2.2]? = some t →
      ∀ hs : s.val < R.readerCount a,
        (R.readerAct (I.value code y m.1) a ⟨s.val, hs⟩).val = t.val

/-- **The domain `Z_*` at the tuple**: the root word is `1` and the carried positions hold. -/
def Zstar : Prop := I.value code y I.root = 1 ∧ I.PositionsCarried code y

end EvenEntryInstance

end SymPlGH.Evaluation.Odd.Record.EvenProg
