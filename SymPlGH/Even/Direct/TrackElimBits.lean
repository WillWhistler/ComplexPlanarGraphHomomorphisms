module

public import SymPlGH.Even.Direct.TrackElimTables
public import SymPlGH.Even.Direct.Cut.CutBuildBits
public import SymPlGH.Encoding.UnaryNatural

/-!
# The data of the tracking elimination as bits

Lemmas 14.34 and 14.37: the payloads of the tracking elimination and its
tables have exact bit encodings, so that the elimination is a structured program.

* `cEndBits`: an end is encoded by a tag and three numbers (`CEnd.code`).
* `keyOriginBits`: the origin of a key by a tag, two oriented ports and two group terms (`KeyOrigin.code`).
* `memberReadBits`: a member read by its postfix tokens, a read of an end under a group term or a ratio of the three
  members before it (`MemberRead.tokens`), read back by a stack parser (`MemberRead.parse_tokens`).
* `nodeKtBits`: a tracked payload by the tokens of its expression, its prefixes, its keys with their origins, its
  carried entries and its variable offsets; `trackTablesBits`: the tables, the number of steps in unary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB RB tableB)

namespace CutGraph

/-! ## Ends -/

namespace CEnd

/-- The code of an end: a tag and three numbers. -/
def code : CEnd → ℕ × ℕ × ℕ × ℕ
  | .own x b => (0, x.1, x.2, if b then 1 else 0)
  | .term v k i => (1, v, k, i)

/-- The end of a code. -/
def ofCode : ℕ × ℕ × ℕ × ℕ → CEnd
  | (0, a, c, d) => .own (a, c) (decide (d = 1))
  | (_, v, k, i) => .term v k i

/-- Decoding the code of an end gives the end. -/
theorem ofCode_code : ∀ e : CEnd, ofCode (code e) = e
  | .own x b => by cases b <;> rfl
  | .term v k i => rfl

end CEnd

/-- The encoding of the code of an end. -/
abbrev cEndCodeBits : BitEncoding (ℕ × ℕ × ℕ × ℕ) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))

/-- **The encoding of an end**: its code. -/
def cEndBits : BitEncoding CEnd where
  encode e := cEndCodeBits.encode e.code
  decode bits := (cEndCodeBits.decode bits).map CEnd.ofCode
  decode_encode e := by rw [cEndCodeBits.decode_encode]; simp [CEnd.ofCode_code]

/-! ## Origins of keys -/

namespace KeyOrigin

/-- The code of the origin of a key: a tag, two oriented ports and two group terms. -/
def code : KeyOrigin → ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm
  | .word v k => (0, (v, false), .one, (k, false), .one)
  | .rotCup q P => (1, q, P, (0, false), .one)
  | .rotCap q P => (2, q, P, (0, false), .one)
  | .ribCap q₀ P₀ q₁ P₁ => (3, q₀, P₀, q₁, P₁)

/-- The origin of a code. -/
def ofCode : ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm → KeyOrigin
  | (0, q, _, q', _) => .word q.1 q'.1
  | (1, q, P, _, _) => .rotCup q P
  | (2, q, P, _, _) => .rotCap q P
  | (_, q₀, P₀, q₁, P₁) => .ribCap q₀ P₀ q₁ P₁

/-- Decoding the code of a key origin gives the origin. -/
theorem ofCode_code : ∀ o : KeyOrigin, ofCode (code o) = o
  | .word _ _ => rfl
  | .rotCup _ _ => rfl
  | .rotCap _ _ => rfl
  | .ribCap _ _ _ _ => rfl

/-- **The code of a shifted origin** shifts its two terms. -/
theorem code_shift (n : ℕ) : ∀ o : KeyOrigin,
    code (o.shift n) = ((code o).1, (code o).2.1, AccTerm.shift n (code o).2.2.1, (code o).2.2.2.1,
      AccTerm.shift n (code o).2.2.2.2)
  | .word _ _ => rfl
  | .rotCup _ _ => rfl
  | .rotCap _ _ => rfl
  | .ribCap _ _ _ _ => rfl

end KeyOrigin

/-- The encoding of the code of the origin of a key. -/
abbrev keyCodeBits : BitEncoding (ℕ × (ℕ × Bool) × AccTerm × (ℕ × Bool) × AccTerm) :=
  prodBitEncoding natBitEncoding (prodBitEncoding PB (prodBitEncoding accTermBits (prodBitEncoding PB accTermBits)))

/-- **The encoding of the origin of a key**: its code. -/
def keyOriginBits : BitEncoding KeyOrigin where
  encode o := keyCodeBits.encode o.code
  decode bits := (keyCodeBits.decode bits).map KeyOrigin.ofCode
  decode_encode o := by rw [keyCodeBits.decode_encode]; simp [KeyOrigin.ofCode_code]

/-! ## Member reads -/

namespace MemberRead

/-- **The postfix tokens of a member read**: the read of an end under a group term, or the marker of a ratio of the
three members before it. -/
def tokens : MemberRead → List (Option (CEnd × AccTerm))
  | .at e g => [some (e, g)]
  | .ratio t a b => tokens t ++ tokens a ++ tokens b ++ [none]

/-- One step of the stack parser of the tokens of member reads. -/
def parseStep (stack : List MemberRead) : Option (CEnd × AccTerm) → Option (List MemberRead)
  | some eg => some (.at eg.1 eg.2 :: stack)
  | none =>
      match stack with
      | b :: a :: t :: st => some (.ratio t a b :: st)
      | _ => none

/-- Parsing the tokens of a member read pushes it on the stack. -/
theorem parse_tokens_append (m : MemberRead) (rest : List (Option (CEnd × AccTerm))) (stack : List MemberRead) :
    (m.tokens ++ rest).foldlM parseStep stack = rest.foldlM parseStep (m :: stack) := by
  induction m generalizing rest stack with
  | «at» e g => simp [tokens, parseStep]
  | ratio t a b iht iha ihb =>
      rw [tokens, List.append_assoc, List.append_assoc, List.append_assoc, iht, iha, ihb]
      simp [parseStep]

/-- **Parse the tokens of a member read**: exactly one member must remain. -/
def parse (ts : List (Option (CEnd × AccTerm))) : Option MemberRead :=
  (ts.foldlM parseStep []).bind fun
    | [m] => some m
    | _ => none

/-- Parsing the tokens of a member read gives it back. -/
theorem parse_tokens (m : MemberRead) : parse m.tokens = some m := by
  have run := parse_tokens_append m [] []
  rw [List.append_nil] at run
  rw [parse, run]
  rfl

/-- **The tokens of a shifted member read** shift the terms of its reads. -/
theorem tokens_shift (n : ℕ) : ∀ m : MemberRead,
    (m.shift n).tokens = m.tokens.map (Option.map fun eg => (eg.1, AccTerm.shift n eg.2))
  | .at _ _ => rfl
  | .ratio t a b => by
      simp only [shift, tokens, tokens_shift n t, tokens_shift n a, tokens_shift n b, List.map_append]
      rfl

end MemberRead

/-- The encoding of a token of a member read. -/
abbrev readTokBits : BitEncoding (Option (CEnd × AccTerm)) := optionBitEncoding (prodBitEncoding cEndBits accTermBits)

/-- **The encoding of a member read**: the framed list of its postfix tokens. -/
def memberReadBits : BitEncoding MemberRead where
  encode m := (listBitEncoding readTokBits).encode m.tokens
  decode bits := ((listBitEncoding readTokBits).decode bits).bind MemberRead.parse
  decode_encode m := by
    rw [(listBitEncoding readTokBits).decode_encode]
    exact MemberRead.parse_tokens m

/-! ## Payloads and tables -/

/-- The encoding of a decorated letter of a run. -/
abbrev cellBits : BitEncoding (ℕ × ℕ × Bool) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)

/-- The encoding of a carried entry: its member read, its decorated letter and its variable offset. -/
abbrev carriedBits : BitEncoding (MemberRead × (ℕ × ℕ × Bool) × ℕ) :=
  prodBitEncoding memberReadBits (prodBitEncoding cellBits natBitEncoding)

/-- The encoding of a key with its origin. -/
abbrev keyBits : BitEncoding (ℕ × KeyOrigin) := prodBitEncoding natBitEncoding keyOriginBits

variable {L : ExactFieldPresentation}

/-- **The encoding of a tracked payload**: the tokens of its expression, its prefixes, its keys with their origins,
its carried entries and its variable offsets. -/
abbrev nodeKtBits (R : RecordDatum L) : BitEncoding (NodeKt R) :=
  prodBitEncoding (compressBits (S := R.signature)) (prodBitEncoding (listBitEncoding accTermBits)
    (prodBitEncoding (listBitEncoding keyBits) (prodBitEncoding (listBitEncoding carriedBits)
      (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))))

/-- The encoding of a tracked node: its row and its payload. -/
abbrev trackNodeBits (R : RecordDatum L) : BitEncoding (List (ℕ × Bool) × NodeKt R) :=
  prodBitEncoding RB (nodeKtBits R)

/-- The encoding of the runs of a port: the number of runs, then the read runs. -/
abbrev trackRunsBits : BitEncoding TrackRuns :=
  prodBitEncoding natBitEncoding
    (listBitEncoding
      (prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding (prodBitEncoding cellBits cEndBits))))

/-- The fields of the tables. -/
def TrackTables.toTuple (tt : TrackTables) : ℕ × List (ℕ × ℕ) × ℕ × List ((ℕ × Bool) × TrackRuns) :=
  (tt.e0, tt.addr, tt.steps, tt.runs)

/-- The encoding of the fields of the tables, the number of steps in unary. -/
abbrev trackTupleBits : BitEncoding (ℕ × List (ℕ × ℕ) × ℕ × List ((ℕ × Bool) × TrackRuns)) :=
  prodBitEncoding natBitEncoding (prodBitEncoding tableB (prodBitEncoding unaryNatBitEncoding
    (listBitEncoding (prodBitEncoding PB trackRunsBits))))

/-- **The encoding of the tables of the tracking elimination**: its fields, the number of steps in unary. -/
def trackTablesBits : BitEncoding TrackTables where
  encode tt := trackTupleBits.encode tt.toTuple
  decode bits := (trackTupleBits.decode bits).map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  decode_encode tt := by rw [trackTupleBits.decode_encode]; rfl

end CutGraph

end SymPlGH.Record.Direct
