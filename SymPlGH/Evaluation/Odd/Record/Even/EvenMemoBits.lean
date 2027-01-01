module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoCost
public import SymPlGH.Encoding.FiniteType
public import SymPlGH.Encoding.Product
public import SymPlGH.Encoding.List

/-!
# Bit encodings of the memo table of the even evaluator

Lemma 14.37.

The keys of the memo table (`memoKeyBits`), the terms over the decorated program (`decoSelBits`, by their postfix
tokens read back by a stack parser) and the entries (`entryBits`, given an encoding of the ledgers) are encoded as bit
strings. The members of the slot permutations and the selected letters are elements of fixed finite types, encoded by
their enumeration. A token of a term is a tag with the fields of every constructor (`DecoTok`): an explicit word, a
node, a member of the accumulated group and an orientation; the terms over the addresses of the group words (as the
oracle tables give them) and over the slot permutations share it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH

/-- **An encoding through a map with a partial inverse.** -/
def BitEncoding.ofPartialInverse {α β : Type} (e : BitEncoding β) (f : α → β) (g : β → Option α)
    (hfg : ∀ a, g (f a) = some a) : BitEncoding α where
  encode a := e.encode (f a)
  decode bits := (e.decode bits).bind g
  decode_encode a := by rw [e.decode_encode]; exact hfg a

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of the members of the slot permutations. -/
def permsBits : BitEncoding R.Perms := finiteTypeBitEncoding R.Perms

/-- The encoding of the selected letters. -/
def slotBits : BitEncoding (Σ a : Fin R.letters, Fin (R.readerCount a)) :=
  finiteTypeBitEncoding (Σ a : Fin R.letters, Fin (R.readerCount a))

/-- The encoding of the selected words. -/
def selWordBits : BitEncoding (SelWord R) := listBitEncoding (slotBits (R := R))

/-! ## The keys -/

/-- The fields of a key: a tag, the node, the current, the orientation, the rail flag, the accumulated member, the
twist, the selected letter of the current and the column. -/
abbrev MemoKeyFields (R : RecordDatum L) (B : ℕ) :=
  ℕ × ℕ × ℕ × Bool × Bool × R.Perms × R.Perms × Option (Σ a : Fin R.letters, Fin (R.readerCount a)) × Fin B

namespace MemoKey

variable {B : ℕ}

/-- The fields of a key. -/
def fields : MemoKey R B → MemoKeyFields R B
  | .idRef j g b h c => (0, j, 0, b, false, g, h, none, c)
  | .cup j b g h c => (1, j, 0, b, false, g, h, none, c)
  | .cap j b g h c => (2, j, 0, b, false, g, h, none, c)
  | .trT rail i b g h c => (3, i, 0, b, rail, g, h, none, c)
  | .trH rail i b N g cs h c => (4, i, N, b, rail, g, h, some cs, c)

/-- The key of its fields. -/
def ofFields : MemoKeyFields R B → Option (MemoKey R B)
  | (0, j, _, b, _, g, h, _, c) => some (.idRef j g b h c)
  | (1, j, _, b, _, g, h, _, c) => some (.cup j b g h c)
  | (2, j, _, b, _, g, h, _, c) => some (.cap j b g h c)
  | (3, i, _, b, rail, g, h, _, c) => some (.trT rail i b g h c)
  | (4, i, N, b, rail, g, h, some cs, c) => some (.trH rail i b N g cs h c)
  | _ => none

end MemoKey

/-! ## The terms over the decorated program -/

/-- A token of the postfix serialization of a term: a tag (`0` an explicit word, `1` a reference, `2` a
concatenation, `3` the slots of the duplications of COPY along a node), an explicit word (the selected letter of
`3`), a node, a member and an orientation. -/
abbrev DecoTok (R : RecordDatum L) (G : Type) := ℕ × SelWord R × ℕ × G × Bool

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Evaluation.Odd.Record.DecoSel

open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
variable {G : Type} [Inhabited G]

/-- **The postfix tokens of a term**: children first, constructor last. -/
def tokens : DecoSel R G → List (DecoTok R G)
  | lit s => [(0, s, 0, default, false)]
  | ref i g b => [(1, [], i, g, b)]
  | cat x y => tokens x ++ tokens y ++ [(2, [], 0, default, false)]
  | dupRef t i g b => [(3, [t], i, g, b)]

/-- One step of the stack parser of tokens. -/
def parseStep (stack : List (DecoSel R G)) : DecoTok R G → Option (List (DecoSel R G))
  | (0, s, _, _, _) => some (lit s :: stack)
  | (1, _, i, g, b) => some (ref i g b :: stack)
  | (2, _, _, _, _) =>
      match stack with
      | y :: x :: st => some (cat x y :: st)
      | _ => none
  | (3, [t], i, g, b) => some (dupRef t i g b :: stack)
  | _ => none

/-- Parsing the tokens of a selection followed by more tokens parses the rest with the selection
    pushed on the stack. -/
theorem parse_tokens_append (σ : DecoSel R G) (rest : List (DecoTok R G)) (stack : List (DecoSel R G)) :
    (σ.tokens ++ rest).foldlM parseStep stack = rest.foldlM parseStep (σ :: stack) := by
  induction σ generalizing rest stack with
  | lit s => simp [tokens, parseStep]
  | ref i g b => simp [tokens, parseStep]
  | dupRef t i g b => simp [tokens, parseStep]
  | cat x y ihx ihy =>
      rw [tokens, List.append_assoc, List.append_assoc, ihx, ihy]
      simp [parseStep]

/-- Parse a token list: exactly one term must remain. -/
def parse (ts : List (DecoTok R G)) : Option (DecoSel R G) :=
  (ts.foldlM parseStep []).bind fun
    | [σ] => some σ
    | _ => none

/-- Parsing the tokens of a selection gives it back. -/
theorem parse_tokens (σ : DecoSel R G) : parse σ.tokens = some σ := by
  have run := parse_tokens_append σ [] []
  rw [List.append_nil] at run
  rw [parse, run]
  rfl

/-- The number of tokens of a selection is its size. -/
theorem length_tokens : ∀ σ : DecoSel R G, σ.tokens.length = σ.size
  | lit _ => rfl
  | ref _ _ _ => rfl
  | cat x y => by simp [tokens, size, length_tokens x, length_tokens y]; omega
  | dupRef _ _ _ _ => rfl

/-- The tokens determine the selection. -/
theorem tokens_injective : Function.Injective (tokens (R := R) (G := G)) := by
  intro σ τ h
  have h' := congrArg parse h
  rw [parse_tokens, parse_tokens] at h'
  exact Option.some.inj h'

/-- The member of a token read through a map (the tokens of the constructors without a member keep the default). -/
def mapTok {G' : Type} [Inhabited G'] (f : G → G') (t : DecoTok R G) : DecoTok R G' :=
  (t.1, t.2.1, t.2.2.1, if t.1 = 1 ∨ t.1 = 3 then f t.2.2.2.1 else default, t.2.2.2.2)

/-- The tokens of a relabelled selection are the relabelled tokens. -/
theorem tokens_map {G' : Type} [Inhabited G'] (f : G → G') :
    ∀ σ : DecoSel R G, (σ.map f).tokens = σ.tokens.map (mapTok f)
  | lit s => rfl
  | ref i g b => rfl
  | cat x y => by
      simp only [map, tokens, List.map_append, tokens_map f x, tokens_map f y, List.map_cons, List.map_nil]
      rfl
  | dupRef t i g b => rfl

end SymPlGH.Evaluation.Odd.Record.DecoSel

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- The encoding of a token, given an encoding of the members. -/
def decoTokBits {G : Type} (GB : BitEncoding G) : BitEncoding (DecoTok R G) :=
  prodBitEncoding natBitEncoding (prodBitEncoding selWordBits (prodBitEncoding natBitEncoding
    (prodBitEncoding GB boolBitEncoding)))

/-- **The encoding of the terms over the decorated program**: the framed list of their postfix tokens. -/
def decoSelBits {G : Type} [Inhabited G] (GB : BitEncoding G) : BitEncoding (DecoSel R G) where
  encode σ := (listBitEncoding (decoTokBits GB)).encode σ.tokens
  decode bits := ((listBitEncoding (decoTokBits GB)).decode bits).bind DecoSel.parse
  decode_encode σ := by
    rw [(listBitEncoding (decoTokBits GB)).decode_encode]
    exact DecoSel.parse_tokens σ

/-! ## The entries -/

/-- **The encoding of the entries**, given an encoding of the ledgers. -/
def entryBits {Λ : Type} (ΛB : BitEncoding Λ) (n : ℕ) : BitEncoding (Option (Option (Λ × Fin n))) :=
  optionBitEncoding (optionBitEncoding (prodBitEncoding ΛB (finBitEncoding n)))

end SymPlGH.Evaluation.Odd.Record.EvenProg
