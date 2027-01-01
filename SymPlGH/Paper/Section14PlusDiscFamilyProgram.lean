module

public import SymPlGH.Paper.Section14PlusDiscList
public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLegs
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts

/-!
# The entries of the discs of `D⁺` (Lemma 14.36)

The discs of the family of `D⁺` carry strings of the letters of the datum, which are nodes of the program and may be
exponentially long (Section 14.10). The fold of Lemma 14.36 reads of a disc of the pruned family only bounded data: its
kind, its port, its position, the compressed expressions of the local tensors of its local tensor in its port, and for
a wrap the key of the occurrence of the string it wraps (`WrapKey`), read at its position from a list of keys. This file fixes these data (`DiscEntry`, `discEntryOf`) and their
encoding (`discEntryBits`).

* `stepBits`, `stepsBits`: the encoding of the steps and of the positions;
* `discTag`: the construction of a disc, as a number;
* `termLocals`, `discLocals`: the expressions of the local tensors of the local tensor in the port of a disc;
* `DiscEntry`, `discEntryBits`, `discEntryOf`: **the entry of a disc at its position**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct

/-! ## Steps and positions -/

/-- The number of a step. -/
def stepCode : Step → ℕ
  | .compL => 0
  | .compR => 1
  | .tens_l => 2
  | .tens_r => 3

theorem stepCode_injective : Function.Injective stepCode := by
  intro a b h; cases a <;> cases b <;> simp_all [stepCode]

/-- **A step**: its number. -/
def stepBits : BitEncoding Step := injBits NB stepCode stepCode_injective

/-- **A position**: the list of its steps. -/
abbrev stepsBits : BitEncoding (List Step) := listBitEncoding stepBits

/-! ## The data of a disc -/

variable {W A : Type}

/-- **The construction of a disc**, as a number: (C1) without and with a local tensor in its port, (C2), a bend, a
pairing, a wire of the port bent into the front. -/
def discTag : Disc W A → ℕ
  | .local _ none _ => 0
  | .local _ (some _) _ => 1
  | .wrap _ _ _ _ => 2
  | .bend _ => 3
  | .pairing _ _ _ _ _ => 4
  | .bendFront _ _ _ => 5

variable {P : PlusData}

/-- **The expressions of the local tensors of a composite**, in their order. -/
def termLocals : Term Letter (Piece P) → List (CExpr P.R.signature)
  | .atom a => if a.kind = .local then [a.expr] else []
  | .ident _ => []
  | .comp f g => termLocals f ++ termLocals g
  | .tensor f g => termLocals f ++ termLocals g

/-- **The expressions of the local tensors of the local tensor in the port of a disc**; none for the other discs. -/
def discLocals : Disc Letter (Piece P) → List (CExpr P.R.signature)
  | .local _ (some l) _ => termLocals l
  | _ => []

/-- **The key of an occurrence** of a node of the program in `D⁺`: the node, the slots and the code of the
occurrence. -/
abbrev WrapKey : Type := ℕ × List (ℕ × ℕ) × ℕ

/-- The encoding of the keys of the occurrences. -/
abbrev wrapKeyBits : BitEncoding WrapKey := prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB)

/-- **The key at a position** in a list of positions with keys: that of the first entry at the position. -/
def discKeyAt (keys : List (List Step × WrapKey)) (p : List Step) : Option WrapKey :=
  (keys.find? fun x => decide (x.1 = p)).map Prod.snd

/-- **The entry of a disc**: its construction, its port, its position, the expressions of the local tensors of its
local tensor in its port, and the key of the occurrence of the string at its position (for a wrap, the
occurrence of the string that wraps). -/
abbrev DiscEntry (P : PlusData) : Type :=
  ℕ × Word × List Step × List (CExpr P.R.signature) × Option WrapKey

/-- **The encoding of the entries.** -/
abbrev discEntryBits (P : PlusData) : BitEncoding (DiscEntry P) :=
  prodBitEncoding NB (prodBitEncoding WB (prodBitEncoding stepsBits (prodBitEncoding
    (listBitEncoding (compressBits (S := P.R.signature)))
    (optionBitEncoding wrapKeyBits))))

/-- **The entry of a disc at its position**, with the key at its position in the list `keys`. -/
def discEntryOf (keys : List (List Step × WrapKey)) (e : Disc Letter (Piece P) × List Step) : DiscEntry P :=
  (discTag e.1, e.1.port, e.2, discLocals e.1, discKeyAt keys e.2)

end SymPlGH.Paper.Section14Record
