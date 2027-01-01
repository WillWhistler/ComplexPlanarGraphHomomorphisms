module

public import SymPlGH.Paper.Section14PlusDiscFamilyStep

/-!
# The symbolic discs as lists of tokens (Lemma 14.36)

A symbolic disc is written in prefix order as a list of tokens (`Disc.stoks`): every construction, construction (C1)
and composite is one token followed by the tokens of its parts. A token carries a tag, its strings, its part, the
expressions of the local tensors of the local tensor in a port, and the length of the spelled front of a disc, so
that a program reads the port, the front and these expressions of a disc off its first token. The lists of tokens
are the data of the programs; their encoding is fixed (`dtokBits`).

* `sitemBits`, `spieceBits`, `DTok`, `dtokBits`: the encodings;
* `sWLen`, `sFrontLen`, `sFrontLen_rel`: the length of a spelled string and of the spelled front of a symbolic disc,
  the length of the front of the disc it spells;
* `Term.stoks`, `Disc.stoks`, `Body.stoks`: **the tokens of a symbolic composite, disc and construction (C1)**;
* `TokParts`, `tokPartsBits`, `TRel`: the parts of a node as lists of tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## Encodings -/

/-- **A letter of a symbolic string**: a port. -/
abbrev sitemBits : BitEncoding SItem := prodBitEncoding NB BB

/-- Symbolic strings. -/
abbrev swBits : BitEncoding (List SItem) := listBitEncoding sitemBits

/-- The number of a kind of part. -/
def pieceKindCode : PieceKind → ℕ
  | .local => 0
  | .crossing => 1
  | .bend => 2
  | .pairing => 3

theorem pieceKindCode_injective : Function.Injective pieceKindCode := by
  intro a b h; cases a <;> cases b <;> simp_all [pieceKindCode]

variable {P : PlusData}

/-- The fields of a symbolic part. -/
def SPiece.fields (a : SPiece P) : ℕ × Option (CExpr P.R.signature) × List SItem × List SItem :=
  (pieceKindCode a.kind, a.expr, a.src, a.tgt)

theorem SPiece.fields_injective : Function.Injective (SPiece.fields (P := P)) := by
  rintro ⟨k, e, s, t⟩ ⟨k', e', s', t'⟩ h
  simp only [SPiece.fields, Prod.mk.injEq] at h
  obtain ⟨hk, rfl, rfl, rfl⟩ := h
  rw [pieceKindCode_injective hk]

/-- **A symbolic part**: its fields. -/
def spieceBits (P : PlusData) : BitEncoding (SPiece P) :=
  injBits (prodBitEncoding NB (prodBitEncoding (optionBitEncoding (compressBits (S := P.R.signature)))
    (prodBitEncoding swBits swBits))) SPiece.fields SPiece.fields_injective

/-- **A token**: a tag, strings, a part, expressions of local tensors, and a length. -/
abbrev DTok (P : PlusData) : Type :=
  ℕ × List (List SItem) × Option (SPiece P) × List (CExpr P.R.signature) × ℕ

/-- **The encoding of the tokens.** -/
abbrev dtokBits (P : PlusData) : BitEncoding (DTok P) :=
  prodBitEncoding NB (prodBitEncoding (listBitEncoding swBits) (prodBitEncoding (optionBitEncoding (spieceBits P))
    (prodBitEncoding (listBitEncoding (compressBits (S := P.R.signature))) NB)))

/-- Lists of tokens. -/
abbrev dtoksBits (P : PlusData) : BitEncoding (List (DTok P)) := listBitEncoding (dtokBits P)

/-! ## Lengths of spelled strings and fronts -/

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The length of a spelled symbolic string. -/
def sWLen (w : List SItem) : ℕ := (spellW Cat ws w).length

mutual
/-- **The length of the spelled front of a symbolic disc.** -/
def sFrontLen : SDisc P → ℕ
  | .local _ _ b => sBodyFrontLen b
  | .wrap _ X _ d => sWLen Cat ws X + (sFrontLen d + sWLen Cat ws X)
  | .bend X => sWLen Cat ws X + sWLen Cat ws X
  | .pairing _ L _ R _ => sWLen Cat ws L + sWLen Cat ws R
  | .bendFront _ d X => sFrontLen d + sWLen Cat ws X

/-- The length of the spelled front of a symbolic construction (C1). -/
def sBodyFrontLen : SBody P → ℕ
  | .nil => 0
  | .disc d r => sFrontLen d + sBodyFrontLen r
  | .leg w r => sWLen Cat ws w + sBodyFrontLen r
end

variable {Cat ws}

theorem sdisc_length_dualStr (X : Word) : (dualStr (plusKinds Cat ws) X).length = X.length := by
  simp [dualStr]

mutual
/-- **The spelled front of a symbolic disc has the length of the front of the disc it spells.** -/
theorem sFrontLen_rel : ∀ (d : SDisc P) (d' : Disc Letter (Piece P)), DRel Cat ws d d' →
    sFrontLen Cat ws d = (Disc.front (plusKinds Cat ws) d').length
  | .local _ none b, .local _ none b', h => by
      rw [sFrontLen, Disc.front]; exact sBodyFrontLen_rel b b' h.2
  | .local _ (some _) b, .local _ (some _) b', h => by
      rw [sFrontLen, Disc.front]; exact sBodyFrontLen_rel b b' h.2.2
  | .wrap _ X _ d, .wrap _ X' _ d', h => by
      rw [sFrontLen, Disc.front, List.length_append, List.length_append, sdisc_length_dualStr, sWLen, h.2.1,
        sFrontLen_rel d d' h.2.2.2]
  | .bend X, .bend X', h => by
      rw [sFrontLen, Disc.front, List.length_append, sdisc_length_dualStr, sWLen, h]
  | .pairing _ L _ R _, .pairing _ L' _ R' _, h => by
      rw [sFrontLen, Disc.front, List.length_append, sWLen, sWLen, h.2.1, h.2.2.2.1]
  | .bendFront _ d X, .bendFront _ d' X', h => by
      rw [sFrontLen, Disc.front, List.length_append, sdisc_length_dualStr, sWLen, h.2.2, sFrontLen_rel d d' h.2.1]
  | .local _ none _, .local _ (some _) _, h => h.elim
  | .local _ (some _) _, .local _ none _, h => h.elim
  | .local _ _ _, .wrap _ _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h => by cases h
  | .wrap _ _ _ _, .bend _, h => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bend _, .local _ _ _, h => by cases h
  | .bend _, .wrap _ _ _ _, h => h.elim
  | .bend _, .pairing _ _ _ _ _, h => h.elim
  | .bend _, .bendFront _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h => h.elim
  | .pairing _ _ _ _ _, .bend _, h => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h => h.elim
  | .bendFront _ _ _, .local _ _ _, h => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h => h.elim
  | .bendFront _ _ _, .bend _, h => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h => h.elim

theorem sBodyFrontLen_rel : ∀ (b : SBody P) (b' : Body Letter (Piece P)),
    BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) b b' →
    sBodyFrontLen Cat ws b = (Body.front (plusKinds Cat ws) b').length
  | .nil, .nil, _ => by rw [sBodyFrontLen, Body.front]; rfl
  | .disc d r, .disc d' r', h => by
      rw [sBodyFrontLen, Body.front, List.length_append, sFrontLen_rel d d' h.1, sBodyFrontLen_rel r r' h.2]
  | .leg w r, .leg w' r', h => by
      rw [sBodyFrontLen, Body.front, List.length_append, sWLen, h.1, sBodyFrontLen_rel r r' h.2]
  | .nil, .disc _ _, h => h.elim
  | .nil, .leg _ _, h => h.elim
  | .disc _ _, .nil, h => h.elim
  | .disc _ _, .leg _ _, h => h.elim
  | .leg _ _, .nil, h => h.elim
  | .leg _ _, .disc _ _, h => h.elim
end

/-! ## The tokens -/

variable (Cat ws)

/-- **The tokens of a symbolic composite**, in prefix order. -/
def Term.stoks : STerm P → List (DTok P)
  | .atom a => [(9, [], some a, [], 0)]
  | .ident w => [(10, [w], none, [], 0)]
  | .comp f g => (11, [], none, [], 0) :: (Term.stoks f ++ Term.stoks g)
  | .tensor f g => (12, [], none, [], 0) :: (Term.stoks f ++ Term.stoks g)

mutual
/-- **The tokens of a symbolic disc**, in prefix order: the token of the disc (its tag, its strings, its port first,
its part, the expressions of the local tensors of its local tensor in its port, the length of its spelled front),
then the tokens of its parts. -/
def Disc.stoks : SDisc P → List (DTok P)
  | .local p none b => (0, [p], none, [], sBodyFrontLen Cat ws b) :: Body.stoks b
  | .local p (some l) b => (1, [p], none, sTermLocals l, sBodyFrontLen Cat ws b) :: (Term.stoks l ++ Body.stoks b)
  | .wrap p X chi d => (2, [p, X], none, [], sFrontLen Cat ws (.wrap p X chi d)) :: (Term.stoks chi ++ Disc.stoks d)
  | .bend X => [(3, [[], X], none, [], sFrontLen Cat ws (.bend X))]
  | .pairing d L Y R a => (4, [d.port, L, Y, R], some a, [], sWLen Cat ws L + sWLen Cat ws R) :: Disc.stoks d
  | .bendFront p d X => (5, [p, X], none, [], sFrontLen Cat ws (.bendFront p d X)) :: Disc.stoks d

/-- The tokens of a symbolic construction (C1), in prefix order. -/
def Body.stoks : SBody P → List (DTok P)
  | .nil => [(6, [], none, [], 0)]
  | .disc d r => (7, [], none, [], 0) :: (Disc.stoks d ++ Body.stoks r)
  | .leg w r => (8, [w], none, [], 0) :: Body.stoks r
end

/-! ## The parts of a node as tokens -/

/-- **The parts of a node as lists of tokens**: the disc, the construction, the local tensor in the port. -/
abbrev TokParts (P : PlusData) : Type := Option (List (DTok P)) × Option (List (DTok P)) × Option (List (DTok P))

/-- The encoding of the parts as tokens. -/
abbrev tokPartsBits (P : PlusData) : BitEncoding (TokParts P) :=
  prodBitEncoding (optionBitEncoding (dtoksBits P)) (prodBitEncoding (optionBitEncoding (dtoksBits P))
    (optionBitEncoding (dtoksBits P)))

/-- **The tokens of symbolic parts.** -/
def SNodeParts.toks (s : SNodeParts P) : TokParts P :=
  (s.disc.map (Disc.stoks Cat ws), s.body.map (Body.stoks Cat ws), s.port.map (Term.stoks (P := P)))

end SymPlGH.Paper.Section14Record
